// Join the existing localized catalog and results with the generator's proof paths.
// Reverse links are derived from those paths so both directions always agree.
const needsHypothesis = (row) =>
  row.stage === 'waiting' && row.relation && row.extra_hypotheses && !row.hypothesis;
function researchWork(data, proofs) {
  const nodes = Object.fromEntries(
    [
      ...data.results,
      ...data.relations,
      ...data.specializations.map((r) => ({ ...r, kind: 'specialization' })),
      ...(data.lemmas || []).map((r) => ({ ...r, kind: 'auxiliary' })),
      ...data.wholes.map((r) => ({ ...r, kind: 'whole' })),
    ].map((r) => [r.target, r]),
  );
  const tasks = [];
  function add(category, id, row) {
    const criteria = row.criteria || (row.criterion ? [row.criterion] : []);
    tasks.push({
      ...row,
      id,
      criteria,
      category,
      type: row.stage === 'proved' ? 'verification' : category === 'proof' ? 'proof' : 'formal',
      ev: category === 'proof' ? row.scientific_status : category,
      paths: [],
      effects: [],
      upstream: [],
      related: [],
      ...proofs[id],
    });
  }
  for (const [id, node] of Object.entries(nodes)) {
    if (node.stage === 'proved') add('proof', id, node);
    else if (proofs[id]) add('proof', id, node);
    else if (needsHypothesis(node)) add('relation', id, node);
    else if (node.stage === 'draft') add('expectation', id, node);
    else if (node.stage === 'waiting') {
      const group = node.relation ? 'relation' : node.kind === 'specialization' ? 'specialization' : 'expectation';
      add(group, id, node);
    }
  }
  for (const [category, entries] of [
    ['model', data.models],
    ['criterion', data.criteria],
  ]) {
    for (const row of entries)
      if (row.stage === 'proposed') add(category, row.id, { [category]: row.id, boundaries: row.boundaries });
  }
  for (const row of data.pending_boundaries) {
    const category = row.kind === 'models' ? 'model' : 'criterion';
    add(category, [category, row.id, row.boundary].join('/'), { [category]: row.id, boundary: row.boundary });
  }
  for (const row of data.pending_domains) {
    add('model', ['domain', row.model, row.condition].join('/'), row);
  }
  const byId = Object.fromEntries(tasks.map((t) => [t.id, t]));
  for (const t of tasks) {
    for (const e of t.effects) byId[e.id].upstream.push(t.id);
    const missing = new Set(t.paths.flatMap((p) => p.gaps.map((g) => g.statement).filter(Boolean)));
    for (const id of missing) if (byId[id]) byId[id].related.push(t.id);
  }
  for (const t of tasks) t.upstream.sort((a, b) => byImpact(byId[a], byId[b]));
  return { nodes, tasks, byId };
}
const byImpact = (a, b) => b.effects.length - a.effects.length || a.id.localeCompare(b.id, 'en');
const taskAddress = (id) => at('participate') + '?task=' + encodeURIComponent(id);

function createParticipation() {
  const $ = el;
  const noun = (n, word) => n === 1 ? word : word + 's';
  const hypothetical = (n) => tr('假设推演 ' + n + ' 项', n + ' hypothetical ' + noun(n, 'result'));
  const G = repository,
    live = (SITE.source || G + '/blob/main') + '/',
    revision = SITE.revision;
  const src = revision && G ? G + '/blob/' + revision + '/' : live;
  const versionLabel = revision ? revision.slice(0, 8) : live.split('/').at(-2);
  let T, N, M, catalog;
  function updateData() {
    const work = researchWork(D, SITE.work);
    T = work.tasks;
    N = work.nodes;
    M = work.byId;
    catalog = Object.fromEntries([...D.models, ...D.criteria].map((c) => [c.id, c]));
  }

  // The hash is the persistent state, URL parameters are local to this view.
  const defaults = {
      q: '',
      cat: 'all',
      model: '',
      criterion: '',
      ev: '',
      boundary: '',
      sort: 'rank',
      page: 0,
    },
    S = { ...defaults },
    limit = 8;
  let selected = null,
    tab = 'detail',
    filtered = [],
    guideMode = 0,
    toastTimer,
    returnFocus,
    panelFocus;
  const mobile = () => matchMedia('(max-width:920px)').matches,
    tr = (zh, en) => (LANG === 'en' ? en : zh),
    l = (a) => a?.[LANG === 'en' ? 1 : 0] || '',
    md = (p) => p + tr('.zh.md', '.md');
  const I = glyph,
    link = (u, t, arrow = true) =>
      `<a href="${esc(u)}" target="_blank" rel="noopener noreferrer">${esc(t)}${arrow ? ' ' + I('arrow') : ''}</a>`;
  function math(v, display = false) {
    if (!v) return '';
    return tex(v.replace(/^\$|\$$/g, ''), display);
  }
  function rich(v) {
    const inline = (a) =>
      esc(a.replace(/\[([^\]]+)\]\([^)]+\)/g, '$1'))
        .replace(/\*\*(.+?)\*\*/g, '<b>$1</b>')
        .replace(/`([^`]+)`/g, '<code>$1</code>')
        .replace(/\n\n/g, '</p><p>')
        .replace(/\n/g, '<br>');
    let out = '',
      j = 0;
    for (const m of String(v || '').matchAll(/(\$\$|\$)([\s\S]+?)\1/g)) {
      out += inline(v.slice(j, m.index)) + '<span class="math">' + math(m[2], m[1] === '$$') + '</span>';
      j = m.index + m[0].length;
    }
    return '<div class="rich"><p>' + out + inline((v || '').slice(j)) + '</p></div>';
  }
  const evidenceLabels = {
    known_theorem: ['文献已有证明', 'Published proof'],
    literature_to_adapt: ['文献结果待适配', 'Literature to adapt'],
    explicit_witness: ['显式见证', 'Explicit witness'],
    conjecture: ['猜想', 'Conjecture'],
  };
  const evName = (e) => l(evidenceLabels[e]) || e;
  const expName = (e) =>
    ({
      holds: tr('成立', 'hold'),
      fails: tr('不成立', 'fail'),
      not_applicable: tr('不适用', 'be inapplicable'),
    })[e] || '';
  const ruleName = (e) =>
    ({
      specialization: tr('模型特化', 'Specialization'),
      implies: tr('判据蕴含', 'Implication'),
      excludes: tr('判据互斥', 'Exclusion'),
      covers: tr('判据覆盖', 'Cover'),
      same_scope: tr('相同适用范围', 'Same scope'),
      scope_le: tr('适用范围包含', 'Scope inclusion'),
    })[e] || e;
  const title = (k) => catalog[k]?.title || k,
    spec = (k) => src + (catalog[k]?.spec || md('STATUS'));
  const localDomain = (t) => catalog[t.model]?.domains?.find((d) => d.id === t.condition);
  const model = (t) => localDomain(t)?.name || title(t.model) || t.condition;
  const boundary = (t) =>
    t.boundary
      ? bname(t.boundary)
      : (t.boundaries || []).map(bname).join(tr('、', ', ')) ||
        tr('所有适用边界', 'All applicable boundaries');
  const isDefinition = (t) => t.ev === 'model' || t.ev === 'criterion';
  const subject = (t) => (t.ev === 'criterion' ? t.criterion : t.model);
  const description = (t) => t.title || t.relation || t.statement || t.id;
  const auxiliary = (t) => t.type !== 'formal' && !t.criterion;
  const preparation = (t) => t.stage === 'waiting' && !needsHypothesis(t);
  function auxiliaryName(t) {
    if (t.kind === 'specialization')
      return (
        model(t) +
        tr(' 是 ', ' specializes ') +
        model({ model: t.general_model, condition: t.general_condition }) +
        tr(' 的特例', '')
      );
    if (t.kind === 'whole') return model(t) + tr(' 覆盖整个参数空间', ' covers the whole parameter space');
    return description(t);
  }
  function question(t) {
    if (t.type === 'verification') return tr('核对验收记录', 'Check verification records') + ' · ' + t.id;
    if (preparation(t)) return tr('补齐命题所需的定义', 'Complete prerequisite definitions') + ' · ' + t.id;
    if (isDefinition(t))
      return tr(
        '将' + title(subject(t)) + (t.condition ? ' · ' + t.condition : '') + '形式化为 Lean 定义',
        'Formalize ' + title(subject(t)) + (t.condition ? ' · ' + t.condition : '') + ' in Lean',
      );
    if (t.ev === 'relation')
      return tr(
        '形式化「' + description(t) + '」的前提',
        'Formalize the hypotheses of “' + description(t) + '”',
      );
    if (t.ev === 'expectation')
      return tr('补全预期结果草稿', 'Complete draft') + ' · ' + model(t) + ' · ' + title(t.criterion);
    if (auxiliary(t)) return tr('证明', 'Prove') + ' · ' + auxiliaryName(t);
    const m = model(t),
      c = title(t.criterion),
      name = m + (/[a-zA-Z0-9]$/.test(m) ? ' ' : '');
    if (t.criterion === 'NoHigherLocalCharges')
      return tr(name + '中能否排除高阶局域守恒量？', 'Can higher local charges be ruled out for ' + m + '?');
    if (t.criterion === 'ThreeLocalConservedQuantity')
      return tr(
        name + '是否存在确切范围为三的局域守恒量？',
        'Does ' + m + ' admit a conserved quantity of exact range three?',
      );
    if (t.criterion === 'LocalConservedQuantityHierarchy')
      return tr(
        name + '是否存在对易局域守恒量层级？',
        'Does ' + m + ' have a hierarchy of commuting local charges?',
      );
    return tr(
      name + '是否满足' + (/^[a-zA-Z]/.test(c) ? ' ' : '') + c + '？',
      'Does ' + m + ' satisfy the ' + c + '?',
    );
  }
  function goal(t) {
    if (t.type !== 'proof' || auxiliary(t)) return question(t);
    return (
      model(t) + ' · ' + title(t.criterion) + ' · ' + tr('预期', 'Expected to ') + expName(t.expectation)
    );
  }
  const categories = () => [
    ['all', tr('全部任务', 'All tasks')],
    ...Object.keys(lanes).map((k) => [k, laneTitle(k)]),
  ];
  function chooseGroup(t, k) {
    return k === 'all' || k === t.category;
  }
  // The task header shares the page's navigation, language and artwork.
  function taskHeader() {
    const unproved = T.filter(t => t.type === 'proof').length;
    $('intro').innerHTML =
      `<h1>${tr('参与研究', 'Contribute to research')}</h1><p>${tr('当前有 <b>' + T.length + '</b> 项任务，其中 <b>' + unproved + '</b> 个待证命题均可独立认领。', 'Explore <b>' + T.length + '</b> ' + noun(T.length, 'task') + ', including <b>' + unproved + '</b> ' + noun(unproved, 'proposition') + ' you can prove independently.')}</p><div class="hbuttons"><button class="action" data-act="agent">${I('spark')}${tr('让 AI 帮我选任务', 'Let AI pick a task')}</button><button class="reverse" data-act="lookup">${I('fork')}${tr('查找证明路径', 'Explore proof paths')}</button>${link(live + md('CONTRIBUTING'), tr('贡献指南', 'Guide'))}</div>`;
    $('searchIcon').innerHTML = I('search');
    $('task-query').placeholder = tr('搜索模型、判据或命题 ID', 'Search tasks or IDs');
    $('task-query').setAttribute('aria-label', $('task-query').placeholder);
    $('foot').innerHTML =
      `<span>${tr('数据版本', 'Source')} ${link(src + md('STATUS'), versionLabel, false)}</span><button data-act="explain">${tr('任务来源与推荐规则', 'Data and ranking')} ${I('chevron')}</button>`;
    $('about').innerHTML =
      `<details><summary>${tr('如何计算任务数和下游影响？', 'How do task counts and impact work?')}</summary><p>${rules()}</p></details>`;
  }
  function rules() {
    return tr(
      '每个待证命题均可独立认领。推荐排序按完成该项证明后，生成器预计能额外证明的命题数量从多到少排列。直接和间接推论合并去重，排除命题本身。同一推论可能有多条路径，不同任务的数量不能直接相加。推论数不代表证明难度。每份新增或变更的证明仍需验收。',
      'You can claim any unproved proposition. Recommendations rank tasks by the number of additional proofs the generator could compose after that one proof. Both direct and indirect consequences are counted once, excluding the selected proposition. Different tasks can lead to the same result. This count does not measure difficulty. Every new or changed proof requires verification.',
    );
  }

  const otherTitles = (key) =>
    Object.values(SITE.data).flatMap((d) =>
      [...d.models, ...d.criteria].filter((c) => c.id === key).map((c) => c.title),
    );
  const searchText = (t) =>
    [
      t.id,
      goal(t),
      question(t),
      t.category && lanes[t.category]?.name,
      t.boundary,
      boundary(t),
      expName(t.expectation),
      t.expectation,
      t.bib,
      t.ev,
      evidenceLabels[t.ev],
      t.criteria.map(otherTitles),
      otherTitles(t.model),
      Object.values(SITE.data).map(
        (d) => d.models.find((m) => m.id === t.model)?.domains.find((x) => x.id === t.condition)?.name,
      ),
      t.reference,
      t.title,
      t.summary,
      t.statement,
    ]
      .flat(4)
      .filter(Boolean)
      .join(' ')
      .toLowerCase();
  function matchesWords(t, query) {
    const exact = query.trim();
    if (Object.hasOwn(M, exact)) return t.id === exact;
    const words = exact.toLowerCase().split(/\s+/).filter(Boolean);
    if (!words.length) return true;
    const field = searchText(t);
    return words.every((word) => field.includes(word));
  }
  function matches(t) {
    return (
      (!S.model || t.model === S.model) &&
      (!S.criterion || t.criteria.includes(S.criterion)) &&
      (!S.boundary || t.boundary === S.boundary || t.boundaries?.includes(S.boundary)) &&
      matchesWords(t, S.q)
    );
  }
  const sorts = () => [
    ['rank', tr('推荐 · 推论最多', 'Most implications')],
    ['name', tr('按模型名称', 'Model name')],
    ['criterion', tr('按判据名称', 'Criterion name')],
  ];
  function selectRow(key, label, entries, sort = false) {
    const opts = sort ? entries : [['', label], ...entries],
      shown = opts.find(([k]) => k === S[key])?.[1] || label;
    return `<label class="select ${sort ? 'sort' : ''} ${!sort && S[key] ? 'changed' : ''}" title="${esc(shown)}">${sort ? I('sort') : ''}<span>${esc(shown)}</span>${sort ? '' : I('down')}<select aria-label="${esc(label)}" id="filter-${key}" data-task-filter="${key}">${opts.map(([k, v, count]) => `<option value="${esc(k)}" ${S[key] === k ? 'selected' : ''} ${count === 0 && S[key] !== k ? 'disabled' : ''}>${esc(v)}${count == null ? '' : ' (' + count + ')'}</option>`).join('')}</select></label>`;
  }
  function ordering(a, b) {
    if (S.sort === 'name')
      return (model(a) || '').localeCompare(model(b) || '', tr('zh', 'en')) || byImpact(a, b);
    if (S.sort === 'criterion')
      return (
        (title(a.criterion) || '').localeCompare(title(b.criterion) || '', tr('zh', 'en')) || byImpact(a, b)
      );
    return byImpact(a, b);
  }
  const collect = (key, f) =>
    [
      ...new Set(T.flatMap((t) => (key === 'boundary' ? t.boundary || t.boundaries || [] : t[key] || []))),
    ].map((k) => [k, f(k)]);
  // Counts on category tabs refer to the whole catalog. Evidence counts reflect the active filters.
  function filters() {
    const base = T.filter(matches);
    const pool = S.ev ? base.filter((t) => t.type === 'proof' && t.ev === S.ev) : base;
    const evidence = Object.keys(evidenceLabels).map((k) => [
      k,
      evName(k),
      base.filter((t) => t.type === 'proof' && t.ev === k).length,
    ]);
    filtered = pool.filter((t) => chooseGroup(t, S.cat)).sort(ordering);
    renderLane();
    $('tabs').innerHTML = categories()
      .map(
        ([k, label]) =>
          `<button class="${k === S.cat ? 'on' : ''}" aria-pressed="${k === S.cat}" data-act="category" data-value="${k}">${label}<small>${T.filter((t) => chooseGroup(t, k)).length}</small></button>`,
      )
      .join('');
    $('filters').innerHTML =
      selectRow('model', tr('模型', 'Model'), collect('model', title)) +
      selectRow('criterion', tr('判据', 'Criterion'), collect('criteria', title)) +
      selectRow('boundary', tr('边界', 'Boundary'), collect('boundary', bname)) +
      selectRow('ev', tr('科学依据', 'Scientific evidence'), evidence) +
      `<span class="shown">${tr('共 ' + filtered.length + ' 项', filtered.length + ' tasks')}</span>` +
      selectRow('sort', tr('排序', 'Sort by'), sorts(), true);
    const tips = [
      S.model && title(S.model),
      S.criterion && title(S.criterion),
      bname(S.boundary),
      S.ev && evName(S.ev),
      S.q && '“' + S.q + '”',
    ].filter(Boolean);
    $('info').innerHTML = tips.length
      ? `<span>${tr('找到 ' + filtered.length + ' 项任务', 'Found ' + filtered.length + ' tasks')} · ${esc(tips.join(' · '))}</span><button data-act="reset">${tr('重置筛选', 'Reset filters')}</button>`
      : '';
    if (S.page > Math.max(0, Math.ceil(filtered.length / limit) - 1)) S.page = 0;
  }
  const iconFor = (t) => lanes[t.category].icon;
  function card(t) {
    const n = t.effects.length;
    const subtitle = t.type === 'verification' || preparation(t)
      ? stageWord(t.stage)
      : isDefinition(t)
      ? tr('待补 Lean 定义', 'Lean definition needed')
      : t.ev === 'relation'
        ? tr('前提待形式化', 'Missing hypotheses')
        : t.ev === 'expectation'
          ? tr('草稿', 'Draft')
          : auxiliary(t)
            ? tr('待证明', 'Awaiting proof')
            : tr('预期', 'Expected to ') + expName(t.expectation);
    const field = t.model
      ? title(t.model)
      : t.criterion
        ? title(t.criterion)
        : tr('判据之间的关系', 'Criterion relations');
    const impact =
      t.type === 'proof'
        ? `<button class="impact" data-act="impact" data-id="${t.id}" title="${tr('查看潜在下游影响', 'Explore potential impact')}">${I('fork')}${hypothetical(n)}</button>`
        : '';
    return `<article class="task ${selected === t ? 'active' : ''}" data-task-row="${t.id}"><div class="between"><div class="task-meta"><span class="task-tag ${t.category}">${I(iconFor(t))}${laneTitle(t.category)}</span>${esc(subtitle)}</div>${impact}</div><h3><button data-act="select" data-id="${t.id}" aria-pressed="${selected === t}">${esc(question(t))}</button></h3><div class="taskFoot"><span>${I('atom')} ${esc(field)}</span><i class="dot"></i><span class="boundary">${esc(boundary(t))}</span><button class="tinycopy" data-act="copy" data-id="${t.id}">${I('copy')}${tr('复制指令', 'Copy prompt')}</button></div></article>`;
  }
  function renderList() {
    const nums = Math.ceil(filtered.length / limit),
      p = S.page;
    $('list').innerHTML =
      filtered
        .slice(p * limit, (p + 1) * limit)
        .map(card)
        .join('') ||
      `<div class="task-empty"><h3>${tr('没有匹配的任务', 'No matching tasks')}</h3><p>${tr('换一个关键词或放宽筛选条件。', 'Try another search or a broader filter.')}</p><button data-act="reset" class="outline">${tr('查看全部任务', 'View all tasks')}</button></div>`;
    const btn = (i, k, cls = '') =>
      `<button data-act="page" data-value="${i}" class="${cls}" aria-label="${tr('第 ' + (i + 1) + ' 页', 'Page ' + (i + 1))}" ${i < 0 || i >= nums ? 'disabled' : ''}>${k}</button>`;
    let pagination = [btn(p - 1, I('back'))];
    for (let i = 0; i < nums; i++) {
      if (nums <= 6 || i === 0 || i === nums - 1 || Math.abs(p - i) <= 1)
        pagination.push(btn(i, i + 1, i === p ? 'on' : ''));
      else if (pagination.at(-1) !== '…') pagination.push('…');
    }
    pagination.push(btn(p + 1, I('chevron')));
    $('pages').innerHTML =
      nums > 1
        ? `<span>${p * limit + 1}–${Math.min((p + 1) * limit, filtered.length)} / ${filtered.length}</span>${pagination.join('')}`
        : '';
  }
  function sync(top = false) {
    filters();
    selected = filtered[S.page * limit] || null;
    tab = 'detail';
    renderList();
    panel();
    save();
    if (top) $('work').scrollIntoView({ block: 'start' });
  }
  function proofLinks(t) {
    if (preparation(t)) return link(guideURL(t.ev), tr('登记指南', 'Registration guide'));
    if (t.ev === 'relation')
      return (
        link(src + t.document, tr('关系原文', 'Statement')) +
        link(
          live + md('tasks/registry/relations/README') + tr('#判据之间的关系', '#relations-between-criteria'),
          tr('登记指南', 'Registration guide'),
        ) +
        link(live + md('Lean4QIntegrability/Criteria/README'), tr('判据形式化', 'Lean guide'))
      );
    if (isDefinition(t))
      return (
        link(spec(subject(t)), tr('定义原文', 'Specification')) +
        link(guideURL(t.ev), tr('形式化指南', 'Lean guide'))
      );
    if (t.ev === 'expectation') return link(guideURL(t.ev), tr('登记指南', 'Registration guide'));
    return (
      link(src + (t.lean?.[0] || t.statement_file), tr('Lean 命题', 'Lean statement')) +
      (t.registration ? link(src + t.registration, tr('原始登记', 'Registry')) : '') +
      link(live + md('Lean4QIntegrability/Results/README'), tr('证明指南', 'Proof guide'))
    );
  }
  function heading(t) {
    let name =
      t.ev === 'relation'
        ? tr('形式化额外前提', 'Formalize extra hypotheses')
        : isDefinition(t)
          ? title(subject(t))
          : auxiliary(t)
            ? auxiliaryName(t)
            : model(t);
    if (preparation(t) || t.type === 'verification') name = question(t);
    const dest = t.document ? src + t.document : auxiliary(t) ? src + t.statement_file : spec(subject(t));
    const sub =
      t.type === 'proof' && !auxiliary(t)
        ? link(spec(t.criterion), title(t.criterion), false) +
          `<span class="result">${tr('预期', 'Expected to ')}${expName(t.expectation)}</span>`
        : laneTitle(t.category);
    return `<h2>${link(dest, name)}</h2><div class="chipline">${sub}<i class="dot"></i>${esc(boundary(t))}</div>`;
  }
  function mathbox(t) {
    if (t.ev === 'relation' || auxiliary(t)) return `<div class="notice">${esc(description(t))}</div>`;
    if (t.ev === 'criterion') return rich(catalog[t.criterion]?.summary);
    const domain = localDomain(t),
      a = domain?.form || catalog[t.model]?.formula,
      b = domain?.values;
    return a
      ? `<div class="formula"><div>${math(a)}</div>${b && b.startsWith('$') ? '<div>' + math(b) + '</div>' : ''}</div>`
      : '';
  }
  function section(name, body) {
    return `<details class="task-more"><summary>${esc(name)}</summary>${body}</details>`;
  }
  const label = (str, icon = '') => `<div class="label">${icon ? I(icon) : ''}${str}</div>`;
  const brief = (t, n) => `<div class="monobox">${esc(n || t.id)}</div>`;
  function impactLink(t) {
    const n = t.effects.length,
      direct = t.effects.filter((e) => e.level === 1).length;
    if (!n) return '';
    return `<button class="impactbox" data-act="panel" data-value="impact">${I('fork')}<span><b>${hypothetical(n)}</b>　${tr('直接 ' + direct + ' · 间接 ' + (n - direct), direct + ' direct · ' + (n - direct) + ' indirect')}</span>${I('chevron')}</button>`;
  }
  function idLine(t) {
    return (
      label(tr('任务 ID', 'Task ID')) +
      brief(t) +
      `<button class="textlink" data-act="id">${I('copy')}${tr('复制 ID', 'Copy ID')}</button>`
    );
  }
  function detail(t) {
    let body = heading(t) + mathbox(t),
      links = `<div class="links">${proofLinks(t)}</div>`;
    if (t.type === 'verification') {
      body += label(stageWord(t.stage), 'book') + proofDetails(t, false) + links;
    } else if (preparation(t)) {
      body += rich(t.blockers.join(' ')) + links;
    } else if (isDefinition(t)) {
      const entry = catalog[subject(t)];
      body +=
        (t.ev === 'model' ? rich(entry?.summary) : '') +
        label(tr('本次工作', 'What to do'), 'box') +
        rich(l(lanes[t.ev].note)) +
        (t.condition ? label(esc(t.condition)) + rich(t.domain || localDomain(t)?.condition) : '') +
        links;
    } else if (t.ev === 'expectation') {
      body += rich(t.summary) + rich(t.gaps.join('\n')) + links;
    } else if (auxiliary(t)) {
      body += label(tr('Lean 声明', 'Lean declaration')) + brief(t, t.statement) + links + impactLink(t);
    } else if (t.ev === 'relation') {
      body +=
        label(tr('缺少的定义', 'Missing definition'), 'box') +
        rich(t.blockers.join(' ')) +
        label(tr('关系陈述', 'Claim')) +
        rich(t.conclusion) +
        links +
        section(tr('查看原文中的前提', 'Read original hypotheses'), rich(t.hypotheses));
    } else {
      if (t.summary) {
        body +=
          label(tr('科学依据', 'Scientific evidence') + (t.ev ? ' · ' + evName(t.ev) : ''), 'book') +
          rich(t.summary);
        if (t.reference_url)
          body += `<div class="links">${link(t.reference_url, [t.reference || t.bib].filter(Boolean).join(' · '))}</div>`;
      } else {
        body +=
          label(tr('证明目标', 'Proof goal'), 'formula') +
          rich(goal(t)) +
          label(tr('参数子域', 'Parameter domain')) +
          rich(localDomain(t)?.condition || t.domain);
      }
      body +=
        links +
        `<div class="links"><a href="${at('model', t.model, t.boundary, t.condition)}">${tr('查看该子域的研究成果', 'Results for this subdomain')} ${I('chevron')}</a></div>` +
        impactLink(t);
      body += section(
        tr('数学命题与参数域', 'Statement and domain'),
        label(tr('精确子域', 'Exact subdomain') + ' · ' + esc(t.condition)) +
          rich(localDomain(t)?.condition || t.domain) +
          label(tr('Lean 声明', 'Lean declaration')) +
          brief(t, t.statement + '\n\n' + t.lean[1]) +
          label(tr('完整判别条件', 'Full criterion condition')) +
          rich(catalog[t.criterion]?.condition) +
          `<div class="links">${link(spec(t.criterion), tr('适用范围与原文', 'Scope and specification'))}</div>`,
      );
    }
    if (t.target && t.type !== 'verification') body += proofDetails(t, false);
    body += section(
      tr('任务 ID 与 Agent 指令', 'Target ID and agent prompt'),
      idLine(t) +
        brief(t, promptFor(t)) +
        `<button class="textlink" data-act="preview">${I('eye')}${tr('编辑指令', 'Edit prompt')}</button>`,
    );
    return body;
  }
  function taskRow(n, caption) {
    let t = M[n];
    if (!t) return '';
    return `<button class="linkrow" data-act="visit" data-id="${n}"><span><small>${esc(caption)}</small><b>${esc(t.type === 'formal' ? question(t) : goal(t))}</b></span>${I('chevron')}</button>`;
  }
  // A missing premise is itself selectable. For an existing proof, link the receipt.
  function premise(n, root, special = false) {
    const node = N[n];
    if (!node && !M[n]) return brief({}, n);
    if (n === root)
      return `<div class="notice">${esc(tr('假设已完成', 'Assume proved'))} · ${esc(goal(M[n]))}</div>`;
    if (M[n]) return taskRow(n, special ? tr('需先组合', 'Prior step') : tr('尚待完成', 'Still needed'));
    const addr = node.document || node.statement_file || node.receipt,
      caption = stageWord(node.stage);
    let name =
      node.kind === 'specialization'
        ? model(node) +
          tr(' 是 ', ' is a special case of ') +
          (localDomain({ model: node.general_model, condition: node.general_condition })?.name ||
            node.general_condition) +
          tr(' 的特例', '')
        : node.relation
          ? (node.criteria || []).map(title).join(' · ')
          : node.criterion
            ? goal(node)
            : n;
    const receipt =
      node.receipt && addr !== node.receipt ? link(src + node.receipt, tr('验收记录', 'Receipt')) : '';
    if (!addr) return brief({}, n);
    return `<div class="saved"><a class="linkrow" href="${esc(src + addr)}" target="_blank" rel="noopener"><span><small>${caption} · ${esc(ruleName(node.kind) || bname(node.boundary))}</small><b>${esc(name)}</b></span>${I('arrow')}</a>${receipt}</div>`;
  }
  function gapText(g) {
    if (g.hypotheses)
      return (
        tr('需逐点核对额外前提', 'Extra hypotheses need checking') +
        (g.predicate?.declaration ? ' · ' + g.predicate.declaration : '')
      );
    if (g.domain) return tr('缺少目标子域包含于作用域的证明。', 'Domain containment is missing.');
    if (g.applicability)
      return tr('需证明判据在整个子域适用。', 'Applicability throughout the subdomain is missing.');
    if (g.statement) return tr('前提命题尚未生成。', 'A prerequisite statement is missing.');
    if (g.proof) return tr('缺少一项证明。', 'A proof is missing.');
    return '';
  }
  function paths(t, withRoutes = true) {
    if (t.type === 'verification')
      return heading(t) + proofDetails(t, false) + candidatePaths(D.paths.filter(p => p.target === t.id));
    if (preparation(t)) return heading(t) + rich(t.blockers.join(' '));
    if (t.type === 'formal') {
      if (t.ev === 'relation')
        return (
          heading(t) +
          label(tr('待形式化的额外前提', 'Hypotheses to formalize')) +
          rich(t.hypotheses) +
          `<div class="links">${proofLinks(t)}</div>`
        );
      if (t.ev === 'expectation') return heading(t) + rich(t.summary) + rich(t.gaps.join('\n'));
      const entry = catalog[subject(t)];
      return (
        heading(t) +
        (entry?.settings || []).map(([k, v]) => label(esc(k)) + rich(v)).join('') +
        (t.ev === 'criterion'
          ? rich(entry?.condition)
          : (entry?.domains || []).map((d) => label(esc(d.id)) + rich(d.condition)).join('')) +
        `<div class="links">${proofLinks(t)}</div>`
      );
    }
    let a = heading(t);
    const starters = t.upstream;
    if (withRoutes && starters.length)
      a +=
        label(tr('其他可选路径', 'Alternative routes'), 'fork') +
        `<p class="hint">${tr('可以直接证明当前命题，也可以独立证明以下任一命题，再由生成器组合证明。', 'You may prove this proposition directly, or establish any one of the following results to enable a composed proof.')}</p>` +
        routeChoices(t);
    a += label(tr('候选路径', 'Candidate paths') + ' · ' + t.paths.length);
    if (!t.paths.length)
      a += rich(
        tr('当前未找到关系路径，可以直接尝试证明。', 'No relation path was found. Try a direct proof.'),
      );
    for (const [j, r] of t.paths.entries()) {
      const mismatch = r.matches_expectation === false,
        blocked = r.status === 'blocked';
      const state = r.proved_contradiction
        ? tr('已证矛盾', 'Proved contradiction')
        : mismatch
        ? tr('与预期不符', 'Different verdict')
        : blocked
          ? tr('受阻', 'Blocked')
          : r.gaps.length
            ? tr('缺 ' + r.gaps.length + ' 项', 'Missing ' + r.gaps.length)
            : tr('证明项齐全', 'Complete');
      a += `<div class="route"><h4>${j + 1}. ${esc(ruleName(r.rule))}${r.direction === 'reverse' ? (r.rule === 'implies' ? tr(' · 逆否', ' · contrapositive') : tr(' · 反向', ' · reverse')) : ''}<small>${state}</small></h4>`;
      if (r.gaps.some((g) => g.proof && t.effects.some((e) => e.id === g.proof)))
        a += `<div class="notice">${tr('所缺的证明也可能由本目标推出。采用这条路径时，需要独立证明该前提，避免循环论证。', 'A missing proof could itself follow from this target. Establish that premise independently to avoid a circular argument.')}</div>`;
      if (blocked || r.status === 'conflict') {
        const records = r.counterexample?.receipts || r.receipts;
        for (const [name, path] of Object.entries(records))
          a += path ? link(src + path, name) : brief(t, name + ' · ' + W.no_record);
      }
      if (mismatch || blocked)
        a += `<div class="gap">${tr('此路径不能直接用于当前预期，请核对。', 'Do not use this path for the current expectation without review.')}</div>`;
      a +=
        r.gaps.map((g) => `<div class="gap">· ${esc(gapText(g))}</div>`).join('') +
        [...new Set(r.inputs)].map((n) => premise(n, t.id)).join('') +
        '</div>';
    }
    return (
      a +
      section(
        tr('本地核对命令', 'Inspect locally'),
        brief(t, 'python3 tasks/explain.py ' + t.id + ' --json'),
      ) +
      `<div class="links">${proofLinks(t)}</div>`
    );
  }
  function impact(t) {
    let a = heading(t);
    if (t.type === 'verification')
      return a + label(tr('实际使用此证明的目标', 'Targets using this proof')) +
        [...t.users.direct, ...t.users.indirect].map(n => taskRow(n, stageWord(N[n]?.stage)) || brief(t, n)).join('');
    if (t.type === 'formal') {
      const rel = t.related || [];
      if (t.ev !== 'relation') return a + rich(l(lanes[t.ev].note));
      return (
        a +
        `<p class="notice">${tr('形式化只补齐定义。下方仅列出引用这项声明的待证路径，尚不能据此推出结论。', 'Formalization supplies a definition. The targets below cite this missing statement but require further work.')}</p>` +
        label(tr('关联待证目标', 'Related targets') + ' · ' + rel.length) +
        rel.map((n) => taskRow(n, tr('缺少关系声明', 'Missing relation'))).join('')
      );
    }
    a += label(tr('假设推演 · 不计入已验收成果', 'Hypothetical · excluded from verified results'));
    const dirs = t.effects.filter((e) => e.level === 1).length;
    const n = t.effects.length;
    a += `<div class="notice">${tr(
      '完成这项证明后，生成器预计能为另外 <b>' + n + '</b> 个目标自动组合证明。每份证明仍需验收。',
      'With this proof, the generator could compose proofs for <b>' + n + '</b> other ' + noun(n, 'target') + '. Each proof still requires verification.',
    )}</div>`;
    if (!t.effects.length)
      return (
        a +
        rich(
          tr(
            '目前没有仅靠补齐这一项就能组合的下游证明。',
            'No downstream proof can be composed by adding only this one.',
          ),
        )
      );
    for (const [direct, group] of [
      [true, dirs],
      [false, t.effects.length - dirs],
    ]) {
      if (!group) continue;
      a +=
        label((direct ? tr('直接影响', 'Direct') : tr('间接影响', 'Indirect')) + ' · ' + group, 'fork') +
        '<div class="flowline">';
      for (const e of t.effects.filter((e) => (e.level === 1) === direct)) {
        const dest = M[e.id];
        a += `<button class="linkrow ${direct ? '' : 'indirect'}" data-act="trace" data-id="${e.id}"><span><small>${tr('第 ' + e.level + ' 层', 'Level ' + e.level)} · ${esc(ruleName(e.rule))} · ${tr('预期', 'Expected to ')}${expName(dest.expectation)}</small><b>${esc(model(dest))} · ${esc(title(dest.criterion))}</b></span>${I('chevron')}</button>`;
      }
      a += '</div>';
    }
    return a + section(tr('推演方法与局限', 'Method and limits'), `<p class="hint">${rules()}</p>`);
  }
  function trace(id, origin = selected) {
    const map = Object.fromEntries(origin.effects.map((x) => [x.id, x])),
      seen = new Set(),
      steps = [];
    function add(n) {
      if (!map[n] || seen.has(n)) return;
      seen.add(n);
      map[n].inputs.forEach(add);
      steps.push(map[n]);
    }
    add(id);
    let a = taskRow(
      origin.id,
      tr('查看上游任务 · 假设该证明已完成', 'Open upstream task · Assuming this proof'),
    );
    for (const [j, e] of steps.entries()) {
      a += `<div class="route"><h4>${j + 1} · ${ruleName(e.rule)} ${e.direction === 'reverse' ? (e.rule === 'implies' ? tr('（逆否）', '(contrapositive)') : tr('（反向）', '(reverse)')) : ''}</h4>${label(tr('预期得到', 'Expected result'))}${taskRow(e.id, tr('打开此命题', 'Open this proposition'))}${label(tr('所需前提', 'Inputs'))}${e.inputs.map((n) => premise(n, origin.id, true)).join('')}</div>`;
    }
    modal(tr('下游推演路径', 'Downstream proof path'), a, true);
  }

  function panel(show = false) {
    let t = selected,
      root = $('inspector');
    root.setAttribute('aria-label', tr('任务详情', 'Task details'));
    root.hidden = !t;
    if (!t) {
      root.innerHTML = '';
      root.classList.remove('open');
      return;
    }
    let options = [
      ['detail', tr('任务详情', 'Details')],
      ['paths', t.type === 'formal' ? tr('数学定义', 'Definition') : tr('证明路径', 'Proof paths')],
      ['impact', t.type === 'formal' ? tr('关联目标', 'Related') : tr('下游影响', 'Impact')],
    ];
    let buttons = options
      .map(
        ([k, v]) =>
          `<button data-act="panel" data-value="${k}" class="${tab === k ? 'on' : ''}" aria-pressed="${tab === k}">${v}${k === 'impact' ? '<span class="ct">' + (t.type === 'verification' ? t.users.direct.length + t.users.indirect.length : t.related?.length || t.effects.length) + '</span>' : ''}</button>`,
      )
      .join('');
    let xp = tr('展开详情', 'Expand details'),
      pv = tr('预览与编辑指令', 'Preview or edit prompt');
    const box = tab === 'detail' ? detail(t) : tab === 'paths' ? paths(t) : impact(t);
    root.innerHTML = `<div class="panelnav">${buttons}<button class="openbig" data-act="expand" title="${xp}" aria-label="${xp}">${I('expand')}</button><button class="back" data-act="back" aria-label="${tr('关闭', 'Close')}">${I('close')}</button></div>
 <div class="panelbody" tabindex="0">${box}</div>
 <div class="panelact"><div class="split"><button class="action" data-act="copy">${I('copy')}${tr('复制 Agent 指令', 'Copy agent prompt')}</button><button class="action" data-act="preview" title="${pv}" aria-label="${pv}">${I('eye')}</button></div><button class="outline" data-act="claim">${I('user')}${tr('认领任务', 'Claim')}</button></div>`;
    if (!mobile()) {
      const body = root.querySelector('.panelbody'),
        anchor = body.querySelector('.formula') || body.querySelector('.chipline');
      anchor.after(root.querySelector('.panelact'));
    }
    if (show && mobile() && !root.classList.contains('open')) {
      panelFocus = document.activeElement;
      root.classList.add('open');
      root.querySelector('.back').focus({ preventScroll: true });
    }
  }
  function closePanel() {
    $('inspector').classList.remove('open');
    panelFocus?.focus?.({ preventScroll: true });
  }
  function setTask(n, section = 'detail', reveal = true) {
    let t = M[n];
    if (!t) return;
    let i = filtered.indexOf(t),
      go = i < 0 || Math.floor(i / limit) !== S.page;
    if (i < 0) {
      Object.assign(S, defaults);
      $('task-query').value = '';
      filters();
      i = filtered.indexOf(t);
    }
    S.page = Math.floor(i / limit);
    selected = t;
    tab = section;
    if (go) renderList();
    for (const row of document.querySelectorAll('.task')) {
      const on = row.dataset.taskRow === n;
      row.classList.toggle('active', on);
      row.querySelector('h3 button').setAttribute('aria-pressed', on);
    }
    panel(reveal);
    save(true);
    if (!mobile() && reveal) {
      let row = document.querySelector('.task.active'),
        r = row?.getBoundingClientRect();
      if (go || r?.top < 72 || r?.bottom > innerHeight) row?.scrollIntoView({ block: 'center' });
    }
  }
  function save(push = false) {
    const p = new URLSearchParams();
    if (selected) p.set('task', selected.id);
    for (const k of ['cat', 'q', 'model', 'criterion', 'boundary', 'ev', 'sort'])
      if (S[k] !== defaults[k]) p.set(k, S[k]);
    if (tab !== 'detail') p.set('view', tab);

    try {
      history[push ? 'pushState' : 'replaceState'](null, '', at('participate') + (p.size ? '?' + p : ''));
    } catch {}
  }
  function restore() {
    updateData();
    const p = new URLSearchParams(location.hash.split('?')[1]);
    Object.assign(S, defaults);
    for (const k of ['cat', 'q', 'model', 'criterion', 'boundary', 'ev', 'sort'])
      if (p.has(k)) S[k] = p.get(k);
    const t = Object.hasOwn(M, p.get('task')) ? M[p.get('task')] : null;
    // A selected target survives a language switch even if a translated search
    // string or a stale set of shared filters would otherwise hide it.
    if (!Object.hasOwn(evidenceLabels, S.ev)) S.ev = '';
    if (!categories().some(([k]) => k === S.cat)) S.cat = 'all';
    if (!sorts().some(([k]) => k === S.sort)) S.sort = 'rank';
    if (t && (!matches(t) || !chooseGroup(t, S.cat) || (S.ev && S.ev !== t.ev))) Object.assign(S, defaults);
    $('task-query').value = S.q;
    taskHeader();
    filters();
    if (t && filtered.includes(t)) {
      selected = t;
      S.page = Math.floor(filtered.indexOf(t) / limit);
    } else selected = p.has('task') ? null : filtered[0] || null;
    tab = ['paths', 'impact'].includes(p.get('view')) ? p.get('view') : 'detail';
    renderList();
    panel(!!t && filtered.includes(t) && mobile());
    if (p.has('task') && !t) {
      const finished = N[p.get('task')];
      $('info').innerHTML =
        `<span>${tr('该任务已不在待办列表中。', 'This task is no longer listed.')} ${finished?.criterion ? `<a href="${at('model', finished.model, finished.boundary, finished.condition)}">${tr('查看研究成果', 'View result')}</a>` : ''}</span>`;
    }
  }
  // Prompts name the chosen target and the exact source used to build this page.
  const adaptationStep = () =>
    tr(
      '请先对照原文核对假设、参数范围、边界条件和判据，说明哪些论证可以沿用、哪些需要补证。若结论不匹配，请标注原文位置并报告差异，保留原命题。',
      'First compare the assumptions, parameter domain, boundary conditions and criterion with the paper. Identify reusable arguments and proof gaps. If the conclusions differ, cite the passage and report the discrepancy, keeping the target unchanged.',
    );
  const verification = () =>
    tr(
      '完成证明后，请检查生成器自动组合出的下游证明，逐一验收所有新增或变更的证明，并将验收记录随同一份 PR 草稿提交给我审核。',
      'After the proof, check automatically composed downstream proofs. Verify every new or changed proof and include all receipts in the same draft PR for my review.',
    );
  function promptFor(t) {
    const prefix = tr(
      '请阅读 ' + G + ' 仓库根目录的 AGENTS.md，按项目指引帮我完成以下任务。',
      'Read AGENTS.md at the root of ' + G + ' and follow its instructions.',
    );
    const version = tr('参考版本', 'Snapshot') + ' ' + versionLabel;
    const start = tr(
      '请先核对最新版本、已有推论及开放的 Issue 和 PR，避免重复工作。',
      'First check the latest version, corollaries and open issues and PRs for duplicate work.',
    );
    let job = '',
      key = '';
    if (t.type === 'verification') {
      job = tr(
        '已有证明。请核对所选证明和实际前提的验收记录，区分元数据核对和独立重放。按路径定位并报告缺口，保留命题和选路。',
        'A proof already exists. Check its record and each actual premise. Separate metadata checks from independent replay. Report gaps by path and preserve the statement and proof selection.',
      );
      const v = t.verification;
      key = [t.id, stageWord(t.stage), v.record, ...v.fields,
        ...v.upstream_gaps.flatMap(g => g.paths.map(p => p.join(' → ') + ' · ' + [g.reason, ...g.fields].join(' ')))].join('\n');
    } else if (preparation(t)) {
      job = question(t) + '\n' + t.blockers.join('\n');
      key = t.id + ' · ' + boundary(t) + '\n' + guideURL(t.ev);
    } else if (isDefinition(t)) {
      job = question(t) + ' · ' + boundary(t) + '\n' + l(lanes[t.ev].note);
      key = tr('目录 ID', 'Catalog ID') + '  ' + subject(t) + '\n' + spec(subject(t));
    } else if (t.ev === 'expectation') {
      job = question(t) + '\n' + t.gaps.join('\n') + '\n' + l(lanes.expectation.request);
      key = t.id + ' · ' + boundary(t) + '\n' + guideURL(t.ev);
    } else if (t.ev === 'relation') {
      job =
        tr(
          '这条判据关系已登记。请核对原文的额外前提，在' +
            boundary(t) +
            '下形式化前提谓词，并补齐 [relation.hypotheses] 映射。按项目审核通道分别准备定义和登记更新，检查生成的命题。',
          'For this registered relation, check the extra hypotheses in the source, formalize their predicate for ' +
            boundary(t) +
            ' and complete its [relation.hypotheses] mapping. Prepare definition and mapping updates in their review lanes and inspect the generated proposition.',
        ) +
        '\n' +
        [t.title, t.hypotheses, guideURL('relation')].filter(Boolean).join('\n');
      key = tr('关系目标 ID', 'Relation target ID') + '  ' + t.id + '\n' + src + t.document;
    } else {
      const proof =
        tr(
          '请用 Lean 证明以下指定命题，保留原有陈述和假设。比较直接证明与可用的组合路径，选择可行的方案。若需要改换研究目标，请先征得我的同意。',
          'Prove the specified Lean target with its statement and assumptions intact. Compare a direct proof with available proof paths. Ask me before switching targets.',
        ) +
        ' ' +
        verification();
      const citation = [t.bib, t.reference, t.reference_url].filter(Boolean).join(' · ');
      job = [t.ev === 'literature_to_adapt' ? adaptationStep() : '', proof, citation]
        .filter(Boolean)
        .join('\n');
      key = [t.id, goal(t), evName(t.ev), guideURL('proof')].filter(Boolean).join('\n');
    }
    if (t.target) {
      key += '\n' + [
        [t.system, t.boundary, t.model, t.condition, t.sizes, t.general_model, t.general_condition,
          t.general_sizes, t.criterion, t.expectation].filter(Boolean).join(' · '),
        t.statement, t.hypothesis, t.ev !== 'relation' && t.hypotheses,
        t.ev !== 'relation' && t.document && src + t.document,
        t.registration && src + t.registration,
        t.proof_file && src + t.proof_file,
        t.receipt && src + t.receipt,
        t.type === 'verification' && guideURL('proof'),
        t.lean?.[0] ? src + t.lean[0] : t.statement_file && src + t.statement_file,
        'python3 tasks/status.py --target ' + t.id + ' --json --lang ' + LANG,
        'python3 tasks/explain.py ' + t.id + ' --json --lang ' + LANG,
        tr('请保留尺寸、量词和全部前提，区分文献、猜想、已验收成果与假设推演。',
           'Preserve sizes, quantifiers and all hypotheses. Distinguish literature, conjectures, verified results and hypothetical consequences.'),
      ].filter(Boolean).join('\n');
    }

    return [
      prefix + ' ' + start,
      job,
      key + '\n' + version,
      tr(
        '请报告实际完成的工作、验证结果和遗留问题。未经我确认，请勿发布。',
        'Report work completed, checks and remaining gaps. Ask me before publishing.',
      ),
    ].join('\n\n');
  }
  function autoPrompt(restrict = $('restrict')?.checked) {
    const intro = tr(
      '请先阅读 ' + G + ' 仓库根目录的 AGENTS.md，根据最新仓库状态核对待办、已知推论和公开认领情况。',
      'Read AGENTS.md in ' + G + ' and check the latest open tasks, corollaries and public claims.',
    );
    let jobs = [
      tr(
        '请选择一项你有把握完成的贡献，说明选择理由，然后尝试完成任务、运行项目检查并准备可供我审核的改动。',
        'Choose a contribution you are confident you can finish, explain the choice, do the work, run the checks and prepare changes for review.',
      ),
      tr(
        '请选择一个你有把握推进的待证命题，保持命题及假设不变，尝试用 Lean 完成证明并通过验收。',
        'Choose an unproved proposition you can make progress on. Keep the statement and hypotheses intact, try a Lean proof and run verification.',
      ),
      tr(
        '请比较当前任务的依据、可行性和证明依赖，推荐最多三项研究工作。区分直接与间接影响，不把潜在推论当成已验收结论。',
        'Compare evidence, feasibility and dependencies. Recommend three tasks and distinguish direct from indirect effects. Separate potential corollaries from verified results.',
      ),
      tr(
        '请先询问我的研究背景、兴趣和 Lean 经验，再推荐最多三项适合我的工作，说明已有线索和仍需解决的问题。等我选定后再协助完成。',
        'Ask about my interests, research background and Lean experience first. Recommend three suitable tasks, explain evidence and gaps, and wait for my choice.',
      ),
    ];
    let scope = '';
    if (restrict && filtered.length) {
      const f = filtered.filter((t) => guideMode !== 1 || t.type === 'proof').slice(0, 8);
      if (f.length)
        scope =
          '\n\n' +
          tr(
            '优先从以下候选中选择，先核对它们是否仍待完成。',
            'Prioritize these candidates after confirming they are still open.',
          ) +
          '\n' +
          f.map((t) => '- ' + t.id).join('\n');
    }
    const hint =
      guideMode < 2 && (!restrict || filtered.some((t) => t.ev === 'literature_to_adapt'))
        ? '\n' +
          tr(
            '若选中“文献结果待适配”的命题，',
            'If the chosen target needs literature adaptation, follow this step. ',
          ) +
          adaptationStep()
        : '';
    const ranking = tr(
      '每条待证命题都可独立认领。推荐证明任务时，按单独完成一项后预计新增的推论数降序排列，排除目标本身并去重。另行说明证明难度与可行性。',
      'Every pending proposition can be claimed independently. Rank proof suggestions by the number of distinct additional conclusions unlocked by that one proof, excluding the target itself. Assess difficulty and feasibility separately.',
    );
    const checks =
      guideMode === 1 || (guideMode === 0 && (!restrict || filtered.some((t) => t.type === 'proof')))
        ? '\n' + tr('如涉及证明，', 'For proof work, follow this procedure. ') + verification()
        : '';
    return (
      intro +
      '\n' +
      ranking +
      '\n\n' +
      jobs[guideMode] +
      hint +
      checks +
      scope +
      '\n\n' +
      tr(
        '请标明未核实的事项，未经我确认不要对外发布。',
        'Flag anything unverified and ask before publishing.',
      )
    );
  }
  function modal(title, html, big = false) {
    const dialog = $('dialog');
    if (!dialog.open) returnFocus = document.activeElement;
    dialog.classList.toggle('large', big);
    dialog.setAttribute('aria-labelledby', 'dtitle');
    $('content').innerHTML =
      `<div class="dhead"><h2 id="dtitle">${esc(title)}</h2><button class="close" data-act="close" aria-label="${tr('关闭', 'Close')}">${I('close')}</button></div><div class="dbody">${html}</div>`;
    if (!dialog.open) dialog.showModal();
    dialog.scrollTop = 0;
  }
  function editor(text, btn = '', area = 'text') {
    return `<textarea id="${area}" aria-label="${tr('可编辑文本', 'Editable text')}" spellcheck="false">${esc(text)}</textarea><button data-act="copytext" data-area="${area}" class="action">${I('copy')}${btn || tr('复制 Agent 指令', 'Copy agent prompt')}</button>`;
  }
  function agent() {
    const scoped =
      !!(S.ev || S.q || S.criterion || S.boundary || S.model || S.cat !== 'all') && filtered.length > 0;
    const jobs = [
      [tr('自动完成一项贡献', 'Complete one task'), 'spark'],
      [tr('挑战 Lean 证明', 'Try a Lean proof'), 'formula'],
      [tr('按研究价值推荐', 'Rank research value'), 'fork'],
      [tr('根据我的背景推荐', 'Match my background'), 'user'],
    ];
    modal(
      tr('让 AI 帮我选任务', 'Let AI pick a task'),
      `<p class="hint">${tr('选一种方式，把下方指令发给能够读取仓库的 Agent。', 'Pick a goal, then send the prompt to an agent with repository access.')}</p><div class="choice">${jobs.map(([t, k], i) => `<button class="outline ${guideMode === i ? 'on' : ''}" data-act="choose" data-value="${i}">${I(k)}${t}</button>`).join('')}</div>${filtered.length ? `<label class="check"><input type="checkbox" id="restrict" ${scoped ? 'checked' : ''}>${tr('优先考虑当前列表的前 ' + Math.min(8, filtered.length) + ' 项任务', 'Prioritize the first ' + Math.min(8, filtered.length) + ' listed tasks')}</label>` : ''}${editor(autoPrompt(scoped))}`,
    );
  }
  function claim(t) {
    const kind = t.type === 'verification' ? stageWord(t.stage) : laneTitle(t.category);
    const query = encodeURIComponent('is:open "' + t.id + '"'),
      url = G + '/issues?q=is%3Aissue%20' + query;
    const text = [
      kind + ' · ' + goal(t),
      t.id,
      src + (t.lean?.[0] || t.document || catalog[subject(t)]?.spec || D.status),
      tr('认领范围', 'Scope') + ' · ' + kind + ' · ' + boundary(t),
    ].join('\n');
    modal(
      tr('在 GitHub 认领任务', 'Claim on GitHub'),
      `<p class="hint">${tr('此页不显示实时认领状态。先搜索开放的 Issue 和 PR，已有讨论时请在原帖说明认领范围。', 'This snapshot has no live claim data. Check open issues and PRs first. If there is a discussion, describe your scope there.')}</p><div class="links">${link(url, tr('查找开放的 Issue', 'Search open issues'))}${link(G + '/pulls?q=is%3Apr%20' + query, tr('查看开放的 PR', 'Search open PRs'))}</div>${editor(text, tr('复制认领信息', 'Copy claim details'))}<div class="links">${link(G + '/issues/new?template=task.yml&title=' + encodeURIComponent('[认领] ' + t.id) + '&target=' + encodeURIComponent(t.id + ' ' + versionLabel) + '&scope=' + encodeURIComponent(kind + ' · ' + goal(t)), tr('打开 GitHub 认领表单', 'Open the claim form'))}</div><p class="hint">${tr('只有你在 GitHub 确认提交后，认领才会公开。', 'Only submitting on GitHub makes your claim public.')}</p>`,
    );
  }
  function toast(msg) {
    clearTimeout(toastTimer);
    $('toast').textContent = msg;
    $('toast').classList.add('on');
    toastTimer = setTimeout(() => $('toast').classList.remove('on'), 2500);
  }
  async function copy(
    txt,
    message = tr('已复制指令，粘贴给你的 Agent 即可', 'Prompt copied. Paste it into your agent.'),
  ) {
    let ok = false;
    try {
      await navigator.clipboard.writeText(txt);
      ok = true;
    } catch {
      try {
        const e = document.createElement('textarea');
        e.value = txt;
        e.style = 'position:fixed;left:-9000px;top:0;opacity:0';
        ($('dialog').open ? $('dialog') : document.body).append(e);
        e.select();
        ok = document.execCommand('copy');
        e.remove();
      } catch {}
    }
    if (ok) {
      if ($('dialog').open) $('dialog').close();
      toast(message);
    } else {
      modal(
        tr('请手动复制', 'Copy manually'),
        `<p class="hint">${tr('浏览器未允许写入剪贴板。已选中文本，按 ⌘C 或 Ctrl+C 复制。', 'The clipboard is unavailable. Press ⌘C or Ctrl+C to copy the selected text.')}</p>${editor(txt)}`,
      );
      $('text').focus();
      $('text').select();
    }
  }
  document.addEventListener('click', (e) => {
    if (!isParticipation()) return;
    const b = e.target.closest('[data-act]');
    if (!b) {
      if (
        e.target === $('dialog') &&
        (e.clientX < $('dialog').getBoundingClientRect().left || !e.target.closest('#content'))
      )
        $('dialog').close();
      return;
    }
    e.preventDefault();
    const { act, value, id } = b.dataset,
      t = (id && M[id]) || selected;
    switch (act) {
      case 'category': {
        const blank = (key) => key !== 'all' && !laneCount(key);
        if (blank(value) || blank(S.cat)) {
          Object.assign(S, defaults);
          $('task-query').value = '';
        }
        if (value !== 'all' && value !== 'proof') S.ev = '';
        S.cat = value;
        S.page = 0;
        sync();
        break;
      }
      case 'new':
        lanePrompt(value);
        break;
      case 'lookup':
        lookup();
        break;
      case 'lookup-back':
        lookup(lookupTerm);
        break;
      case 'result':
        resultInfo(t);
        break;
      case 'page':
        S.page = +value;
        sync(true);
        break;
      case 'reset':
        Object.assign(S, defaults);
        $('task-query').value = '';
        sync();
        break;
      case 'select':
      case 'visit':
      case 'impact':
        if ($('dialog').open) $('dialog').close();
        setTask(id, act === 'impact' ? 'impact' : 'detail');
        break;
      case 'panel':
        if ($('dialog').open) $('dialog').close();
        tab = value;
        panel();
        save();
        break;
      case 'expand':
        modal(
          tr('任务全览', 'Task overview'),
          '<div class="bigdetail">' +
            detail(t) +
            '</div>' +
            label(tr('路径与前提', 'Paths and prerequisites')) +
            paths(t) +
            label(tr('下游影响', 'Downstream impact')) +
            impact(t),
          true,
        );
        break;
      case 'back':
        closePanel();
        break;
      case 'claim':
        claim(t);
        break;
      case 'agent':
        if (S.cat !== 'all' && !laneCount(S.cat)) lanePrompt(S.cat);
        else {
          guideMode = 0;
          agent();
        }
        break;
      case 'choose':
        guideMode = +value;
        if (guideMode === 1 && $('restrict') && !filtered.some((t) => t.type === 'proof'))
          $('restrict').checked = false;
        for (const c of document.querySelectorAll('.choice button')) c.classList.toggle('on', c === b);
        $('text').value = autoPrompt();
        break;
      case 'preview':
        modal(tr('预览与编辑 Agent 指令', 'Preview and edit agent prompt'), editor(promptFor(t)));
        break;
      case 'copy':
        copy(promptFor(t));
        break;
      case 'copytext':
        copy($(b.dataset.area).value, tr('已复制到剪贴板', 'Copied to clipboard'));
        break;
      case 'id':
        copy(t.id, tr('任务 ID 已复制', 'Task ID copied'));
        break;
      case 'trace':
        trace(id, M[b.dataset.origin] || selected);
        break;
      case 'close':
        $('dialog').close();
        break;
      case 'explain':
        modal(
          tr('任务来源与推荐规则', 'Where the data comes from'),
          `<p>${rules()}</p><p class="notice">${tr('任务由仓库登记和证明状态生成，未连接实时认领信息。请在开始前核对最新进度。', 'Tasks are generated from the registry and proof status. Check current progress and open claims before starting.')}</p><div class="links">${link(src + md('STATUS'), versionLabel)}${['status', 'explain', 'proof_graph'].map((k) => link(src + 'tasks/' + k + '.py', k + '.py')).join('')}</div>`,
        );
        break;
    }
  });
  $('dialog').addEventListener('close', () => {
    if (returnFocus?.isConnected) returnFocus.focus({ preventScroll: true });
  });
  document.addEventListener('change', (e) => {
    if (!isParticipation()) return;
    if (e.target.dataset.taskFilter) {
      const key = e.target.dataset.taskFilter;
      S[key] = e.target.value;
      if (key === 'ev' && S.ev && S.cat !== 'all') S.cat = 'proof';
      S.page = 0;
      sync();
    }
    if (e.target.id === 'restrict') {
      if (guideMode === 1 && !filtered.some((t) => t.type === 'proof')) e.target.checked = false;
      $('text').value = autoPrompt();
    }
  });
  $('task-query').addEventListener('input', () => {
    S.q = $('task-query').value;
    if (S.q && S.cat !== 'all' && !laneCount(S.cat)) S.cat = 'all';
    S.page = 0;
    sync();
  });

  document.addEventListener('keydown', (e) => {
    if (!isParticipation()) return;
    if ($('dialog').open) return;
    if (mobile() && $('inspector').classList.contains('open')) {
      if (e.key === 'Escape') closePanel();
      if (e.key === 'Tab') {
        const els = [...$('inspector').querySelectorAll('button,a,summary,[tabindex="0"]')].filter(
          (el) => el.getClientRects().length,
        );
        if (e.shiftKey && document.activeElement === els[0]) {
          e.preventDefault();
          els.at(-1).focus();
        } else if (!e.shiftKey && document.activeElement === els.at(-1)) {
          e.preventDefault();
          els[0].focus();
        }
      }
      return;
    }
    if (e.key === '/' && !/INPUT|SELECT|TEXTAREA/.test(e.target.tagName)) {
      e.preventDefault();
      $('task-query').focus();
    }
  });
  matchMedia('(max-width:920px)').addEventListener('change', () => {
    if (isParticipation()) {
      closePanel();
      panel();
    }
  });

  // The six submission types are independent of the number of available items.
  const lanes = {
    proof: {
      name: ['命题证明', 'Proofs'],
      icon: 'formula',
      guide: 'Lean4QIntegrability/Results/README',
      issue: 'task',
      note: [
        '每条命题都可独立认领。推荐时优先展示可推导更多结论的命题。',
        'Choose any proposition. Recommendations prioritize proofs that could yield more conclusions.',
      ],
      action: ['查找证明机会', 'Find a proof task'],
      request: [
        '请检查最新进展。若尚无待证命题，帮我查找可补充的新结果。',
        'Check the latest progress. If no proofs are pending, help me identify a new result to register.',
      ],
    },
    model: {
      name: ['模型形式化', 'Formalize models'],
      icon: 'box',
      guide: 'Lean4QIntegrability/Models/README',
      issue: 'task',
      note: [
        '将已定稿的物理模型写成 Lean 定义并补齐映射。',
        'Translate a finalized model into Lean and supply its mapping.',
      ],
      action: ['形式化模型', 'Formalize a model'],
      request: [
        '请查看模型目录和当前进展，确认我指定的模型、边界和子域是否已有 Lean 定义。如有缺失，按指南准备定义、映射、测试和复核材料。',
        'Check the model catalog and current progress for the model, boundary and subdomain I specify. Prepare missing Lean definitions, mappings, tests and review material.',
      ],
    },
    criterion: {
      name: ['判据形式化', 'Formalize criteria'],
      icon: 'lab',
      guide: 'Lean4QIntegrability/Criteria/README',
      issue: 'task',
      note: [
        '将判据的适用范围和判别条件分别写成 Lean 谓词，补齐映射并核对测试用例。',
        'Formalize applicability and the criterion condition as separate Lean predicates. Add the mapping and check the test cases.',
      ],
      action: ['核对判据形式化进度', 'Check criterion coverage'],
      request: [
        '请先询问我关心的判据，查阅判据目录和最新进展，逐一核对所支持的边界、适用范围、判别条件与 Lean 映射。若有已定稿且待形式化的部分，按指南准备 Lean 定义、测试与复核材料。已完整覆盖时请说明已有实现，无需重复投稿。',
        'Ask which criterion I am interested in. Check its supported boundaries, applicability, condition and Lean mapping against the latest catalog. Formalize any missing finalized part and prepare tests and review material. If complete, point me to the existing implementation.',
      ],
    },
    expectation: {
      name: ['预期结果', 'Expected results'],
      icon: 'book',
      guide: 'tasks/registry/README',
      issue: 'expectation',
      note: [
        '从一篇论文或一个猜想开始，说明在什么边界和参数域下，模型对某条判据的预期结论及依据。',
        'Start with a paper or conjecture and identify the model, criterion, boundary, parameter domain and evidence.',
      ],
      action: ['登记文献结论或猜想', 'Register a result or conjecture'],
      request: [
        '请向我索取论文或猜想，确定模型、边界、非空参数子域和判据。查重时也检查由关系推出的结论。若尚未收录，区分文献已有证明、需要适配的结果、显式见证和猜想，核对依据与原文位置，按指南准备双语 [[task]] 登记。信息不足时标明缺项，先准备草稿。',
        'Ask for the paper or conjecture. Identify the model, boundary, nonempty parameter domain and criterion. Check registrations and corollaries for overlap. For a new result, classify the evidence, check source locations and prepare a bilingual [[task]] entry. If information is missing, flag it and prepare a draft.',
      ],
    },
    specialization: {
      name: ['模型特化', 'Specializations'],
      icon: 'atom',
      guide: 'tasks/registry/specializations',
      issue: 'specialization',
      note: [
        '在同一边界下，给出从特例到一般模型的参数映射。模型内部的子域包含也可以登记。',
        'Give a parameter map from a special case to a general model with the same boundary. Subdomain inclusions also qualify.',
      ],
      action: ['登记新的模型特化', 'Register a specialization'],
      request: [
        '请先询问我想比较的两个模型或子域，核对已有的特化关系。若尚未登记，请按指南检查同一边界下的参数映射、允许的系统尺寸以及每个允许尺寸上的哈密顿量是否完全相等。符合条件时准备 [[specialization]] 登记并运行检查。若只相差常数、整体因子或基变换，说明差异，保留为待讨论问题。',
        'Ask which models or subdomains I want to compare and check existing specializations. Verify the parameter map, allowed sizes and exact Hamiltonian equality at every allowed size for the same boundary. If appropriate, prepare a [[specialization]] registration and run checks. Flag any shift, scaling or change of basis for discussion.',
      ],
    },
    relation: {
      name: ['判据关系', 'Criterion relations'],
      icon: 'fork',
      guide: 'tasks/registry/relations/README',
      anchor: ['判据之间的关系', 'relations-between-criteria'],
      issue: 'criterion_relation',
      note: [
        '已登记的关系还需补齐前提谓词与映射。也可以提出新的判据关系。',
        'Complete missing hypothesis predicates and mappings for registered relations, or propose a new relation.',
      ],
      action: ['提出新的判据关系', 'Propose a relation'],
      request: [
        '请询问我想比较的判据和可能的关系。检查已有登记，区分成立条件、互斥、覆盖和适用范围之间的关系。明确方向、边界、作用域与额外前提，区分已证结论和猜想。若尚未登记，在 tasks/registry/relations/ 准备双语任务说明和 [relation] 登记，核对前提谓词并说明尚缺的形式化工作。',
        'Ask which criteria and relation I want to investigate. Check existing relations, distinguishing implication, exclusion, coverage and scope. Specify direction, boundaries, domain, extra hypotheses and evidence. For a new relation prepare a bilingual task page and [relation] entry in tasks/registry/relations/. Flag missing hypothesis predicates and distinguish conjectures from established results.',
      ],
    },
  };
  const laneTitle = (k) => l(lanes[k]?.name),
    laneCount = (k) => T.filter((t) => t.category === k).length;
  const guideURL = (k) => live + md(lanes[k].guide) + (lanes[k].anchor ? '#' + l(lanes[k].anchor) : '');
  function laneLinks(k) {
    const entry = lanes[k];
    const form = G + '/issues/new?template=' + entry.issue + '.yml';
    return (
      link(guideURL(k), tr('投稿指南', 'Submission guide')) +
      link(
        form,
        entry.issue === 'task'
          ? tr('GitHub 认领表单', 'GitHub claim form')
          : tr('GitHub 投稿表单', 'GitHub submission form'),
      )
    );
  }
  function laneInstruction(k) {
    return [
      tr(
        '请阅读 ' + G + ' 根目录的 AGENTS.md 和相应投稿指南。',
        'Read AGENTS.md at the root of ' + G + ' and the submission guide.',
      ),
      guideURL(k).slice(live.length),
      l(lanes[k].request),
      tr(
        '先核对最新进度以及开放的 Issue 和 PR。按项目要求分开准备不同审核通道的改动，报告完成的检查和遗留问题。未经我确认，请勿发布。',
        'Check current progress and open issues and PRs. Separate changes by review lane. Report checks and unresolved questions. Ask me before publishing.',
      ),
    ].join('\n\n');
  }
  function lanePrompt(k) {
    const data = lanes[k];
    modal(
      l(data.action),
      `<p class="hint">${l(data.note)}</p><div class="links">${laneLinks(k)}</div>${editor(laneInstruction(k))}`,
    );
  }
  function example(k) {
    const xx = D.results.find((r) => !r.derived && r.stage === 'verified' && r.receipt && r.statement_file);
    const special = D.specializations.find((r) => r.stage === 'verified' && r.receipt && r.statement_file);
    const criterion = D.criteria.find((c) => c.spec && c.lean && c.stage === 'formalized');
    const items = {
      criterion: criterion && [
        criterion.title,
        spec(criterion.id),
        src + criterion.lean,
        tr('Lean 定义', 'Lean definition'),
      ],
      expectation: xx && [
        model(xx) + ' · ' + title(xx.criterion),
        src + xx.statement_file,
        src + xx.receipt,
        tr('验收记录', 'Receipt'),
      ],
      specialization: special && [
        auxiliaryName({ ...special, kind: 'specialization' }),
        src + special.statement_file,
        src + special.receipt,
        tr('验收记录', 'Receipt'),
      ],
    };
    const item = items[k];
    if (!item || !item[0]) return '';
    return `<div class="example">${label(tr('仓库中的已有示例', 'Existing example'), 'book')}<h3>${esc(item[0])}</h3><div class="links">${link(item[1], k === 'criterion' ? tr('判据原文', 'Specification') : tr('Lean 命题', 'Lean proposition'))}${link(item[2], item[3])}</div></div>`;
  }
  function renderLane() {
    const k = S.cat,
      data = lanes[k],
      empty = data && laneCount(k) === 0;
    const agent = $('intro').querySelector('button[data-act="agent"]');
    agent.innerHTML =
      I('spark') +
      (empty ? tr('让 AI 帮我准备投稿', 'Prepare with AI') : tr('让 AI 帮我选任务', 'Let AI pick a task'));
    $('workspace').hidden = !!empty;
    $('newwork').hidden = !empty;
    $('newwork').innerHTML = '';
    if (empty) {
      const count = Object.values(N).filter(
        (n) => n.kind === 'specialization' && n.stage === 'verified',
      ).length;
      const source =
        {
          criterion: tr(
            '已有 ' + D.criteria.filter((c) => c.stage === 'formalized').length + ' 条判据形式化。',
            '' +
              D.criteria.filter((c) => c.stage === 'formalized').length +
              ' criteria have Lean definitions.',
          ),
          specialization: tr(
            '已有 ' + count + ' 项模型特化通过验收。',
            '' + count + ' specializations have been verified.',
          ),
          expectation: tr(
            '可登记尚未收录的研究结论或猜想。',
            'You can contribute a new finding or conjecture.',
          ),
        }[k] || '';
      $('newwork').innerHTML =
        `<section class="newintro"><div class="laneicon">${I(data.icon)}</div><h2>${l(data.action)}</h2><p class="subtle">${tr('当前没有待认领任务。', 'No open tasks in this category. ')}${source}</p><p>${l(data.note)}</p><div class="links">${laneLinks(k)}</div>${example(k)}</section>
  <section class="promptcard">${label(tr('借助 Agent 开始', 'Start with an agent'), 'spark')}<p class="hint">${tr('可以在下方补充你的材料，再将指令交给 Agent。', 'Add your material below and send the prompt to your agent.')}</p>${editor(laneInstruction(k), '', 'laneText')}</section>`;
    }
    $('lane').innerHTML =
      !empty && data
        ? `<div><span>${l(data.note)}</span><div class="links">${link(guideURL(k), tr('投稿指南', 'Guide'))}${k === 'proof' ? '' : `<button class="textlink" data-act="new" data-value="${k}">${I(data.icon)}${l(data.action)}</button>`}</div></div>`
        : '';
  }

  // Every proposition is a selectable task. Relationships only describe proof paths.
  let lookupTerm = '';
  function routeChoices(t) {
    return t.upstream
      .map((id) => {
        const origin = M[id],
          edge = origin.effects.find((e) => e.id === t.id);
        const caption = tr(
          '上游命题 · ' + (edge.level === 1 ? '直接推导' : '第 ' + edge.level + ' 层'),
          'Upstream · Level ' + edge.level,
        );
        return `<div class="choiceRoute">${taskRow(id, caption)}<button class="textlink showroute" data-act="trace" data-id="${t.id}" data-origin="${id}">${I('fork')}${tr('查看推演路径', 'Trace this path')}</button></div>`;
      })
      .join('');
  }
  function lookup(query = '') {
    lookupTerm = query;
    const hint = tr(
      '搜索感兴趣的命题，查看有哪些证明路径。所有命题都可以直接认领。',
      'Find a proposition and explore its proof paths. You can claim any proposition directly.',
    );
    modal(
      tr('查找证明路径', 'Explore proof paths'),
      `<p class="hint">${hint}</p><label class="lookup-input">${I('search')}<input type="search" aria-label="${tr('查找命题', 'Search propositions')}" id="lookupQ" placeholder="${tr('例如 ULS、守恒量或完整 ID', 'Try ULS, a criterion or a full ID')}" value="${esc(query)}" autocomplete="off"></label><div id="lookupStats"></div><div id="lookupRows"></div>`,
      true,
    );
    renderLookup();
    $('lookupQ').addEventListener('input', (e) => {
      lookupTerm = e.target.value;
      renderLookup();
    });
    if (!mobile()) $('lookupQ').focus({ preventScroll: true });
  }
  function renderLookup() {
    const matches = T.filter((t) => t.type === 'proof' && matchesWords(t, lookupTerm)).sort(byImpact);
    $('lookupStats').textContent = tr(
      '找到 ' + matches.length + ' 个待证命题',
      matches.length + ' matching ' + noun(matches.length, 'proposition'),
    );
    $('lookupRows').innerHTML =
      matches
        .map(
          (t) =>
            `<div class="found"><button class="resultname" data-act="result" data-id="${t.id}"><span>${esc(goal(t))}<small>${hypothetical(t.effects.length)} · ${t.upstream.length} ${tr('个可选上游命题', 'upstream ' + noun(t.upstream.length, 'option'))}</small></span>${I('chevron')}</button></div>`,
        )
        .join('') ||
      `<p class="notice">${tr('未找到匹配的命题，请尝试其他模型、判据或 ID。', 'No matching proposition. Try another model, criterion or ID.')}</p>`;
    $('lookupRows').scrollTop = 0;
  }
  function resultInfo(t) {
    const nav = `<button class="textlink result-back" data-act="lookup-back">${I('back')}${tr('返回搜索结果', 'Back to search')}</button>`;
    const action = `<button class="action" data-act="visit" data-id="${t.id}">${tr('打开此命题', 'Open this proposition')}${I('chevron')}</button>`;
    const optional = t.upstream.length
      ? label(tr('也可通过以下任一命题推导', 'Other ways to derive this proposition'), 'fork') +
        routeChoices(t)
      : '';
    modal(
      tr('证明路径', 'Proof paths'),
      nav +
        `<div class="bigdetail">${heading(t)}${mathbox(t)}</div>${action}${optional}<div class="links">${proofLinks(t)}</div>` +
        section(
          tr('命题 ID 与 Lean 声明', 'Target ID and Lean statement'),
          brief(t, t.id + '\n\n' + t.statement + '\n' + t.lean[1]),
        ) +
        section(tr('所有候选路径', 'All candidate paths'), paths(t, false)),
      true,
    );
  }

  function leave() {
    if ($('dialog').open) $('dialog').close();
    $('inspector').classList.remove('open');
    $('toast').classList.remove('on');
  }
  return { restore, leave };
}
