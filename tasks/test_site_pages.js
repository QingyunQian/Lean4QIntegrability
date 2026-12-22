// Open every view of the built page in both languages, then again with many invented criteria.
// The page is generated from the registry, so this is what tells a contributor that a new model,
// criterion, result or relation still has a place on it. It also holds the page to what it may
// claim: what counts as fully classified, which results can still be registered, and which
// relations it counts as verified.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const html = fs.readFileSync(process.argv[2], 'utf8');
const script = html.split('<script>').at(-1).split('</script>')[0];

const elements = {}, scrolled = [];
const element = id => ({
  innerHTML: '', dataset: {}, style: {setProperty() {}},
  classList: {toggle() {}, add() {}, remove() {}, contains: () => false}, scrollIntoView() { scrolled.push(id); },
});
// The three elements of the empty page, and whatever the view that is open has drawn.
const exists = id => ['top', 'app', 'foot'].includes(id) || (elements.app ? elements.app.innerHTML : '').includes(`id="${id}"`);
const location = {hash: '', search: '?lang=en', pathname: '/'};
const page = vm.createContext({
  URLSearchParams, location, window: {}, navigator: {language: 'en'}, scrollY: 0,
  scrollTo() {}, addEventListener() {},
  history: {replaceState(state, title, address) { location.hash = address; }},
  document: {
    documentElement: {}, addEventListener() {}, querySelectorAll: () => [],
    getElementById: id => exists(id) ? (elements[id] ??= element(id)) : null,
  },
});
const run = text => vm.runInContext(text, page);
run(script);

// What the view at an address shows.
function show(address) {
  location.hash = address;
  run('route()');
  const body = elements.app.innerHTML;
  assert.ok(body, address);
  const broken = body.match(/\bundefined\b|\bNaN\b|\[object /);
  assert.equal(broken, null, `${address}: ${broken && body.slice(Math.max(0, broken.index - 120), broken.index + 40)}`);
  assert.equal(run('MISSING.join()'), '', address);
  assert.ok(!body.includes(' d=""'), `${address}: an arrow has no line`);
  return body;
}
const count = (body, mark) => body.split(mark).length - 1;
// The headings of the groups of relations on a page, by the name of each group.
const headings = body => Object.fromEntries(body.split('<section class="scope').slice(1).map(part =>
  [part.match(/id="scope-([^"]+)"/)[1], part.split('</header>')[0]]));
// The relations among these that no boundary or domain has verified yet.
const unverified = rows => new Set(rows.filter(r => r.stage !== 'verified').map(r => r.relation)).size;
const at = (...parts) => '#/' + parts.map(encodeURIComponent).join('/');
// The boxes of each relation picture: they must stay inside it and apart from each other.
function boxes(body, address) {
  for (const picture of body.split('<div class="g" ').slice(1)) {
    const [, width, height] = picture.match(/^style="width:(\d+)px;height:(\d+)px"/).map(Number);
    const found = [...picture.split('</div></div>')[0].matchAll(/style="left:([\d.]+)px;top:([\d.]+)px;width:([\d.]+)px;height:([\d.]+)px"/g)]
      .map(m => m.slice(1).map(Number));
    assert.ok(found.length > 1, address);
    found.forEach(([x, y, w, h], i) => {
      assert.ok(x >= 0 && y >= 0 && x + w <= width && y + h <= height, `${address}: a box leaves its picture`);
      for (const [x2, y2, w2, h2] of found.slice(i + 1))
        assert.ok(x + w <= x2 || x2 + w2 <= x || y + h <= y2 || y2 + h2 <= y, `${address}: two boxes overlap`);
    });
  }
}

function everyView() {
  const {D} = run('({D})');
  const caveat = n => run('W.counts_unverified').replace('{count}', n);
  const shown = D.models.filter(m => D.results.some(r => r.model === m.id));
  const home = show('#/');
  for (const m of shown) assert.ok(home.includes(at('model', m.id)), m.id);
  // A model is called fully classified on a boundary only by a verified cover of a subdomain that is
  // proved to be the whole model, however many of the listed subdomains another cover holds.
  const classified = shown.flatMap(m => run(`boundariesOf(${JSON.stringify(m.id)})`).filter(b => D.relations.some(r =>
    r.kind === 'covers' && r.stage === 'verified' && r.model === m.id && r.boundary === b && ((m.whole || {})[b] || []).includes(r.condition))));
  assert.equal(count(home, 'class="tag full"'), classified.length);
  // Every result is under its model, boundary and subdomain, by the name of its target.
  for (const m of shown) {
    for (const b of run(`boundariesOf(${JSON.stringify(m.id)})`)) {
      const whole = show(at('model', m.id, b));
      boxes(whole, at('model', m.id, b));
      // The relations of every chain that the pictures of a model take over are not all verified, and
      // the count of them says how many are not.
      const used = new Set(run(`[...usedOn(${JSON.stringify(m.id)}, ${JSON.stringify(b)})]`));
      const general = D.relations.filter(r => ['implies', 'excludes'].includes(r.kind) && r.boundary === b &&
        (!r.domain || r.domain.kind !== 'model') && r.criteria.every(c => used.has(c)));
      if (unverified(general)) assert.ok(Object.values(headings(whole)).some(h => h.includes(caveat(unverified(general)))), at('model', m.id, b));
      // A candidate path of another boundary is not listed here.
      for (const p of D.paths.filter(p => p.model === m.id && p.boundary && p.boundary !== b && !D.results.some(r => r.target === p.target)))
        assert.ok(!whole.includes('<code>' + p.target + '</code>'), `${p.target} under ${b}`);
      const mine = D.results.filter(r => r.model === m.id && r.boundary === b);
      for (const d of new Set(mine.map(r => r.condition))) {
        const body = show(at('model', m.id, b, d));
        for (const r of mine.filter(r => r.condition === d)) assert.ok(body.includes('<code>' + r.target + '</code>'), r.target);
        // Only a criterion that its specification defines on this boundary is offered for registration.
        const open = D.criteria.filter(c => !mine.some(r => r.condition === d && r.criterion === c.id));
        const allowed = open.filter(c => !(c.boundaries || []).length || c.boundaries.includes(b));
        assert.equal(count(body, 'class="cl unreg"'), allowed.length, at('model', m.id, b, d));
        assert.equal(body.includes('class="off"'), allowed.length < open.length, at('model', m.id, b, d));
      }
      // A link to a subdomain of the page that is open shows it, also when the search had hidden it.
      const [first] = mine;
      if (first) {
        show(at('model', m.id, b));
        run(`view.q = 'no subdomain has this name'`);
        scrolled.length = 0;
        const body = show(at('model', m.id, b, first.condition));
        assert.ok(body.includes(`id="row-${first.condition}"`), first.target);
        assert.deepEqual(scrolled, ['row-' + first.condition]);
        assert.equal(run('view.q'), '');
      }
    }
  }
  // Every relation between criteria is on the second view, and every criterion can be singled out.
  const relations = show(at('criteria'));
  boxes(relations, at('criteria'));
  for (const r of D.relations) assert.ok(relations.includes(`data-relation="${r.relation || r.target}"`), r.target);
  // A group of relations stated for every chain says how many of them are not verified, and says
  // nothing of the kind when all of them are.
  run('scopes()').forEach((s, i) => {
    if (s.kind !== 'universal') return;
    const open = unverified(s.rels.filter(r => ['implies', 'excludes', 'covers'].includes(r.kind)));
    const heading = headings(relations)['c' + i];
    assert.equal(heading.includes(caveat(open)), open > 0, s.key);
    assert.equal(heading.includes(run('W.counts_unverified').split('{count}')[1]), open > 0, s.key);
  });
  const overlay = on => run(`for (const s of scopes()) (OPT[s.key] ??= {ctx: true, der: false}).ctx = ${on}`);
  for (const c of [null, ...D.criteria]) {
    const address = c ? at('criteria', c.id) : at('criteria');
    const body = show(address);
    boxes(body, address);
    for (const r of D.relations.filter(r => !c || r.criteria.includes(c.id)))
      assert.ok(body.includes(`data-relation="${r.relation || r.target}"`), r.target);
    // The switch that hides the relations of every chain stays when it leaves a group empty.
    overlay(false);
    assert.equal(count(show(address), 'data-opt="ctx"'), count(body, 'data-opt="ctx"'), address);
    overlay(true);
  }
  // The address of a result on the earlier page still leads to it.
  if (D.results.length) assert.ok(show('#' + D.results[0].target).includes('<code>' + D.results[0].target + '</code>'));
}

// Invented criteria and relations, several times what the registry holds, to see that the layout keeps up.
function grow() {
  const {D} = run('({D})');
  let seed = 11;
  const rnd = () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
  const pick = list => list[Math.floor(rnd() * list.length)];
  const boundary = Object.keys(D.boundaries)[0] || (D.results[0] || {}).boundary || 'periodic';
  let n = 0;
  const make = (kind, boundaries = []) => {
    const id = 'Invented' + (++n);
    D.criteria.push({id, kind, label: kind, title: `Invented ${kind} criterion ${n}` + (rnd() < 0.3 ? ' with a rather long name to wrap' : ''),
      summary: '', condition: '', spec: '', boundaries});
    return id;
  };
  const rel = (kind, a, b, extra = {}) => {
    const name = kind + D.relations.length;
    D.relations.push({kind, relation: name, target: name, criteria: [a, b], from: a, to: b, boundary, extra_hypotheses: false,
      domain: null, stage: rnd() < 0.18 ? 'waiting' : 'verified', ...extra});
  };
  const layers = (kind, sizes) => sizes.map(k => Array.from({length: k}, () => make(kind)));
  const LI = layers('integrable', [4, 5, 4, 3]), LN = layers('nonintegrable', [3, 3, 2]);
  for (const Ls of [LI, LN]) Ls.forEach((layer, k) => {
    if (k + 1 === Ls.length) return;
    for (const a of layer) {
      const first = pick(Ls[k + 1]);
      rel('implies', a, first);
      if (rnd() < 0.35) { const b = pick(Ls[k + 1]); if (b !== first) rel('implies', a, b); }
      if (k + 2 < Ls.length && rnd() < 0.2) rel('implies', a, pick(Ls[k + 2]));
    }
  });
  const pairs = new Set();
  while (pairs.size < 8) {
    const a = pick([...LI[3], ...LI[2]]), b = pick([...LN[2], ...LN[1]]);
    if (!pairs.has(a + b)) { pairs.add(a + b); rel('excludes', a, b); }
  }
  rel('implies', LI[3][0], LN[2][0]);
  const invented = D.criteria.filter(c => c.id.startsWith('Invented')).length;
  assert.equal(invented, 24);
  // Criteria that imply each other, and a longer cycle: every arrow is still drawn.
  const [p, q, r] = [make('integrable'), make('integrable'), make('integrable')];
  for (const [a, b] of [[p, q], [q, p], [q, r], [r, p]]) rel('implies', a, b, {stage: 'verified'});
  // A criterion that no boundary of the page admits is offered for registration nowhere.
  make('nonintegrable', ['a boundary of its own']);
  const withResults = D.models.filter(m => D.results.some(r => r.model === m.id));
  const m = withResults.find(m => !Object.keys(m.whole || {}).length) || withResults[0];
  if (m) {
    const one = D.results.find(r => r.model === m.id && r.boundary === boundary) || D.results.find(r => r.model === m.id);
    const condition = one.condition;
    const cover = (subdomain, stage) => {
      const name = 'covers' + D.relations.length;
      D.relations.push({kind: 'covers', relation: name, target: name, criteria: [LI[3][1], LI[3][2], LN[2][1]], boundary: one.boundary,
        model: m.id, condition: subdomain, extra_hypotheses: false, domain: null, stage});
    };
    // A verified cover of a subdomain that is known to hold every other listed one. The list need
    // not exhaust the parameters, so this alone must not make the model fully classified.
    cover(condition, 'verified');
    rel('implies', LI[2][0], LI[3][1], {domain: {kind: 'model', model: m.id, condition}, boundary: one.boundary});
    // A cover may be registered before any single result on its subdomain.
    m.domains.push({id: 'inventedEmpty', condition: '$x=0$', family: '', name: '', form: '', values: ''});
    cover('inventedEmpty', 'waiting');
    (m.contains[one.boundary] ??= {})[condition] = m.domains.map(d => d.id).filter(id => id !== condition);
    // A draft may name a boundary before the specification of its model lists it.
    D.results.push({...one, target: 'Invented_result_on_a_boundary_not_listed_yet', boundary: 'inventedBoundary'});
  }
  run('index()');
  // With the derived arrows drawn as well, which is the busiest a picture gets.
  run('for (const s of scopes()) OPT[s.key] = {ctx: true, der: true}');
}

for (const language of ['en', 'zh']) {
  run(`setLanguage(${JSON.stringify(language)})`);
  everyView();
}
for (const language of ['en', 'zh']) {
  run(`setLanguage(${JSON.stringify(language)})`);
  grow();
  everyView();
}
