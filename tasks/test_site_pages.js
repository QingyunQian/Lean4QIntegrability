// Open every view of the built page in both languages, then again with many invented criteria.
// The page is generated from the registry, so this is what tells a contributor that a new model,
// criterion, result or relation still has a place on it. It also holds the page to what it may
// claim: what counts as fully classified, which results can still be registered, and which
// relations it counts as verified.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const html = fs.readFileSync(process.argv[2], 'utf8');
const script = html.split('<script>').at(-1).split('</script>')[0];

const elements = {}, scrolled = [], changes = [];
const element = id => ({
  addEventListener() {}, setAttribute() {}, focus() {}, querySelector: () => element(), after() {},
  innerHTML: '', dataset: {}, style: {setProperty() {}},
  classList: {toggle() {}, add() {}, remove() {}, contains: () => false}, scrollIntoView() { scrolled.push(id); },
});
// The fixed elements of the page, and whatever the view that is open has drawn.
const frame = html.split('<script')[0];
const exists = id => frame.includes(`id="${id}"`) || (elements.app ? elements.app.innerHTML : '').includes(`id="${id}"`);
const location = {hash: '', search: '?lang=en', pathname: '/'};
const page = vm.createContext({
  URLSearchParams, location, window: {}, navigator: {language: 'en'}, scrollY: 0,
  scrollTo() {}, addEventListener() {}, matchMedia: () => ({matches: false, addEventListener() {}}),
  history: {replaceState(state, title, address) { location.hash = address; }},
  document: {
    documentElement: {}, addEventListener(type, callback) {
      if (type === 'change') changes.push(callback);
    }, querySelectorAll: () => [],
    getElementById: id => exists(id) ? (elements[id] ??= element(id)) : null,
  },
});
const run = text => vm.runInContext(text, page);
run(script);

assert.deepEqual(
  fs.readFileSync(path.join(path.dirname(process.argv[2]), 'LICENSE.txt')),
  fs.readFileSync(path.join(__dirname, '..', 'LICENSE')),
);

// What the view at an address shows.
function show(address) {
  location.hash = address;
  run('route()');
  const body = elements.app.innerHTML;
  assert.ok(body, address);
  assert.match(elements.foot.innerHTML, /href="LICENSE\.txt"/, address);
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
// The whole of each group of relations on a page, by the name of the group.
const headings2 = body => Object.fromEntries(body.split('<section class="scope').slice(1).map(part => [part.match(/id="scope-([^"]+)"/)[1], part]));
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
  // A conclusion is a verified theorem. A result that is registered and not verified is counted apart.
  const kindOf = id => (D.criteria.find(c => c.id === id) || {}).kind;
  const theorem = (m, b, d, kind) => D.results.some(r => r.model === m && r.boundary === b && r.condition === d &&
    r.expectation === 'holds' && r.stage === 'verified' && kindOf(r.criterion) === kind);
  const awaited = (m, b, d, kind) => !theorem(m, b, d, kind) && D.results.some(r => r.model === m && r.boundary === b && r.condition === d &&
    r.expectation === 'holds' && r.stage !== 'verified' && kindOf(r.criterion) === kind);
  const holdsOn = (m, b, d, c) => D.results.some(r => r.model === m && r.boundary === b && r.condition === d && r.criterion === c &&
    r.expectation === 'holds' && r.stage === 'verified');
  let due = 0;
  for (const m of shown) for (const b of run(`boundariesOf(${JSON.stringify(m.id)})`)) {
    const where = `${JSON.stringify(m.id)}, ${JSON.stringify(b)}`, ids = run(`leaves(${where}).map(x => x.d.id)`), s = run(`stats(${where})`);
    const is = kind => ids.filter(d => theorem(m.id, b, d, kind));
    assert.equal(s.int + s.both, is('integrable').length, where);
    assert.equal(s.non + s.both, is('nonintegrable').length, where);
    assert.equal(s.none, ids.filter(d => !theorem(m.id, b, d, 'integrable') && !theorem(m.id, b, d, 'nonintegrable')).length, where);
    assert.equal(s.due, ids.filter(d => awaited(m.id, b, d, 'integrable') || awaited(m.id, b, d, 'nonintegrable')).length, where);
    due += s.due;
  }
  assert.equal(home.includes(run('W.card_due').split('{count}')[1]), due > 0);
  const classified = shown.flatMap(m => run(`boundariesOf(${JSON.stringify(m.id)})`).filter(b => D.relations.some(r =>
    r.kind === 'covers' && r.stage === 'verified' && r.model === m.id && r.boundary === b && ((m.whole || {})[b] || []).includes(r.condition))));
  assert.equal(count(home, 'class="tag full"'), classified.length);
  // A corollary reached through an exclusion says why the criterion applies there: one line for each
  // relation that its routes name for that.
  const applies = run('esc(W.via_scope)').split('{relation}')[0];
  D.results.forEach((r, i) => {
    const named = (r.routes || []).reduce((n, route) => n + (route.scope || []).length, 0);
    if (r.derived) assert.equal(count(run(`why(D.results[${i}])`), applies), named, r.target);
  });
  // Every result is under its model, boundary and subdomain, by the name of its target.
  for (const m of shown) {
    // A boundary that a relation on the model names has a page of its own, and an address with a
    // boundary that the model does not have shows nothing of another boundary.
    const all = run(`boundariesOf(${JSON.stringify(m.id)})`);
    for (const r of D.relations) if (r.model === m.id || (r.domain && r.domain.model === m.id)) assert.ok(all.includes(r.boundary), r.target);
    const nowhere = show(at('model', m.id, 'a boundary that nobody registered', (D.results.find(r => r.model === m.id) || {}).condition || ''));
    for (const r of D.results) assert.ok(!nowhere.includes('<code>' + r.target + '</code>'), r.target);
    // The page of a model on its first boundary is one page with or without the boundary in its
    // address, so what the reader typed into the search is still there after a row opens.
    show(at('model', m.id));
    run('view.q = "kept"');
    show(at('model', m.id, all[0]));
    assert.equal(run('view.q'), 'kept', m.id);
    run('view.q = ""');
    for (const b of all) {
      const whole = show(at('model', m.id, b));
      boxes(whole, at('model', m.id, b));
      const where = `${JSON.stringify(m.id)}, ${JSON.stringify(b)}`;
      // A subdomain that only drafts propose is listed on the boundaries of those drafts, or where a
      // relation names it, and it keeps its mark there.
      for (const d of run(`leaves(${where}).map(x => x.d.id)`)) {
        const on = D.results.filter(r => r.model === m.id && r.condition === d);
        if (!on.length || !on.every(r => r.domain_suggested)) continue;
        assert.ok(on.some(r => r.boundary === b) || D.relations.some(r => r.model === m.id && r.condition === d && r.boundary === b), `${d} under ${b}`);
        assert.ok(show(at('model', m.id, b, d)).includes(run('esc(W.proposed)')), `${d} under ${b}`);
      }
      // A cover says that one of its criteria holds everywhere only once it is verified, and that
      // exactly one does only when the exclusions between them are verified as well.
      D.relations.forEach((r, i) => {
        if (r.kind !== 'covers' || r.model !== m.id || r.boundary !== b) return;
        const done = r.stage === 'verified', apart = run(`exclusive(D.relations[${i}])`);
        for (const said of [run(`coverBanner(${where}, D.relations[${i}])`), run(`coverBlock({}, D.relations[${i}])`)]) {
          assert.equal(said.includes(run('esc(W.cover_exclusive)')), done && apart, r.target);
          assert.equal(said.includes(run('esc(W.cover_at_most)')), !done && apart, r.target);
          assert.equal(said.includes(run('esc(W.cover_sentence_due)').split('{criteria}')[1]), !done, r.target);
          assert.equal(/class="cov(er)? due"/.test(said), !done, r.target);
        }
      });
      // The page of a boundary holds no result of another one, whichever subdomain is open.
      const elsewhere = D.results.filter(r => r.model === m.id && r.boundary !== b);
      for (const d of run(`leaves(${where}).map(x => x.d.id)`)) {
        const body = show(at('model', m.id, b, d));
        for (const r of elsewhere) assert.ok(!body.includes(`<dd><code>${r.target}</code></dd>`), `${r.target} under ${b}`);
      }
      // Each box of a relation picture counts the subdomains on which its criterion is verified to hold.
      const lists = run(`modelScopes(${where}).map(s => (s.condition ? leavesOf(s.model, s.boundary, s.condition) : leaves(s.model, s.boundary)).map(x => x.d.id))`);
      for (const [, id, said] of whole.matchAll(/data-id="([^"]+)"[^>]*><span>[^<]*<\/span><small>([^<]*)<\/small>/g))
        assert.ok(lists.some(ids => said === run(`say(W.node_stat, ${JSON.stringify({count: ids.filter(d => holdsOn(m.id, b, d, id)).length, total: ids.length})})`)),
          `${id} under ${m.id}, ${b}: ${said}`);
      // Under each criterion of a cover stand the subdomains on which it is verified to hold, also
      // when another criterion of the cover holds there too.
      D.relations.forEach((r, i) => {
        if (r.kind !== 'covers' || r.model !== m.id || r.boundary !== b) return;
        const ids = run(`leavesOf(${where}, ${JSON.stringify(r.condition)}).map(x => x.d.id)`);
        const columns = [...run(`coverBlock({}, D.relations[${i}])`).split('<div class="covcols">')[1].matchAll(/data-id="([^"]+)"[\s\S]*?<p class="n">([\s\S]*?)<\/p>/g)];
        assert.deepEqual(columns.map(found => found[1]), [...r.criteria], r.target);
        for (const [, c, said] of columns)
          assert.equal(said, run(`say(W.cover_holds_on, ${JSON.stringify({count: ids.filter(d => holdsOn(m.id, b, d, c)).length})})`), `${r.target}: ${c}`);
      });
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
  // An implication that holds only under extra hypotheses carries a mark on its arrow.
  const drawn = run('Object.values(OPT).some(o => o.der)');
  const derived = on => run(`for (const s of scopes()) (OPT[s.key] ??= {ctx: true, der: false}).der = ${on}`);
  derived(true);
  const sections = headings2(show(at('criteria')));
  run('scopes()').forEach((s, i) => {
    const section = sections['c' + i];
    assert.ok(section, s.key);
    checkRelationCards(s, section);
    if (s.kind !== 'universal') return;
    // What is verified decides: a form that is only registered without the hypotheses does not lift them.
    const bound = kind => {
      const pairs = new Map();
      for (const r of s.rels) if (r.kind === kind) {
        const pair = kind === 'implies' ? r.from + '>' + r.to : [r.from, r.to].sort().join('|');
        pairs.set(pair, [...(pairs.get(pair) || []), r]);
      }
      return [...pairs.values()].filter(rows => rows.some(r => r.stage === 'verified')
        ? !rows.some(r => r.stage === 'verified' && !r.extra_hypotheses) : rows.every(r => r.extra_hypotheses)).length;
    };
    assert.equal(count(section, 'class="plus"'), bound('implies'), s.key);
    const rows = [...section.matchAll(/<button class="thm"[^>]*>([^<]*)<\/button>/g)].map(found => found[1]);
    assert.equal(rows.filter(state => state.includes(run('esc(W.state_extra)'))).length, bound('excludes'), s.key);
  });
  derived(drawn);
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

// Each scope has its own card for a relation. The verification status and the Lean predicate
// for its extra hypotheses can both differ from one boundary to the next.
function checkRelationCards(s, section) {
  for (const [relation, rows] of Map.groupBy(s.rels, r => r.relation || r.target)) {
    const where = `${s.key}:${relation}`;
    const cards = section.split(`data-relation="${relation}"`).slice(1);
    assert.equal(cards.length, 1, where);
    const card = cards[0].split('<div class="meta">')[0];
    assert.equal(card.includes(run('esc(W.rel_due)')), rows.every(r => r.stage !== 'verified'), where);
    for (const r of rows) {
      assert.equal(card.includes('class="hyp"'), !!r.extra_hypotheses, r.target);
      if (!r.extra_hypotheses) continue;
      assert.equal(card.includes(run('esc(W.hypotheses_elsewhere)')), !r.hypotheses, r.target);
      assert.equal(card.includes(run('esc(W.hypotheses_unstated)')), !r.hypothesis, r.target);
      if (r.hypothesis) assert.ok(card.includes(r.hypothesis), r.target);
    }
  }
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
    // The criteria of a cover may hold together: here two that are both verified on one subdomain.
    const pair = D.results.filter(x => x.model === one.model && x.boundary === one.boundary && x.condition === condition &&
      x.expectation === 'holds' && x.stage === 'verified').map(x => x.criterion);
    if (pair.length > 1) {
      const name = 'covers' + D.relations.length;
      D.relations.push({kind: 'covers', relation: name, target: name, criteria: pair.slice(0, 2), boundary: one.boundary,
        model: m.id, condition, extra_hypotheses: false, domain: null, stage: 'verified'});
    }
    // A relation may be registered on a boundary before any result is: the boundary still has its page.
    const far = 'covers' + D.relations.length;
    D.relations.push({kind: 'covers', relation: far, target: far, criteria: [LI[3][1], LN[2][1]], boundary: 'inventedRelationsOnly',
      model: m.id, condition, extra_hypotheses: false, domain: null, stage: 'waiting'});
    // An implication that is verified, and only under extra hypotheses.
    rel('implies', LI[0][0], LI[1][0], {relation: 'inventedConditional', target: 'inventedConditional', stage: 'verified', extra_hypotheses: true});
    // A draft may name a boundary before the specification of its model lists it.
    D.results.push({...one, target: 'Invented_result_on_a_boundary_not_listed_yet', boundary: 'inventedBoundary'});
    // A relation that is verified under extra hypotheses and also registered, not yet proved, without
    // them: the hypotheses stay on what is drawn as verified. Once as an implication, once as an exclusion.
    const [u, v, w] = [make('integrable'), make('integrable'), make('nonintegrable')];
    for (const [kind, a, b] of [['implies', u, v], ['excludes', u, w]]) {
      rel(kind, a, b, {relation: kind + 'UnderHypotheses', target: kind + 'UnderHypotheses', stage: 'verified', extra_hypotheses: true,
        hypotheses: '1. **Invented hypothesis.** The operator satisfies\n\n   $$\n   x=1 .\n   $$', hypothesis: 'Invented.' + kind + 'Hypothesis'});
      rel(kind, a, b, {stage: 'waiting'});
    }
    // A cover that is not verified, of two criteria that are verified to exclude each other.
    const [x, y] = [make('integrable'), make('nonintegrable')];
    rel('excludes', x, y, {stage: 'verified', boundary: one.boundary});
    const due = 'covers' + D.relations.length;
    D.relations.push({kind: 'covers', relation: due, target: due, criteria: [x, y], boundary: one.boundary,
      model: m.id, condition, extra_hypotheses: false, domain: null, stage: 'proved'});
    assert.ok(run(`exclusive(D.relations[${D.relations.length - 1}])`));
    // A draft may also propose a subdomain. It belongs to the boundary of the draft alone.
    D.results.push({...one, target: 'Invented_draft_on_a_proposed_subdomain', condition: 'inventedProposed', domain: '$y=1$',
      domain_suggested: true, stage: 'draft'});
  }
  // One relation has a different Lean predicate on each boundary. Its first card must still
  // say it is unverified even though the second boundary has a proof.
  const relation = 'inventedAcrossBoundaries';
  for (const [b, stage] of [[boundary, 'stated'], ['inventedOtherBoundary', 'verified']]) {
    rel('implies', LI[3][0], LI[3][1], {relation, target: relation + '_' + b, boundary: b, stage,
      extra_hypotheses: true, hypotheses: '1. The operator is self-adjoint.', hypothesis: 'Invented.Hypothesis.' + b});
  }
  // The page gives a result its place once, when it first reads the data: have it read them again.
  D.indexed = false;
  run('index()');
  // With the derived arrows drawn as well, which is the busiest a picture gets.
  run('for (const s of scopes()) OPT[s.key] = {ctx: true, der: true}');
}

// Exercise the same checkbox used for the table, the graph and covers.
// Irrespective of the filter, the headline counts are for one snapshot.
function toggleExpectations(checked) {
  assert.ok(elements.app.innerHTML.includes('id="expected"'));
  for (const fn of changes) fn({target: {id: 'expected', checked}});
  assert.equal(elements.app.innerHTML.includes('id="expected" checked'), checked);
}
function checkFilter() {
  const {D, W} = run('({D, W})');
  show('#/');
  toggleExpectations(false);
  const home = elements.intro.innerHTML;
  const verified = D.results.filter(r => r.stage === 'verified');
  assert.ok(home.includes(`<b>${verified.length}</b>${W.metric_verified}`));
  for (const m of D.models)
    assert.equal(elements.app.innerHTML.includes(at('model', m.id) + '"'), verified.some(r => r.model === m.id));
  toggleExpectations(true);
  assert.equal(elements.intro.innerHTML, home);
  show('#/criteria');
  const counts = elements.intro.innerHTML;
  assert.equal(elements.app.innerHTML.includes('class="cov due"'),
    D.relations.some(r => r.kind === 'covers' && r.stage !== 'verified'));
  assert.ok(counts.includes(`<b>${D.relations.filter(r => r.stage === 'verified').length}</b>${W.metric_relations}`));
  toggleExpectations(false);
  assert.equal(elements.intro.innerHTML, counts);
  assert.ok(!elements.app.innerHTML.includes('class="cov due"'));
  for (const r of D.relations) {
    assert.equal(elements.app.innerHTML.includes(`<dd><code>${r.target}</code></dd>`), r.stage === 'verified', r.target);
  }
  for (const row of D.results.filter(r => r.stage !== 'verified').slice(0, 30)) {
    const address = at('model', row.model, row.boundary, row.condition);
    const hidden = show(address);
    assert.ok(hidden.includes(stage(row)), row.target);
    assert.ok(!hidden.includes(W.expected_value), row.target);
    toggleExpectations(true);
    assert.ok(elements.app.innerHTML.includes(W.expected_value), row.target);
    assert.ok(!elements.app.innerHTML.includes('class="pill int pend"'), row.target);
    assert.ok(!elements.app.innerHTML.includes('class="pill non pend"'), row.target);
    toggleExpectations(false);
  }
  show('#/');
  toggleExpectations(true);
  function stage(row) { return W['stage_' + row.stage]; }
}

// A criterion's label applies only to its own verified holds. Pair an
// early spin-one witness with a second criterion carrying the other label.
function checkLabels() {
  const {D, index, verdict, pills} = run('({D, index, verdict, pills})');
  const results = D.results, criteria = D.criteria;
  const model = 'SpinOneNearestNeighbor', boundary = 'periodic', condition = 'freeSpins';
  const first = 'LocalConservedQuantityHierarchy', other = 'NoHigherLocalCharges';
  D.criteria = [{id: first, title: first, kind: 'integrable'}, {id: other, title: other, kind: 'nonintegrable'}];
  const row = (criterion, expectation, stage) => ({
    model, boundary, condition, criterion, expectation, stage,
    target: [model, criterion, boundary, condition].join('_'),
  });
  function check(expected, ...rows) {
    D.results = rows;
    index();
    const value = verdict(model, boundary, condition);
    assert.equal(value.v, expected);
    const labels = pills(value);
    assert.equal(labels.includes('class="pill int"'), ['int', 'both'].includes(expected));
    assert.equal(labels.includes('class="pill non"'), ['non', 'both'].includes(expected));
    assert.doesNotMatch(labels, /[Cc]ontradiction|矛盾/);
  }
  for (const stage of ['draft', 'waiting', 'stated', 'proved']) check('none', row(first, 'holds', stage));
  for (const result of ['fails', 'not_applicable']) check('none', row(first, result, 'verified'));
  check('int', row(first, 'holds', 'verified'));
  check('both', row(first, 'holds', 'verified'), row(other, 'holds', 'verified'));
  D.results = results;
  D.criteria = criteria;
  index();
}

// Open the actual task URLs, including a proposition reachable from another one.
function participationView() {
  const {tasks, byId} = run('researchWork(D, SITE.work)');
  assert.equal(Object.keys(byId).length, tasks.length);
  const open = address => {
    location.hash = address;
    run('route()');
    assert.equal(elements.app.hidden, true);
    assert.equal(elements.work.hidden, false);
    assert.match(elements.top.innerHTML, /href="#\/participate" class="active"/);
    assert.equal(count(elements.tabs.innerHTML, 'data-act="category"'), 7);
    for (const id of ['list', 'inspector', 'intro', 'newwork'])
      assert.doesNotMatch(elements[id].innerHTML, /\bundefined\b|\bNaN\b|\[object /, address);
  };
  open('#/participate');
  const {D, W, SITE, esc} = run('({D, W, SITE, esc})');
  const verified = D.results.filter(r => r.stage === 'verified').map(r => r.target);
  for (const row of [...D.results, ...D.specializations, ...D.wholes, ...D.relations, ...D.lemmas]) {
    if (row.stage === 'proved') assert.equal(byId[row.target]?.type, 'verification', row.target);
    if (row.stage === 'stated') assert.equal(byId[row.target]?.type, 'proof', row.target);
    if (row.stage === 'verified') assert.ok(!byId[row.target], row.target);
  }
  const ranked = tasks.sort(run('byImpact'));
  if (ranked.length) assert.ok(elements.list.innerHTML.includes(`data-task-row="${ranked[0].id}"`));
  const examples = new Map();
  for (const task of tasks) {
    examples.set(task.category, task);
    for (const e of task.effects) {
      assert.ok(byId[e.id].upstream.includes(task.id));
      assert.equal(byId[e.id].category, 'proof');
      examples.set('downstream', byId[e.id]);
    }
  }
  for (const item of tasks) {
    if (!item.target) continue;
    const address = '#/participate?task=' + encodeURIComponent(item.id);
    open(address);
    const body = elements.inspector.innerHTML;
    assert.ok(body.includes('data-act="claim"'), item.id);
    for (const text of ['AGENTS.md', 'python3 tasks/status.py --target ' + item.id,
      'python3 tasks/explain.py ' + item.id, item.boundary, item.condition, item.sizes,
      item.hypotheses, item.hypothesis, item.registration, item.statement_file,
      item.document, item.proof_file, item.receipt])
      if (text) assert.ok(body.includes(esc(text)), item.id + ' · ' + text);
    assert.ok(!verified.includes(item.id));
    if (item.stage === 'proved') {
      assert.equal(item.type, 'verification');
      assert.equal(SITE.work[item.id], undefined);
      assert.ok(body.includes(W.stage_proved), item.id);
      assert.ok(body.includes(item.verification.record), item.id);
      for (const gap of item.verification.upstream_gaps) {
        assert.ok(body.includes(gap.reason), gap.target);
        for (const path of gap.paths) assert.ok(body.includes(path.join(' → ')), gap.target);
      }
    } else if (item.stage === 'stated') {
      assert.equal(item.type, 'proof');
      open(address + '&view=impact');
      assert.match(elements.inspector.innerHTML, /Hypothetical|假设推演/);
    }
    if (item.relation) assert.ok(body.includes('tasks/registry/relations/'), item.id);
  }
  assert.deepEqual(D.results.filter(r => r.stage === 'verified').map(r => r.target), verified);
  for (const item of examples.values()) {
    const address = '#/participate?task=' + encodeURIComponent(item.id);
    open(address);
    assert.ok(elements.inspector.innerHTML.includes(item.id));
    assert.ok(elements.inspector.innerHTML.includes('AGENTS.md'));
    if (item.category === 'proof' && item.criterion)
      assert.ok(run(`why(RES[${JSON.stringify(item.id)}])`).includes(address));
    for (const view of ['paths', 'impact']) open(address + '&view=' + view);
  }
  for (const cat of ['proof', 'model', 'criterion', 'expectation', 'specialization', 'relation']) {
    open('#/participate?cat=' + cat);
    if (!examples.has(cat)) assert.ok(elements.newwork.innerHTML.includes('AGENTS.md'));
  }
  show('#/');
  assert.equal(elements.work.hidden, true);
}

assert.equal(run('showExpected'), false);
for (const language of ['en', 'zh']) {
  run(`setLanguage(${JSON.stringify(language)})`);
  checkLabels();
  checkFilter();
  participationView();
  everyView();
}
for (const language of ['en', 'zh']) {
  run(`setLanguage(${JSON.stringify(language)})`);
  grow();
  checkFilter();
  everyView();
}
// Today every registered result may be verified, and then nothing above tells a theorem from an
// expectation. So once more with part of the results and of the relations set back to earlier stages.
for (const language of ['en', 'zh']) {
  run(`setLanguage(${JSON.stringify(language)})`);
  const {D} = run('({D})');
  const stages = ['draft', 'waiting', 'stated', 'proved'];
  D.results.forEach((r, i) => { if (i % 3 === 0) r.stage = stages[(i / 3) % stages.length]; });
  D.relations.forEach((r, i) => { if (i % 4 === 0) r.stage = 'waiting'; });
  run('index()');
  assert.ok(D.results.some(r => r.expectation === 'holds' && r.stage !== 'verified'));
  everyView();
}
