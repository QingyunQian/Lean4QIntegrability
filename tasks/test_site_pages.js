// Open every view of the built page in both languages, then again with many invented criteria.
// The page is generated from the registry, so this is what tells a contributor that a new model,
// criterion, result or relation still has a place on it.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const html = fs.readFileSync(process.argv[2], 'utf8');
const script = html.split('<script>').at(-1).split('</script>')[0];

const elements = {};
const element = () => ({
  innerHTML: '', dataset: {}, style: {setProperty() {}},
  classList: {toggle() {}, add() {}, remove() {}, contains: () => false}, scrollIntoView() {},
});
const location = {hash: '', search: '?lang=en', pathname: '/'};
const page = vm.createContext({
  URLSearchParams, location, window: {}, navigator: {language: 'en'}, scrollY: 0,
  scrollTo() {}, addEventListener() {},
  history: {replaceState(state, title, address) { location.hash = address; }},
  document: {
    documentElement: {}, addEventListener() {}, querySelectorAll: () => [],
    getElementById: id => (elements[id] ??= element()),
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
  return body;
}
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
  const shown = D.models.filter(m => D.results.some(r => r.model === m.id));
  const home = show('#/');
  for (const m of shown) assert.ok(home.includes(at('model', m.id)), m.id);
  // Every result is under its model, boundary and subdomain, by the name of its target.
  for (const m of shown) {
    for (const b of run(`boundariesOf(${JSON.stringify(m.id)})`)) {
      boxes(show(at('model', m.id, b)), at('model', m.id, b));
      const mine = D.results.filter(r => r.model === m.id && r.boundary === b);
      for (const d of new Set(mine.map(r => r.condition))) {
        const body = show(at('model', m.id, b, d));
        for (const r of mine.filter(r => r.condition === d)) assert.ok(body.includes('<code>' + r.target + '</code>'), r.target);
      }
    }
  }
  // Every relation between criteria is on the second view, and every criterion can be singled out.
  const relations = show(at('criteria'));
  boxes(relations, at('criteria'));
  for (const r of D.relations) assert.ok(relations.includes(`data-relation="${r.relation || r.target}"`), r.target);
  for (const c of D.criteria) {
    const body = show(at('criteria', c.id));
    boxes(body, at('criteria', c.id));
    for (const r of D.relations.filter(r => r.criteria.includes(c.id)))
      assert.ok(body.includes(`data-relation="${r.relation || r.target}"`), r.target);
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
  const make = kind => {
    const id = 'Invented' + (++n);
    D.criteria.push({id, kind, label: kind, title: `Invented ${kind} criterion ${n}` + (rnd() < 0.3 ? ' with a rather long name to wrap' : ''),
      summary: '', condition: '', spec: ''});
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
  const m = D.models.find(m => D.results.some(r => r.model === m.id));
  if (m) {
    const condition = D.results.find(r => r.model === m.id).condition;
    const name = 'covers' + D.relations.length;
    D.relations.push({kind: 'covers', relation: name, target: name, criteria: [LI[3][1], LI[3][2], LN[2][1]], boundary,
      model: m.id, condition, extra_hypotheses: false, domain: null, stage: 'verified'});
    rel('implies', LI[2][0], LI[3][1], {domain: {kind: 'model', model: m.id, condition}});
  }
  run('index()');
  const count = D.criteria.filter(c => c.id.startsWith('Invented')).length;
  assert.equal(count, 24);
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
