// Exercise the built page with the document hooks used to render its views.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const html = fs.readFileSync(process.argv[2], 'utf8');
const script = html.split('<script>').at(-1).split('</script>')[0];
const elements = {};
const element = () => ({innerHTML: '', dataset: {}, style: {setProperty() {}}, scrollIntoView() {}});
const location = {hash: '', search: '?lang=en', pathname: '/'};
const page = vm.createContext({
  URLSearchParams, location, window: {}, navigator: {language: 'en'}, scrollY: 0, scrollTo() {}, addEventListener() {},
  history: {replaceState(state, title, address) { location.hash = address; }},
  document: {
    documentElement: {}, addEventListener() {}, querySelectorAll: () => [],
    getElementById: id => (elements[id] ??= element()),
  },
});
vm.runInContext(script, page);
for (const [language, label] of [['en', 'Blocked'], ['zh', '受阻']]) {
  vm.runInContext(`setLanguage('${language}')`, page);
  const {D, SITE, why, route, boundariesOf} = vm.runInContext('({D, SITE, why, route, boundariesOf})', page);
  vm.runInContext('showExpected = true', page);
  // Keep testing the unstated branch even if every real target acquires a result.
  const target = 'test_unstated';
  const count = D.results.length;
  D.paths.push({
    model: D.results[0].model, target, inputs: ['source', 'relation'], label, expectation: 'fails',
    note: 'Claim.specialize · NotApplicableClaim.not_fails',
    receipts: {outside: 'outside.json', special: 'special.json'},
  });
  // A candidate to an unstated target stays below the subdomains of its model, on the page of its
  // boundary, and adds no result.
  const pages = new Map();
  const model = (id, boundary) => {
    const address = '#/model/' + id + (boundary ? '/' + boundary : '');
    if (!pages.has(address)) {
      location.hash = address;
      route();
      pages.set(address, elements.app.innerHTML);
    }
    return pages.get(address);
  };
  const other = boundariesOf(D.results[0].model).at(-1);
  D.paths.push({...D.paths.at(-1), target: 'test_unstated_elsewhere', boundary: other});
  assert.equal(D.results.length, count);
  assert.ok(model(D.results[0].model).includes('NotApplicableClaim.not_fails'));
  const details = new Map(D.results.map(x => [x.target, why(x)]));
  for (const p of D.paths) {
    const body = details.get(p.target) || model(p.model, p.boundary);
    if (!details.has(p.target)) assert.ok(body.includes('<code>' + p.target + '</code>'));
    assert.ok(body.includes('<b>' + p.label + '</b>'));
    assert.ok(body.includes(p.inputs.map(name => '<code>' + name + '</code>').join(' → ')));
    for (const [name, receipt] of Object.entries(p.receipts)) {
      assert.ok(body.includes('<code>' + name + '</code>'));
      if (SITE.source && receipt) assert.ok(body.includes(SITE.source + '/' + receipt));
    }
  }
  // A corollary names what it follows from in the order of its proof: the results, the relation, then the chain.
  const chosen = {sources: ['negativeA', 'negativeC'], via: 'chosenCover', chain: ['containment']};
  const proof = why({...D.results[0], derived: true, routes: [chosen]});
  let position = -1;
  for (const name of [...chosen.sources, chosen.via, ...chosen.chain]) {
    const next = proof.indexOf('<code>' + name + '</code>');
    assert.ok(next > position);
    position = next;
  }
  // A route to `fails` through an exclusion names what makes the criterion apply, after the relation.
  const excluded = {source: 'positive', via: 'exclusion'};
  const scoped = why({...D.results[0], derived: true, routes: [{...excluded, scope: ['sameScope']}]});
  assert.ok(scoped.indexOf('<code>exclusion</code>') < scoped.indexOf('<code>sameScope</code>'));
  assert.notEqual(
    scoped.replace('<code>sameScope</code>', ''),
    why({...D.results[0], derived: true, routes: [excluded]})
  );
}
