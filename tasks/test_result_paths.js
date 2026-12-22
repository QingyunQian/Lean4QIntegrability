// Exercise the built page with the document hooks used to render its initial view.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const vm = require('node:vm');
const html = fs.readFileSync(process.argv[2], 'utf8');
const script = html.split('<script>').at(-1).split('</script>')[0];
const elements = {main: {}, head: {}, lang: {}};
const page = vm.createContext({
  URLSearchParams, location: {hash: '', search: '?lang=en'}, window: {},
  document: {documentElement: {}, addEventListener() {}, getElementById: id => elements[id]},
});
vm.runInContext(script, page);
for (const label of ['Blocked', '受阻']) {
  const {D, RES, SITE, detail, renderMain} = vm.runInContext('({D, RES, SITE, detail, renderMain})', page);
  // Keep testing the unstated branch even if every real target acquires a result.
  const target = 'test_unstated';
  const count = RES.length;
  D.paths.push({
    model: RES[0].model, target, inputs: ['source', 'relation'], label, expectation: 'fails',
    note: 'Claim.specialize · NotApplicableClaim.not_fails',
    receipts: {outside: 'outside.json', special: 'special.json'},
  });
  renderMain();
  assert.equal(RES.length, count);
  assert.ok(elements.main.innerHTML.includes('NotApplicableClaim.not_fails'));
  const details = new Map(RES.map(x => [x.target, detail(x)]));
  for (const p of D.paths) {
    const body = details.get(p.target) || elements.main.innerHTML;
    if (!details.has(p.target)) assert.ok(body.includes('<code>' + p.target + '</code>'));
    assert.ok(body.includes('<b>' + p.label + '</b>'));
    assert.ok(body.includes(p.inputs.map(name => '<code>' + name + '</code>').join(' → ')));
    for (const [name, receipt] of Object.entries(p.receipts)) {
      assert.ok(body.includes('<code>' + name + '</code>'));
      if (SITE.source && receipt) assert.ok(body.includes(SITE.source + '/' + receipt));
    }
  }
  const route = {sources: ['negativeA', 'negativeC'], via: 'chosenCover', chain: ['containment']};
  const proof = detail({...RES[0], routes: [route]});
  let position = -1;
  for (const name of [...route.sources, route.via, ...route.chain]) {
    const next = proof.indexOf('<code>' + name + '</code>');
    assert.ok(next > position);
    position = next;
  }
  // A route to `fails` through an exclusion names what makes the criterion apply.
  const scoped = detail({...RES[0], routes: [{source: 'positive', via: 'exclusion', scope: ['sameScope']}]});
  assert.ok(scoped.indexOf('<code>exclusion</code>') < scoped.indexOf('<code>sameScope</code>'));
  assert.ok(!proof.includes('{scope}') && !scoped.includes('{scope}'));
  assert.notEqual(
    scoped.replace('<code>sameScope</code>', ''),
    detail({...RES[0], routes: [{source: 'positive', via: 'exclusion'}]})
  );
  elements.lang.onclick();
}
