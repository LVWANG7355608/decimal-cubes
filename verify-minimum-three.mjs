import assert from 'node:assert/strict';

const K = 157898n;
const D = 10n ** 6n;
const X = D ** 2n;
const largeBorrow = (3n * K ** 2n + D - 1n) / D;
const head = String(K ** 3n - largeBorrow);
let root = K * D - 1n;
let shift = X;
let checked = 0;
for (let n = 0; n <= 15; ++n) {
  const L = 2 ** n;
  const T = 3 * L - 1;
  const powers = Array.from({length: n + 1}, (_, j) => 2 ** j);
  const powerSet = new Set(powers);
  const pairs = new Uint8Array(T + 2);
  const triples = new Uint8Array(T + 2);
  for (const i of powers) {
    for (const j of powers) {
      ++pairs[i + j];
      for (const k of powers) ++triples[i + j + k];
    }
  }
  const cube = String(root ** 3n);
  assert.equal(cube.length, 36 * L - 2);
  assert(cube.startsWith(head) && /^[3-9]+$/.test(cube));
  const scaled = cube + '000000';
  for (let t = 1; t <= T; ++t) {
    const inSet = powerSet.has(t);
    const coeff = (inSet ? -3n * K ** 2n * D : 0n)
      + 3n * K * BigInt(pairs[t + 1]) - D * BigInt(triples[t + 1]);
    const left = inSet ? largeBorrow : 1n;
    const right = t === T ? 0n : powerSet.has(t + 1) ? largeBorrow : 1n;
    const offset = head.length + 12 * (t - 1);
    assert.equal(String(coeff + X * left - right), scaled.slice(offset, offset + 12));
    ++checked;
  }
  console.log(n, cube.length, n === 0 ? cube : 'ok');
  root = shift * root - 1n;
  shift *= shift;
}
console.log('Checked blocks:', checked);
