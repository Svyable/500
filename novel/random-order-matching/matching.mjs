/* ProofAtlas: random-order online bipartite matching.
   node matching.mjs
   No symmetry reduction of labels or restriction on actions.

   The resulting upper bound is 1013597286 / 1244678400 < 0.814345.
   Even the largest value sum is at most 7 * 7 * (7!)^2, below INT32_MAX.
   The seven rows are a, ab, ac, bd, X, abcdef, abcdefg.
   X is ace, bce or ade with probabilities 3/7, 3/7 and 1/7. Each row contains its
   diagonal vertex. Hide offline roles by a uniform permutation. If
   online IDs are given, independently relabel those too: the resulting
   ID stream is independent of all neighborhoods and can be fixed as
   private randomness, as can the algorithm's coins.

   Since each graph has distinct rows, any ordering of a seen set S
   has exactly the same compatible labeled graphs, each with the same
   number (7-|S|)! of completions. Thus even an algorithm remembering
   the entire history has the same optimal future value for each order
   given the same used mask. This follows by backward induction below.
   Integer keys use at most 49 bits, below the 53-bit exact limit.
   Keys store the sorted set of observed masks, seven bits each.
   For each possible next observation x, maximize AFTER observing x,
   BEFORE learning which compatible graph or suffix is actual.
   All values are sums over worlds, never rounded expectations.

   Averaging gives some fixed input per randomized algorithm. For k
   independent copies even revealing component IDs is harmless: fix the
   shuffle of component positions, all other components and all coins.
   The induced local strategy is online under a uniform local order.
   Sum the k bounds and average over inputs. This also rules out an
   improved ratio with a constant additive allowance. */

const states = new Map();
const labels = [];
const factorial = [1, 1, 2, 6, 24, 120, 720, 5040];

function generate(used) {
  if (used !== 127) {
    for (let bit = 1; bit < 128; bit *= 2) {
      if (used & bit) continue;
      labels.push(bit);
      generate(used | bit);
      labels.pop();
    }
    return;
  }
  for (const [variant, weight] of [[21, 3], [22, 3], [25, 1]]) {
    const graph = [1, 3, 5, 10, variant, 63, 127];
    const rows = graph.map((row, i) => {
      if (!(row & (1 << i))) throw Error("missing diagonal");
      return labels.reduce((mask, bit, j) =>
        mask + ((row >> j) & 1 ? bit : 0), 0);
    }).sort((a, b) => a - b);
    if (new Set(rows).size !== 7) throw Error("duplicate row");
    for (let subset = 0; subset < 128; subset++) {
      let key = 0;
      for (let i = 0; i < 7; i++)
        if ((subset >> i) & 1) key = key * 128 + rows[i];
      states.set(key, (states.get(key) || 0) + weight);
    }
  }
}

// Insert x into the sorted base-128 digits. Zero means already seen.
function extend(key, x) {
  let high = key, place = 1;
  while (high % 128 > x) {
    high = Math.floor(high / 128);
    place *= 128;
  }
  if (high % 128 === x) return 0;
  return (high * 128 + x) * place + key % place;
}

generate(0);
const zero = new Int32Array(128);
for (let depth = 7; depth >= 0; depth--) {
  const lower = depth ? 128 ** (depth - 1) : 0;
  for (const [key, copies] of states) {
    if (key < lower || key >= 128 ** depth) continue;
    const worlds = copies * factorial[7 - depth];
    const value = depth === 7 ? zero : new Int32Array(128);
    if (depth < 7) {
      let count = 0;
      for (let x = 1; x < 128; x++) {
        const child = extend(key, x);
        if (!child) continue;
        const next = states.get(child);
        if (!next) continue;
        count += next.worlds;
        for (let used = 0; used < 128; used++) {
          let best = next.value[used]; // Skip.
          for (let free = x & ~used; free; free &= free - 1) {
            const bit = free & -free;
            best = Math.max(best, next.value[used | bit] + next.worlds);
          }
          value[used] += best;
        }
      }
      if (count !== worlds) throw Error("incomplete partition");
    }
    states.set(key, { worlds, value });
  }
}
const root = states.get(0);
const score = root.value[0], denominator = 7 * root.worlds;
if (score !== 1013597286 || denominator !== 1244678400 ||
    1000000 * score >= 814345 * denominator) throw Error("score mismatch");
console.log(states.size, score, denominator, score / denominator);
