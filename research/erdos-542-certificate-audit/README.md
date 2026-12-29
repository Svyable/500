# Erdős 542 certificate audit: independent numerical receipts, not a Lean closure

Donor: Shubham Phal, [exact source b4d78c8](https://github.com/shubhamphal/erdos-542/tree/b4d78c8b14967298d5bcaed2d634adc83eb909cb), Apache-2.0. The original conjecture variant is already the subject of [FC #8986](https://github.com/google-deepmind/formal-conjectures/pull/8986). No competing submission or priority claim. This is only an independent evidence audit of the held certificate premise; the stronger `only_two` variant is not addressed.

## What ran

- Donor exact C++ checker from [scripts/verify_cert_exact.cpp](https://github.com/shubhamphal/erdos-542/blob/b4d78c8b14967298d5bcaed2d634adc83eb909cb/scripts/verify_cert_exact.cpp), reviewed as a local arithmetic-only program. SHA256 of fetched text: `7ffc8830007d28b94fc5dc29e70ae098364714beb224d776e90d456abb868a8e`. The executed staged source differed only by one extra terminal newline; SHA256 `824af0f993b948a8373cef1be2a13ffec502b0fd8479763d91ba1f1f4845138c`.
- GCC 14.2.0, `g++ -O2 -fsanitize=address,undefined`; ASan/UBSan retained, leak detection disabled solely after LeakSanitizer failed under the ptrace-constrained runner. `ASAN_OPTIONS=detect_leaks=0 UBSAN_OPTIONS=halt_on_error=1 timeout 120s ./verify_cert` exited 0 in 6.389 s. Raw output below. Sanitizers and the donor's bounds are not a formal proof against every possible unsigned overflow.
- Independently written Python 3 integer recomputation of the Mertens branch, using a different composite-mask construction that strikes all integer factors, not just primes. Arbitrary precision, no fixed-width overflow. It checks the same rounding equations and compares positive margins at every applicable prime. It passed 183,072 primes below 2,500,000. Run `python check_mertens.py`; `mertens-checkpoints.json` gives exact states at 100,000-sized cuts, starting at p=2 and ending at p=2,500,000. They are numerical claims, not proofs.

```
[ref-Cert.lean] checkBaseCert = true! (nSegs=1219, bc=160961376, adaptive hits 96/75/38=1034/165/20, max_dAdd=985162418487296<2^51=1, max_dSub=940191519587700<2^51=1)
[ref-Cert.lean] checkDiamondErdos=1 (1&&1), checkSieveMertens=1, checkBaseCert=1 => allCertsValid=true!
```

## Pure-kernel seam

Exact [Cert.lean](https://github.com/shubhamphal/erdos-542/blob/b4d78c8b14967298d5bcaed2d634adc83eb909cb/Erdos542/Cert.lean) source SHA256 `68e8d03de8ee12395991831f07e5b3d174699f74125b6b69c5101e6eda2bea77` (fetched text).

The existing `sieveMertensLoop isp S L H n p lo hi` is a Bool, and discards the successful terminal state. Define a separately namespaced state transition `step : Nat → Nat × Nat → Option (Nat × Nat)` with the same prime and strict-bound checks, using the donor's enclosure functions. Define `run 0 p s = some s` and `run (n+1) p s = step p s >>= run n (p+1)`. Prove by induction:
1. `(run n p (lo,hi)).isSome = sieveMertensLoop isp S L H n p lo hi`, using exact same boolean guards.
2. `run (a+b) p s = (run a p s).bind (run b (p+a))`.
3. If the first chunk ends in `some t`, substitute t into the next chunk proof. This removes the long recursive continuation but *not* the cost of reducing the original prime array. That separate wall needs a proved compressed-mask representation or checked small sieve shards agreeing with `sievePrimes 2500000 1600`. Numerical checkpoints must never simply be assumed.

The donor's zero-import checker is pinned to Lean v4.35.0-rc2. No Lean/Lake executable or cache exists in this executor. No installation/repeated heavy download attempted. The above is a precise design for the next proof lane, not an implemented or compiled Lean discharge. Both DE sweeps and the base checker would still require their own checked decomposition. No theorem of the conjecture was independently kernel-verified here; the donor's conditional Layer 1 and unconditional native-decide Layer 2 retain their reported evidence status.

## Numerical results for the Mertens subgate

| Strict test | Prime attaining smallest integer margin | Margin (integer checker units) |
|---|---:|---:|
| A | 3 | 204788549378 |
| C | 7 | 140172907204 |
| B | 73 | 249013252800 |

Final state: p=2500000, lo=41903393246, hi=41903562799. Positive margins alone cannot discharge the quantified theorem without a certified correspondence/complete sweep.
