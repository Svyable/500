# Primitive signed factorial-shift charge

This donor-derived strengthening preserves the exact PNT coefficient from #528. For nonzero signed shift r, let g=gcd(n!,|r|), and pay log(g)+log(rad(|r|/g)). This never exceeds log|r|. Dividing the actual abc triangle before estimating it leaves all three quotient radicals explicit, including the orientation where the shift is larger than both absolute values.

The intended unconditional theorem is the same uniform prime-factor lower bound c n log n for θ+c<1 under the cheaper charge ≤θ log(n!), not the old magnitude condition. The boundary r=-n! still pays the full factorial logarithm. The zero shift is excluded.

For |r|=p^k, p>n prime, the charge is at most log p, independently of k. In particular the nearby-prime-power corollary allows p≤2n and arbitrary exponents k and either sign, for every c<1 and sufficiently large n. This is not a claim for all unrestricted shifts. Dropping the common-divisor term fails: the negative half-factorial shift gives n!/2, with greatest prime factor ≤n and radical charge O(n).

## Attribution and verification

Consumes Adam Henriksson's signed abc estimate and log/radical interfaces [donor exact pin](https://github.com/ad-he-nx/brocard-ramanujan-lean/tree/8c9e6242153a0a4dda1e1634cdc10e62b066869a) (CC BY 4.0, OAI modules Apache-2.0), [#528](https://github.com/Svyable/500/pull/528) actual primorial PNT and [Sernau edition of abc](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) Apache-2.0. No donor source is redistributed; this is a new wrapper derivation, not a proof of abc or PNT. No novelty/priority claim.

Check focused workflow and exact head for proof status. Both core and actual endpoint use warning-fatal Lean, named standard-only audits and fresh independent replay. Existing #528 sources are unchanged.
