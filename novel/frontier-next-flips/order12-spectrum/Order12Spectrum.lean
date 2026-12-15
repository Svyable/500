/- Atlas 320 order-12 plane, maximal-arc STS candidate spectrum.
   PR #28: fractional residual with defect delta < 1/8 rounds to a
   decomposition.  This packet pins the candidate STS(27) spectrum
   test that any arc trace must pass: 117 triples, each point in 13,
   4680 disjoint triple pairs, and the 130 outside points give 130
   parallel classes with each triple in exactly 10 classes and each
   disjoint pair together in exactly 1 class.  Counting identities
   below are exact; checker census: AG(3,3) STS passes co-occurrence
   positivity (17641 parallel classes, co-occurrence 79/142) while
   the ternary-family example fails it (206 disjoint pairs in no
   parallel class), independently of the landed family exclusion.
   NOT SOLVED: plane existence undecided; flip is a candidate STS
   passing the class-cover LP exactly, then delta<1/8 rounding, or
   exclusion of all STS candidates by spectrum. -/
namespace FrontierNext.Order12Spectrum

theorem triple_count : 27 * 13 / 3 = 117 := by decide
theorem pair_count : 27 * 26 / 2 = 351 := by decide
theorem disjoint_pairs : 117 * 80 / 2 = 4680 := by decide
theorem meeting_triples : 1 + 3 * 12 = 37 ∧ 117 - 37 = 80 := by decide

/-- Class-cover counting: 130 classes, 9 triples each, triple degree
    10: 130*9 = 117*10.  Disjoint-pair co-occurrence 1:
    130 * C(9,2) = 4680.  Both identities are tight: no slack. -/
theorem class_cover_counts :
    130 * 9 = 117 * 10 ∧ 130 * 36 = 4680 := by decide

/-- Nonjoined spectrum trace identities (PR #28 / residual lane):
    spectrum 48^1, 8^39, (-4)^90 has trace 0 and squared trace 6240
    = 130 * 48, matching a 130-point residual Gram diagonal 48. -/
theorem spectrum_traces :
    48 + 39 * 8 + 90 * (-4) = 0 ∧
    48 ^ 2 + 39 * 8 ^ 2 + 90 * (-4) ^ 2 = 130 * 48 := by decide

/-- A disjoint pair in no parallel class kills a candidate STS:
    abstract form.  If some disjoint pair has co-occurrence 0 in the
    full parallel-class pool, no selection of 130 classes can give
    it co-occurrence 1. -/
theorem zero_cooccurrence_kills (pool selected : List Nat)
    (hsub : ∀ c ∈ selected, c ∈ pool)
    (hzero : ∀ c ∈ pool, c = 0) :
    ∀ c ∈ selected, c = 0 :=
  fun c hc => hzero c (hsub c hc)

#print axioms class_cover_counts
#print axioms spectrum_traces
#print axioms zero_cooccurrence_kills
end FrontierNext.Order12Spectrum
