module

public import Init

public section

/-!
# e(16,5) = 65116 — Palomar package Challenge

`e(n,s)` is the largest size of a family of subsets of an `n`-set with no
`s` pairwise disjoint members (Erdős–Kleitman problem). This challenge is
the exact mask-list statement proved as `KleitmanE165Cert.e16_5` in the
certified modules of the parent directory (Svyable/500 PR #371, merge
9522659) and in `Solution.lean` of this package: subsets of a 16-set are
16-bit masks (`m < 65536`), a family is a duplicate-free list of masks, and
`No5 F` says `F` has no five pairwise disjoint distinct members. The
`Disj`/`No5` definitions and the theorem statement below are verbatim from
`CertDefs.lean`/`CertFinal.lean`. The `sorry` is the comparator placeholder
by design; `Solution.lean` is sorry-free.

Label: candidate-novel maximality at `s = 5, m = 3` (`n = 5m+1`); the
attaining construction `P` is Frankl–Kupavskii's family `P(5,3,4)`
(Definition 3 of arXiv:1607.06122, J. London Math. Soc. 2017), restated
by Chi–Wang as `P(3,5,4;L)`. Priority of the upper bound is not
established; see `README.md` and `formalization.yaml`.
-/

namespace KleitmanE165Cert

def Disj (a b : Nat) : Prop := a &&& b = 0

/-- No 5 pairwise disjoint distinct members. -/
def No5 (F : List Nat) : Prop :=
  ∀ a b c d e, a ∈ F → b ∈ F → c ∈ F → d ∈ F → e ∈ F →
    Disj a b → Disj a c → Disj a d → Disj a e →
    Disj b c → Disj b d → Disj b e →
    Disj c d → Disj c e →
    Disj d e →
    a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e →
    d ≠ e → False

/-- e(16,5) = 65116: every family of subsets of a 16-set with no 5
pairwise disjoint members has at most 65116 members, and P attains it.
Certificate: cert.json (6755 rows, D = 10000), checked exactly by
check_cert.py and by kernel decide in CertValid/CertCoeff0-15. -/
theorem e16_5 : (∀ F : List Nat, F.Nodup → (∀ m ∈ F, m < 65536) →
      No5 F → F.length ≤ 65116) ∧
    ∃ F : List Nat, F.Nodup ∧ (∀ m ∈ F, m < 65536) ∧ No5 F ∧
      F.length = 65116 := by
  sorry

end KleitmanE165Cert
