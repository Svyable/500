import Online
import AllQuadratic

/-! Connect the exact signed two-slot identity with local alternatives on triples. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota PrimeRota.Two
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

noncomputable def scored {I : Type} [Fintype I] [DecidableEq I]
    (a b : I) (B : Matrix I I K) : Finset (Perm I) :=
  univ.filter (fun r => placed (couple a b 1 B r) ≠ 0)

theorem triples {I : Type} [Fintype I] [DecidableEq I]
    {a b : I} (ab : a ≠ b) (B : Matrix I I K) :
    ∀ r ∈ scored a b B, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ scored a b B, t ≠ r ∧ ∀ j ∉ U, t j = r j := by
  intro r hr U hu
  have e := (pair_iff ab 1 B r).mp (mem_filter.mp hr).2
  obtain ⟨t,ht,ne,fix⟩ := local_swap (by simp [ab.symm]) e U (by simpa using hu)
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,(pair_iff ab 1 B t).mpr ht⟩,ne,fix⟩

theorem cover {a b : D} (h : 2 < p) (ab : a ≠ b) {B Y : Matrix D D K}
    (nb : B.det ≠ 0) (by' : B * Y = 1) (x i y j : D) (xy : x ≠ y) (ij : i ≠ j)
    (nz : B x j * Y j x + B y i * Y i y ≠ 0) :
    ∃ r ∈ scored a b B, r i = x ∧ r j = y := by
  by_contra miss
  have coef : (W a b a b b a : K) = 2 * (M a b a b : K) := by
    have v := congrArg (fun z : ℤ => (z:K)) (swap_integer (even_size h) ab ab)
    simpa [ZMod.card] using v
  have z := blank_two (x := x) (y := y) ab ij nb by' (by
    intro r hr e f
    exact miss ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,e,f⟩)
  have t := two_slots h ab ij xy by'
  dsimp only at t
  rw [z,coef,sub_self] at t
  apply nz
  apply (mul_eq_zero.mp (show 2 * (M a b a b : K) *
      (B x j * Y j x + B y i * Y i y) = 0 by
    simpa only [zero_mul,mul_zero,sub_zero,zero_add,add_zero] using t.symm)).resolve_left
  exact mul_ne_zero (odd_ne K h) (M_ne K h a b a b ab ab)

omit [CharP K p] in
theorem transitions {B : Matrix D D K} (nb : B.det ≠ 0) :
    (∀ x, ∑ i, B x i * B⁻¹ i x = 1) ∧ (∀ i, ∑ x, B x i * B⁻¹ i x = 1) := by
  constructor
  · intro x
    rw [← Matrix.mul_apply,mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb),Matrix.one_apply_eq]
  · intro i
    simp_rw [mul_comm (B _ i)]
    rw [← Matrix.mul_apply,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr nb),Matrix.one_apply_eq]

omit [CharP K p] in
/-- Any bound proved for the normalized support yields simultaneous second
and subsequent veto protection, for any prescribed order of the first row. -/
theorem upgrade {a b : D} (ab : a ≠ b) (A B : Matrix D D K) (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) (ρ : Perm D) (ban : Finset (Perm D)) (k : ℕ)
    (small : ban.card < k) (enough : ∀ T : Matrix D D K, T.det ≠ 0 → k ≤ (scored a b T).card) :
    ∃ r ∉ ban, Resilient (p-1) {b,a} (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r) := by
  let A' := A.submatrix ρ id
  have na := reorder A ha ρ
  have ne : (B * A'⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A'.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr na),det_one]
    exact one_ne_zero
  obtain ⟨r,hr,nb⟩ := exists_mem_notMem_of_card_lt_card (small.trans_le (enough _ ne))
  have ok := transport a b ab A' B r na (mem_filter.mp hr).2
  have pos := hp.out.pos
  exact ⟨r,nb,Branching.play _ (by simp [ab.symm,ZMod.card]; omega) (first_order ab A B ρ r ok)⟩

end Branching
#print axioms Branching.triples
#print axioms Branching.cover
#print axioms Branching.transitions
#print axioms Branching.upgrade
