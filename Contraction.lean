module

public import Values

@[expose] public section

namespace PrimeRota.Site
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "I" => Option (ZMod p)
variable (K : Type*) [Field K] [CharP K p] (s : Site (Option (ZMod p)))

def δ (u v : Trip I) : K := if u = v then 1 else 0
noncomputable def recipe (i j k : I) (v : Trip I) : K :=
    (d p : K) * (5 * δ K (i,j,k) v -
      3 * (δ K (j,i,k) v + δ K (i,k,j) v + δ K (k,j,i) v) +
      2 * (δ K (j,k,i) v + δ K (k,i,j) v))

lemma diag_value (h : 2 < p) (i j k : I) :
    s.tau K (i,i) (j,j) (k,k) = recipe K i j k (i,j,k) := by
  by_cases a : i = j
  · subst j
    by_cases b : i = k
    · subst k; rw [s.triple K h]; simp [recipe,δ]; right; ring
    rw [s.double K h i k b]
    simp [recipe,δ,b,(Ne.symm b)]; ring
  by_cases b : i = k
  · subst k
    rw [s.bc_swap K h,s.double K h i j a]
    simp [recipe,δ,a,(Ne.symm a)]; ring
  by_cases c : j = k
  · subst k
    rw [s.rot K h,s.double K h j i (Ne.symm a)]
    simp [recipe,δ,a,(Ne.symm a)]; ring
  rw [s.distinct K h _ _ _ a b c]
  simp [recipe,δ,a,b,c,(Ne.symm a),(Ne.symm b),(Ne.symm c)]; ring

lemma trans_value (h : 2 < p) (i j k : I) :
    s.tau K (i,j) (j,i) (k,k) = recipe K i j k (j,i,k) := by
  by_cases a : i = j
  · subst j; exact s.diag_value K h _ _ _
  by_cases b : i = k
  · subst k
    rw [s.ab_swap K h,s.short K h i j a]
    simp [recipe,δ,a,(Ne.symm a)]; ring
  by_cases c : j = k
  · subst k
    rw [s.short K h j i (Ne.symm a)]
    simp [recipe,δ,a,(Ne.symm a)]; ring
  rw [s.long K h j i k (Ne.symm a) c b]
  simp [recipe,δ,a,b,c,(Ne.symm a),(Ne.symm b),(Ne.symm c)]; ring

lemma cyc_value (h : 2 < p) (i j k : I) :
    s.tau K (i,j) (j,k) (k,i) = recipe K i j k (j,k,i) := by
  by_cases a : i = j
  · subst j
    by_cases b : i = k
    · subst k; exact s.diag_value K h _ _ _
    rw [s.rot K h,s.ab_swap K h,s.short K h i k b]
    simp [recipe,δ,b,(Ne.symm b)]; ring
  by_cases b : i = k
  · subst k
    rw [s.trans_value K h]
  by_cases c : j = k
  · subst k
    rw [s.bc_swap K h,s.short K h j i (Ne.symm a)]
    simp [recipe,δ,a,(Ne.symm a)]; ring
  rw [s.cycle K h k i j (Ne.symm b) (Ne.symm c) a]
  simp [recipe,δ,a,b,c,(Ne.symm a),(Ne.symm b),(Ne.symm c)]; ring

set_option maxHeartbeats 600000 in
theorem coefficients (h : 2 < p) (i j k a b c : I) :
    s.tau K (i,a) (j,b) (k,c) = recipe K i j k (a,b,c) := by
  by_cases t : Balanced i j k a b c
  · rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact s.diag_value K h _ _ _
    · exact s.trans_value K h _ _ _
    · rw [s.rot K h,s.rot K h,s.trans_value K h]
      simp only [recipe,δ,Prod.mk.injEq,and_comm,and_left_comm,and_assoc]
      ring
    · rw [s.rot K h,s.trans_value K h]
      simp only [recipe,δ,Prod.mk.injEq,and_comm,and_left_comm,and_assoc]
      ring
    · exact s.cyc_value K h _ _ _
    · rw [s.ab_swap K h,s.cyc_value K h]
      simp only [recipe,δ,Prod.mk.injEq,and_comm,and_left_comm,and_assoc]
      ring
  have z := not_not.mp (mt (s.support i j k a b c) t)
  rw [tau,z,Int.cast_zero]
  simp only [recipe,δ,Prod.mk.injEq]
  unfold Balanced at t
  split_ifs <;> first | ring1 | grind

omit [CharP K p] in
private lemma select (u : Trip I) (f : Trip I → K) :
    ∑ v, δ K u v * f v = f u := by simp [δ]

theorem contract (h : 2 < p) (X Y Z : Sq I K) :
    s.form X Y Z = (d p : K) * ∑ u : Trip I,
      let x := u.1
      let y := u.2.1
      let z := u.2.2
      5 * value X Y Z u u - 3 *
        (value X Y Z u (y,x,z) + value X Y Z u (x,z,y) + value X Y Z u (z,y,x)) +
        2 * (value X Y Z u (y,z,x) + value X Y Z u (z,x,y)) := by
  rw [tensor,mul_sum]
  refine sum_congr rfl ?_
  rintro ⟨x,y,z⟩ _
  have eq (v : Trip I) : (s.T (x,v.1) (y,v.2.1) (z,v.2.2) : K) = recipe K x y z v :=
    s.coefficients K h x y z _ _ _
  simp only [eq,recipe,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,select]

end PrimeRota.Site
