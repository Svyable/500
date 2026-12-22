module
public import Fifth709
@[expose] public section
namespace Erdos709
open Finset

/-- Integer version of the GCD sum. Division rounds down term by term. -/
def gcdSum (D : Finset ℕ) (K : ℕ) :=
  ∑ d ∈ D, ∑ e ∈ D, K * Nat.gcd d e / max d e

theorem collision_bound {D : Finset ℕ} (pos : ∀ d ∈ D, 0 < d) (K : ℕ) :
    collisions D K ≤ gcdSum D K := by
  let f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.1.1,p.2.1)
  unfold collisions gcdSum
  rw [card_eq_sum_card_fiberwise (s := equalProducts D K) (t := D ×ˢ D) (f := f) ?_,sum_product]
  · apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro e he
    let L := Nat.lcm d e
    let F := (equalProducts D K).filter fun p => f p = (d,e)
    let j := fun p : (ℕ × ℕ) × (ℕ × ℕ) => stepSize p.1 / L
    have pd := pos d hd
    have pe := pos e he
    have facts (p : (ℕ × ℕ) × (ℕ × ℕ)) (hp : p ∈ F) :
        p.1.1 = d ∧ p.2.1 = e ∧ 0 < j p ∧ L * j p = d*p.1.2 ∧
        L * j p = e*p.2.2 ∧ p.1.2 ≤ K ∧ p.2.2 ≤ K := by
      rcases p with ⟨⟨a,t⟩,b,u⟩
      obtain ⟨hp,ef⟩ := mem_filter.mp hp
      obtain ⟨a1,e1⟩ := mem_filter.mp hp
      have both := mem_product.mp a1
      have hp := And.intro (And.intro both e1) ef
      simp only [mem_product,mem_Icc,f,Prod.mk.injEq,stepSize] at hp
      obtain ⟨⟨⟨⟨_,ht,bt⟩,_,_,bu⟩,eq⟩,rfl,rfl⟩ := hp
      have dv := Nat.lcm_dvd (dvd_mul_right a t) (show b ∣ a*t by rw [eq]; exact dvd_mul_right _ _)
      have g := Nat.mul_div_cancel' dv
      exact ⟨rfl,rfl,Nat.pos_of_mul_pos_left (g.symm ▸ Nat.mul_pos pd ht),g,g.trans eq,bt,bu⟩
    refine (card_le_card_of_injOn (s := F) (t := Icc 1 (K*Nat.gcd d e / max d e))
      j ?_ ?_).trans (by rw [Nat.card_Icc,Nat.add_sub_cancel])
    · intro p hp
      obtain ⟨_,_,pj,a,b,t,u⟩ := facts p hp
      refine mem_Icc.mpr ⟨pj,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      have key : j p * (d*e) = Nat.gcd d e * (L * j p) := by
        rw [← Nat.gcd_mul_lcm d e]
        unfold L; ring
      rcases le_total d e with h | h
      · rw [max_eq_right h]
        apply Nat.le_of_mul_le_mul_left _ pd
        calc
          _ = j p * (d*e) := by ring
          _ = _ := key
          _ ≤ Nat.gcd d e * (d*K) := Nat.mul_le_mul_left _ (a.le.trans (Nat.mul_le_mul_left _ t))
          _ = _ := by ring
      · rw [max_eq_left h]
        apply Nat.le_of_mul_le_mul_left _ pe
        calc
          _ = j p * (d*e) := by ring
          _ = _ := key
          _ ≤ Nat.gcd d e * (e*K) := Nat.mul_le_mul_left _ (b.le.trans (Nat.mul_le_mul_left _ u))
          _ = _ := by ring
    · intro p hp q hq eq
      obtain ⟨a,b,_,t,u,_⟩ := facts p hp
      obtain ⟨c,g,_,v,w,_⟩ := facts q hq
      rw [eq] at t u
      exact Prod.ext (Prod.ext (a.trans c.symm) (Nat.eq_of_mul_eq_mul_left pd (t.symm.trans v)))
        (Prod.ext (b.trans g.symm) (Nat.eq_of_mul_eq_mul_left pe (u.symm.trans w)))
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨(mem_product.mp a).1,(mem_product.mp b).1⟩

private theorem join {A : Finset ℕ} {s a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (l : HasDistinctMultiples (A.filter P) s a)
    (r : HasDistinctMultiples (A.filter fun d => ¬ P d) (s+a) b) :
    HasDistinctMultiples A s (a+b) := by
  obtain ⟨f,hf,lf⟩ := l
  obtain ⟨g,hg,rg⟩ := r
  simp only [window,mem_Icc,mem_filter] at lf rg
  refine ⟨fun x => if P x then f x else g x,?_,?_⟩
  · intro x hx y hy eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact hf (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
    · have := lf x ⟨hx,by assumption⟩
      have := rg y ⟨hy,by assumption⟩
      omega
    · have := rg x ⟨hx,by assumption⟩
      have := lf y ⟨hy,by assumption⟩
      omega
    · exact hg (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
  · intro x hx
    simp only [window,mem_Icc]
    split
    · obtain ⟨bounds,dv⟩ := lf x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩
    · obtain ⟨bounds,dv⟩ := rg x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩

/-- A bound on product collisions of all subsets suffices uniformly in
the maximum, including sets spread over arbitrarily many dyadic intervals. -/
theorem collision_matching {A : Finset ℕ} {M C k : ℕ} (hk : 0 < k) (hc : 0 < C)
    (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M)
    (size : 6*C^5*A.card^2 ≤ k^5)
    (cost : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (6*k*M) := by
  induction M using Nat.strong_induction_on generalizing A s with
  | h M ih =>
    by_cases m : M = 0
    · refine ⟨id, fun _ _ _ _ h => h, ?_⟩
      intro d h
      have := hd d h
      omega
    let B := A.filter fun d => d ≤ M/2
    let T := A.filter fun d => ¬ d ≤ M/2
    have lo : B ⊆ A := filter_subset _ _
    have hi : T ⊆ A := filter_subset _ _
    have inherit (F : Finset ℕ) (h : F ⊆ A) : 6*C^5*F.card^2 ≤ k^5 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card h) 2)).trans size
    have l : HasDistinctMultiples B s (6*k*(M/2)) :=
      ih (M/2) (by omega) (fun d h => ⟨(hd d (lo h)).1, (mem_filter.mp h).2⟩)
        (inherit B lo) (fun _ h => cost _ (Subset.trans h lo)) s
    have r : HasDistinctMultiples T (s+6*k*(M/2)) (3*k*M) := by
      refine band_matching hk hc ?_ (inherit T hi) ?_ _
      · intro d h
        have := (mem_filter.mp h).2
        exact ⟨by omega, (hd d (hi h)).2⟩
      · intro D sub
        have u := Subset.trans sub hi
        exact cost D u
    obtain ⟨f,inj,valid⟩ := join (A := A) (fun d => d ≤ M/2) l r
    refine ⟨f,inj,?_⟩
    intro d h
    obtain ⟨hw,dv⟩ := valid d h
    have le : 6*k*(M/2) ≤ 3*k*M := by
      rw [show 6*k*(M/2) = 3*k*(2*(M/2)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have e : 6*k*M = 2*(3*k*M) := by ring
    simp only [window,mem_Icc] at hw ⊢
    exact ⟨by omega,dv⟩

theorem works_of_gcd_sums {n k C : ℕ} (hk : 0 < k) (hc : 0 < C)
    (size : 6*C^5*n^2 ≤ k^5)
    (cost : ∀ D : Finset ℕ, D.card ≤ n → (∀ d ∈ D, 0 < d) →
      gcdSum D (12*k) ≤ C*D.card*k) :
    Works n (6*k) := by
  intro A M hA _ top lo s
  rw [← hA] at size
  apply collision_matching hk hc _ size _ s
  · intro d h
    exact ⟨by have := lo d h; omega,top d h⟩
  · intro D sub
    have pos (d) (h : d ∈ D) : 0 < d := by have := lo d (sub h); omega
    exact (collision_bound pos _).trans (cost D ((card_le_card sub).trans hA.le) pos)
#print axioms off_sq
#print axioms band_matching
#print axioms collision_bound
#print axioms collision_matching
#print axioms works_of_gcd_sums
end Erdos709
