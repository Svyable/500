import Equality
import Links
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {w : Finset ι → ℤ}

/-- Walsh incidence sums at positive levels below four are even. -/
theorem incidence (e : ∀ x, g f x = ∑ t, w t * chi t x) (s : Finset ι)
    (l : 2 ≤ s.card) (u : s.card ≤ 3) :
    (2:ℤ) ∣ ∑ t, if s ⊆ t then w t else 0 := by
  have z := alternating s ∅
  rw [ite_eq_right (show ¬ s ⊆ ∅ by simp; intro h; simp [h] at l)] at z
  have eq (x : Finset ι) : (-1:ℤ)^x.card * g f x =
      8*((-1:ℤ)^x.card * chi ∅ x) -
        16*((-1:ℤ)^x.card * (if f x then 1 else 0)) := by
    rw [swap,show chi x ∅ = 1 by simp [chi]]
    unfold g
    split <;> ring
  have r := sum_congr (s₁ := s.powerset) rfl (fun x _ => eq x)
  simp only [sum_sub_distrib,← mul_sum,z] at r
  simp only [e,mul_sum] at r
  have p (x t : Finset ι) : (-1:ℤ)^x.card * (w t * chi t x) =
      w t * ((-1:ℤ)^x.card * chi t x) := by ring
  simp only [p] at r
  rw [sum_comm] at r
  simp only [← mul_sum,alternating] at r
  have j (t) : w t * (if s ⊆ t then (2:ℤ)^s.card else 0) =
      (2:ℤ)^s.card * (if s ⊆ t then w t else 0) := by split <;> ring
  simp only [j,← mul_sum] at r
  rcases show s.card = 2 ∨ s.card = 3 by omega with a|a <;> rw [a] at r <;> norm_num at r <;> omega

theorem lowerLevel (h : Full f) (e : ∀ x, g f x = ∑ t, w t * chi t x)
    (n : Fintype.card ι = 9) (i : ι) :
    ¬ ∀ s, i ∈ s → w s ≠ 0 → s.card = 4 := by
  intro p
  have fact (s : Finset ι) :
      w s * K s - w s * chi s {i} * K s = w s - w s * chi s {i} := by
    by_cases a : i ∈ s
    · by_cases b : w s = 0
      · simp [b]
      norm_num [K,p s a b,n]
    rw [chi,prod_singleton,sign,ite_eq_right a]; ring
  have atI := sum_congr (s₁:=univ) rfl (fun s _ => fact s)
  simp only [sum_sub_distrib,firstMoment h e,atZero h e,← e] at atI
  have bound (j : ι) : -8 ≤ ∑ s, w s * chi s {i} * chi s {j} := by
    have val (s : Finset ι) : chi s (two i j) = chi s {i} * chi s {j} := by
      by_cases t : i = j
      · subst j
        simp only [two,ite_true,chi,prod_empty,prod_singleton,sign]
        split <;> norm_num
      simp only [two,ite_eq_right t,chi,prod_insert (show i ∉ ({j} : Finset ι) by simpa),
        prod_singleton]
    have a := e (two i j)
    simp only [val,← mul_assoc] at a
    rw [← a,g]; split <;> decide
  have r := sum_le_sum (s:=univ) (fun j _ => bound j)
  rw [sum_comm] at r
  simp only [← mul_sum,oneSum] at r
  norm_num [n,g,h.2] at r atI
  linarith

set_option maxHeartbeats 800000

/-- Exclude equality in the energy bound using the odd quartic coefficients. -/
theorem improved (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) : 19 ≤ count f := by
  by_contra! lt
  obtain ⟨w,d,e⟩ := spectrum p
  have b := (nine h p n).1
  obtain ⟨pf,w0,shape⟩ := evenSpectrum h e d n b (by omega)
  let H := univ.filter fun s => s.card = 4 ∧ w s = 1
  have mem (s) : s ∈ H ↔ s.card = 4 ∧ w s = 1 := by simp [H]
  have eq (s : Finset ι) : (if s ∈ H then (1:ℤ) else 0) =
      2 * (if s.card = 4 ∧ top f s ≠ 0 then 1 else 0) - (if s.card = 4 then w s else 0) := by
    simp only [mem]
    by_cases k : s.card = 4
    · rw [top_eq e d s k]
      by_cases q : w s = 0
      · simp [k,q]
      have a := shape s (by intro z; simp [z] at k) q
      rcases a with r|⟨_,r|r⟩
      · omega
      · norm_num [k,r]
      · norm_num [k,r]
    simp [k]
  have m := sum_congr (s₁:=univ) rfl (fun s _ => eq s)
  rw [sum_boole,show univ.filter (· ∈ H) = H by ext; simp,sum_sub_distrib,← mul_sum,
    fourthSum h e d n b,pf,w0] at m
  unfold count at lt
  have small : H.card ≤ 9 := by omega
  have parity (s : Finset ι) (l : 2 ≤ s.card) (u : s.card ≤ 3) :
      (2:ℤ) ∣ ((H.filter (s ⊆ ·)).card : ℤ) + w s := by
    have each (t : Finset ι) (_ : t ∈ (univ : Finset (Finset ι))) :
        (2:ℤ) ∣ (if s ⊆ t then w t else 0) -
          ((if t ∈ H ∧ s ⊆ t then 1 else 0) + if t = s then w s else 0) := by
      simp only [mem]
      by_cases st : s ⊆ t
      · by_cases same : t = s
        · subst t; simp [show s.card ≠ 4 by omega]
        by_cases z : w t = 0
        · simp [z,same]
        have a := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨st,Ne.symm same⟩)
        rcases shape t (by intro r; simp [r] at a) z with r|⟨k,r|r⟩
        · omega
        · norm_num [same,st,k,r]
        · norm_num [same,st,k,r]
      · have ne : t ≠ s := by rintro rfl; exact st (Subset.refl _)
        simp [st,ne]
    have a := dvd_sum each
    rw [sum_sub_distrib,sum_add_distrib,sum_boole,sum_ite_eq',ite_eq_left (mem_univ s),
      show univ.filter (fun t => t ∈ H ∧ s ⊆ t) = H.filter (s ⊆ ·) by ext; simp] at a
    have := incidence e s l u
    omega
  refine noNine (H:=H) (fun s hs => ((mem s).mp hs).1) ?_ ?_ n small
  · intro s hs j hj
    have z := card_erase_of_mem hj
    rw [((mem s).mp hs).1] at z
    have a := parity (s.erase j) (by omega) (by omega)
    have zero : w (s.erase j) = 0 := by
      by_contra ne
      have := shape _ (by intro r; simp [r] at z) ne
      omega
    by_contra! no
    have only : H.filter (s.erase j ⊆ ·) = {s} := by
      ext t
      simp only [mem_filter,mem_singleton]
      exact ⟨fun h => by by_contra ne; exact no t h.1 ne h.2,
        by rintro rfl; exact ⟨hs,erase_subset _ _⟩⟩
    rw [only,card_singleton,zero] at a
    norm_num at a
  · intro i
    by_contra! miss
    apply lowerLevel h e n i
    intro s hi ne
    rcases shape s (by rintro rfl; simp at hi) ne with ⟨k,r⟩|r
    · have v := parity s (by omega) (by omega)
      have empty : H.filter (s ⊆ ·) = ∅ := by
        apply filter_eq_empty_iff.mpr
        exact fun t ht sub => miss t ht (sub hi)
      rw [empty,card_empty,r] at v
      norm_num at v
    · exact r.1

#print axioms improved
end FourBias
