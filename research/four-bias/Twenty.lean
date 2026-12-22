import Rows
import Eleven
import Blocks

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}

set_option maxHeartbeats 1600000

/-- On nine fully sensitive coordinates, at least twenty quartic terms survive. -/
theorem twenty (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9) :
    20 ≤ count f := by
  have prev := improved h p n
  by_contra! lt
  have cnt : count f = 19 := by omega
  obtain ⟨w,d,e⟩ := spectrum p
  have b := (nine h p n).1
  obtain ⟨pf,w0,sl,odd⟩ := nineteenSpectrum h e d n b cnt
  have nn (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) := (zeroShape d n s).1
  have shape (s : Finset ι) (u : s ≠ ∅) (v : w s ≠ 0) :
      s.card = 2 ∨ s.card = 4 ∧ (w s = 1 ∨ w s = 2) := by
    have low := card_pos.mpr (nonempty_iff_ne_empty.mpr u)
    have high : s.card ≤ 4 := by by_contra! k; exact v (d s k)
    have ev : ¬(s.card = 1 ∨ s.card = 3) := fun k => v (odd s k)
    by_cases k : s.card = 2
    · exact .inl k
    have k4 : s.card = 4 := by omega
    have t := topCap pf s k4
    rw [top_eq e d s k4] at t
    have r := single_le_sum nn (mem_univ s)
    rw [sl] at r
    norm_num [slack,K,eps,u,v,k4,n] at r
    refine .inr ⟨k4,?_⟩
    by_contra! no
    have : w s ≤ -1 := by omega
    nlinarith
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
  unfold count at cnt
  have small : H.card = 11 := by omega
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
  have cyc : Cycle4 H := by
    refine ⟨fun s hs => ((mem s).mp hs).1,?_⟩
    intro s k
    have v := parity s (by omega) (by omega)
    rw [odd s (.inr k),add_zero] at v
    exact Int.natCast_dvd_natCast.mp v
  refine noEleven cyc small n ?_ ?_
  · intro i
    by_contra! miss
    have pt (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
        -2 * row w i 2 s ≤ slack w s := by
      unfold row
      split
      · rename_i k
        have v := parity s (by omega) (by omega)
        have empty : H.filter (s ⊆ ·) = ∅ := by
          apply filter_eq_empty_iff.mpr
          exact fun t ht sub => miss t ht (sub k.1)
        rw [empty,card_empty] at v
        have ne : s ≠ ∅ := by intro z; simp [z] at k
        norm_num [slack,K,eps,k.2,n,ne]
        rcases le_or_gt 0 (w s) with a|a
        · nlinarith
        · have : w s ≤ -2 := by omega
          nlinarith
      · simpa only [mul_zero] using nn s (mem_univ s)
    have z := sum_le_sum pt
    rw [← mul_sum,(rowSums h e d n pf odd i).1,sl] at z
    omega
  · intro i
    have pt (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
        (2:ℤ) ∣ (if s ∈ star H i then (1:ℤ) else 0) + row w i 4 s := by
      simp only [star,mem_filter,mem,row]
      by_cases k : s.card = 4
      · by_cases v : w s = 0
        · simp [v]
        have a := shape s (by intro r; simp [r] at k) v
        rcases a with r|⟨_,r|r⟩
        · omega
        · by_cases hi : i ∈ s <;> norm_num [hi,k,r]
        · by_cases hi : i ∈ s <;> norm_num [hi,k,r]
      simp [k]
    have z := dvd_sum pt
    rw [sum_add_distrib,sum_boole,show univ.filter (· ∈ star H i) = star H i by ext; simp,
       (rowSums h e d n pf odd i).2] at z
    omega

theorem blockTwenty {κ : Type} [Fintype κ] [DecidableEq κ]
    {B : κ → Finset ι} {x : Finset ι} (p : Degree 4 f) (h : Separate B)
    (u : ∀ i, f (symmDiff x (B i)) ≠ f x) (n : Fintype.card κ = 9) :
    20 ≤ count (changes f x B) :=
  twenty (blockFull u) (blockDegree p x h) n

#print axioms twenty
#print axioms blockTwenty
end FourBias
