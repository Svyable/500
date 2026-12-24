/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import PathBudget
open Finset Erdos539Small Erdos539Eight
namespace Erdos539Stack
noncomputable section
open Classical

/-- A sharp-form structural invoice for odd zero-bucket budgets in a
thin projection: when every positive gap has only one full shadow,
there are at most 2c large fibres of size c+1; one exceptional larger
fibre precludes all the other large ones. -/
theorem odd_thin_projection_bound {ι : Type*} (F : Finset (V ι))
    (i : ι) (c : ℕ) (hc : 1≤c)
    (hb : (fiber (shadow F) i 0).card=2*c+1)
    (hr : 2≤(F.image (fun x=>x i)).card)
    (huniq : ∀ a∈F.image (fun x=>x i), ∀ t∈F.image (fun x=>x i),
      t<a→(fiber (shadow F) i (a-t)).card=1) :
    F.card≤c*(F.image (fun x=>x i)).card+2*c := by
  let L := F.image (fun x=>x i)
  have hr' : 2≤L.card := hr
  let s (a : ℤ) := (fiber F i a).card
  have hpos (a : ℤ) (ha : a∈L) : 1≤s a :=
    card_pos.mpr (level_nonempty F i ha)
  have hpair (a t : ℤ) (ha : a∈L) (ht : t∈L) (hne : a≠t) :
      s a+s t≤2*c+2 := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have h := cross_bound F i ht ha hlt
      rw [hb,huniq t ht a ha hlt,mul_one] at h
      change s t+s a-1≤_ at h
      omega
    · have h := cross_bound F i ha ht hlt
      rw [hb,huniq a ha t ht hlt,mul_one] at h
      change s a+s t-1≤_ at h
      omega
  have hsum : F.card=∑ a∈L,s a := card_eq_sum_card_image _ _
  by_cases hbig : ∃ a∈L,c+1<s a
  · obtain ⟨a,ha,hsa⟩ := hbig
    have hrem : (L.erase a).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem ha]
      omega
    obtain ⟨t,ht⟩ := hrem
    have htL := mem_of_mem_erase ht
    have hsa' := hpair a t ha htL (ne_of_mem_erase ht).symm
    have hst' := hpos t htL
    have hsmax : s a≤2*c+1 := by omega
    have hsmall : ∀ t∈L.erase a,s t≤c := by
      intro t ht
      have h := hpair a t ha (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm
      omega
    have hsumrem := sum_le_sum (s:=L.erase a) (f:=s) (g:=fun _=>c) hsmall
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem ha] at hsumrem
    have he := sum_erase_add L s ha
    rw [←hsum] at he
    have hmul : (L.card-1)*c+c=L.card*c := by
      calc
        (L.card-1)*c+c = (L.card-1)*c+1*c := by rw [one_mul]
        _ = L.card*c := by rw [←Nat.add_mul,show L.card-1+1=L.card by omega]
    change (∑ i∈L.erase a,s i)≤(L.card-1)*c at hsumrem
    change F.card≤c*L.card+2*c
    rw [Nat.mul_comm c L.card]
    omega
  · push Not at hbig
    let H := L.filter fun a=>c<s a
    have hH : H.card≤2*c := by
      by_cases he : H.Nonempty
      · obtain ⟨a,ha⟩ := he
        have hsize (a : ℤ) (ha : a∈H) :
            (fiber (shadow F) i 0).card<2*(fiber F i a).card := by
          have hh := (mem_filter.mp ha).2
          rw [hb]
          change 2*c+1<2*s a
          omega
        have ha2 : 2≤(fiber F i a).card := by
          have hh := (mem_filter.mp ha).2
          change 2≤s a
          omega
        have h := singleton_gap_large_fibers F i H (filter_subset _ _)
          (fun a ha t ht hlt=>huniq a (mem_filter.mp ha).1 t (mem_filter.mp ht).1 hlt)
          hsize ⟨a,ha,ha2⟩
        rw [hb] at h
        omega
      · have h := not_nonempty_iff_eq_empty.mp he
        simp [h]
    have hle : ∀ a∈L,s a≤c+(if a∈H then 1 else 0) := by
      intro a ha
      have hh := hbig a ha
      by_cases he : a∈H
      · simp [he,hh]
      · have hn : ¬c<s a := by
          intro h
          exact he (mem_filter.mpr ⟨ha,h⟩)
        simp [he,show s a≤c by omega]
    have hs := sum_le_sum (s:=L) (f:=s) hle
    rw [←hsum,sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter] at hs
    have he : L.filter (fun a=>a∈H)=H := by
      ext a
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨(mem_filter.mp h).1,h⟩⟩
    rw [he,sum_const,nsmul_eq_mul,mul_one] at hs
    change F.card≤L.card*c+H.card at hs
    change F.card≤c*L.card+2*c
    rw [Nat.mul_comm c L.card]
    omega

#print axioms odd_thin_projection_bound
end
end Erdos539Stack
