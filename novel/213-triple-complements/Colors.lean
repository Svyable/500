import General
open Finset
namespace Atlas213

private def color {m : ℕ} (hm : 0 < m) (e : Finset (Fin m)) : Fin m :=
  ⟨(∑ i ∈ e, i.val) % m, Nat.mod_lt _ hm⟩

private theorem recover {m k : ℕ} {e t : Finset (Fin m)} (ht : t.card = k+1)
    (he : e ∈ t.powersetCard k) :
    ∃ i : Fin m, i ∉ e ∧ insert i e = t := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (t \ e).card = 1 by
    rw [card_sdiff_of_subset sub,ht,sz]; omega)
  have h : i ∈ t \ e := by rw [hi]; simp
  exact ⟨i,(mem_sdiff.mp h).2,by rw [← singleton_union,← hi,sdiff_union_of_subset sub]⟩

private theorem distinct {m k : ℕ} (hm : 0 < m) {t : Finset (Fin m)} (ht : t.card = k+1)
    {e f : Finset (Fin m)} (he : e ∈ t.powersetCard k) (hf : f ∈ t.powersetCard k)
    (eq : color hm e = color hm f) : e = f := by
  obtain ⟨i,ie,it⟩ := recover ht he
  obtain ⟨j,jf,jt⟩ := recover ht hf
  let S := fun u : Finset (Fin m) => ∑ x ∈ u, x.val
  have a : S t = i.val + S e := by rw [← it]; unfold S; rw [sum_insert ie]
  have b : S t = j.val + S f := by rw [← jt]; unfold S; rw [sum_insert jf]
  have h : S e % m = S f % m := congrArg Fin.val eq
  have p : (i.val + S f) % m = (j.val + S f) % m := by
    rw [← Nat.add_mod_mod,h.symm,Nat.add_mod_mod,← a,b]
  rw [← Nat.add_mod_mod i.val (S f) m,← Nat.add_mod_mod j.val (S f) m] at p
  have q := congrArg (fun x => (x + (m - S f % m)) % m) p
  dsimp only at q
  rw [Nat.mod_add_mod,Nat.mod_add_mod] at q
  have z : i = j := by
    apply Fin.ext
    have l := Nat.mod_lt (S f) hm
    rw [Nat.add_assoc,Nat.add_assoc j.val,Nat.add_sub_of_le l.le,
      Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at q
    exact q
  subst j
  calc
    e = t.erase i := by rw [← it,erase_insert ie]
    _ = f := by rw [← jt,erase_insert jf]

/-- Repeat a large modular color class r times. A (k+1)-set sees at most one member. -/
theorem modularRamp {m n k w : ℕ} (hk : k+1 < m)
    (hw : m*(w-1) < m.choose k)
    (a r : ℤ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hn : a*m.choose k + r*w ≤ n)
    (hl : (n:ℤ) ≤ (((k:ℤ)+1)*a+r)*m.choose (k+1))
    (start : (((k:ℤ)+1)*a+r)*m.choose (k+1) <
      ((m:ℤ)-(k+1))*(a*m.choose k + r*w+1)+n) :
    Exact m n k (((k:ℤ)+1)*a+r)
      (((m:ℤ)-(k+1))*n + ((((k:ℤ)+1)*a+r)*m.choose (k+1)-n)/((m:ℤ)-(k+1))) := by
  have hm : 0 < m := by omega
  let s := (univ : Finset (Fin m))
  let T := s.powersetCard k
  let C := fun i => T.filter (fun e => color hm e = i)
  have total : ∑ i ∈ s, (C i).card = m.choose k := by
    calc
      _ = ∑ i ∈ s, ∑ e ∈ T, if color hm e = i then 1 else 0 := by
        simp [C]
      _ = _ := by rw [sum_comm]; simp [T,s]
  have ex : ∃ i, w ≤ (C i).card := by
    by_contra! h
    have u := sum_le_sum (s := s) (fun i _ => show (C i).card ≤ w-1 by have := h i; omega)
    rw [total,sum_const,smul_eq_mul,show s.card = m from card_fin _] at u
    omega
  obtain ⟨i,hi⟩ := ex
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq hi
  let W := fun e => a + if e ∈ D then r else 0
  have mass (t : Finset (Fin m)) :
      level t k W = level t k (fun _ => a) + (((t.powersetCard k).filter (· ∈ D)).card:ℤ)*r := by
    unfold level W
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  refine ramp hk _ _ W ?_ ?_ ?_ hn hl start
  · intro e _
    unfold W
    split <;> omega
  · intro t ht
    have h := (mem_powersetCard.mp ht).2
    have one : ((t.powersetCard k).filter (· ∈ D)).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨et,ed⟩ := mem_filter.mp he
      obtain ⟨ft,fd⟩ := mem_filter.mp hf
      exact distinct hm h et ft ((mem_filter.mp (sub ed)).2.trans (mem_filter.mp (sub fd)).2.symm)
    rw [mass,uniformCap a t h]
    exact add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr one) hr)
  · have eq : T.filter (· ∈ D) = D := by
      ext e
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨(mem_filter.mp (sub h)).1,h⟩⟩
    change level s k W = _
    rw [mass,eq,sz]
    unfold level
    rw [sum_const,nsmul_eq_mul,card_powersetCard,show s.card = m from card_fin _]
    ring

/-- First point of the certified modular range for a forbidden six by six. -/
theorem six_by_six : Exact 10 253 3 5 1650 := by
  exact modularRamp (m := 10) (n := 253) (k := 3) (w := 12) (by decide)
    (by decide) 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms six_by_six
#print axioms modularRamp
end Atlas213
