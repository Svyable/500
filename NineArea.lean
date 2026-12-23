module
public import NineThreshold
@[expose] public section
namespace NinePiles
open Finset

/-- The five-object form of Erdős–Szekeres for two transitive orders. -/
theorem three_chain {ι : Type} [Fintype ι] {R T : ι → ι → Prop}
    (hcard : 4 < Fintype.card ι)
    (o : Piles.OrderData R) (p : Piles.OrderData T)
    (covers : ∀ i j, i ≠ j → R i j ∨ R j i ∨ T i j ∨ T j i) :
    ∃ u : Finset ι, 3 ≤ u.card ∧ (Piles.Chain R u ∨ Piles.Chain T u) := by
  classical
  by_contra! bad
  obtain ⟨a,_,ha,ga⟩ := Piles.positions o (fun _ => (1:ℕ)) 2
    (fun u hu => by simpa using (show u.card ≤ 2 by by_contra! hh; exact (bad u hh).1 hu))
  obtain ⟨b,_,hb,gb⟩ := Piles.positions p (fun _ => (1:ℕ)) 2
    (fun u hu => by simpa using (show u.card ≤ 2 by by_contra! hh; exact (bad u hh).2 hu))
  let f : ι → Fin 2 × Fin 2 := fun i => (⟨a i,ha i⟩,⟨b i,hb i⟩)
  have hinj : Function.Injective f := by
    intro i j he
    have h1 : a i = a j := congrArg (fun z : Fin 2 × Fin 2 => z.1.val) he
    have h2 : b i = b j := congrArg (fun z : Fin 2 × Fin 2 => z.2.val) he
    by_contra ne
    rcases covers i j ne with h|h|h|h
    · have := ga _ _ h; omega
    · have := ga _ _ h; omega
    · have := gb _ _ h; omega
    · have := gb _ _ h; omega
  have hc := Fintype.card_le_of_injective f hinj
  norm_num at hc
  omega

theorem three_in_five (x : Fin 9 → ℤ) (v : Finset (Fin 9)) (hv : v.card = 5) :
    ∃ u ⊆ v, u.card = 3 ∧ (Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u) := by
  classical
  let R : v → v → Prop := fun i j => Piles.up (k := 3) x i j
  let T : v → v → Prop := fun i j => Piles.down (k := 3) x i j
  have o : Piles.OrderData R := ⟨fun i => (Piles.ups (k := 3) x).irr i,fun h g => (Piles.ups (k := 3) x).tr h g⟩
  have p : Piles.OrderData T := ⟨fun i => (Piles.downs (k := 3) x).irr i,fun h g => (Piles.downs (k := 3) x).tr h g⟩
  obtain ⟨w,hw,hc⟩ := three_chain (ι := ↥v) (R := R) (T := T)
    (by simp [hv]) o p (fun i j h => Piles.covers (k := 3) x i j (fun e => h (Subtype.ext e)))
  obtain ⟨z,hz,hzcard⟩ := exists_subset_card_eq hw
  let u := z.map ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨u,?_,by simpa [u] using hzcard,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact i.property
  · rcases hc with hc | hc
    · left
      intro a ha b hb hab
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hc i (hz hi) j (hz hj) (fun e => hab (congrArg Subtype.val e))
    · right
      intro a ha b hb hab
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hc i (hz hi) j (hz hj) (fun e => hab (congrArg Subtype.val e))

/-- A 4+3+2 disjoint partition and the area bound force a rational cap
bound. This is deliberately independent of the LP search. -/
theorem area_ratio_arithmetic (S a b c A B C : ℤ)
    (hs : 0 ≤ S) (ha : a ≤ S) (hb : b ≤ S)
    (hA : a^2 ≤ 4*A) (hB : b^2 ≤ 3*B) (hC : c^2 ≤ 2*C)
    (harea : A+B+C ≤ S^2) : 10000*(a+b+c) ≤ 29129*S := by
  by_contra! bad
  let x := S-a
  let y := S-b
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hc : 9129*S + 10000*x + 10000*y < 10000*c := by dsimp [x,y]; omega
  have hc0 : 0 ≤ 9129*S+10000*x+10000*y := by omega
  have hc' := pow_lt_pow_left₀ hc hc0 (by decide : 2 ≠ 0)
  have h1 := mul_nonneg hs hx
  have h2 := mul_nonneg hs hy
  have h3 := mul_nonneg hx hy
  have h4 := sq_nonneg x
  have h5 := sq_nonneg y
  have h6 := sq_nonneg S
  dsimp [x,y] at *
  nlinarith only [hc', hA,hB,hC,harea,h1,h2,h3,h4,h5,h6, bad]

theorem long_area_ratio (x : Fin 9 → ℤ) (hx : ∀ i, 0 ≤ x i)
    (S : ℤ) (cap : Piles.Cap (k := 3) x S) (u : Finset (Fin 9))
    (hu : Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u)
    (hu4 : 4 ≤ u.card) :
    10000*(∑ i, x i) ≤ 29129*S := by
  classical
  obtain ⟨a,ha,ha4⟩ := exists_subset_card_eq hu4
  let v := aᶜ
  have hv : v.card = 5 := by simp [v,card_compl,ha4]
  obtain ⟨b,hb,hb3,hbc⟩ := three_in_five x v hv
  let c := v \ b
  have hc2 : c.card = 2 := by simp [c, card_sdiff_of_subset hb, hv, hb3]
  have hsplit (g : Fin 9 → ℤ) : (∑ i ∈ a, g i) + (∑ i ∈ b, g i) + ∑ i ∈ c, g i = ∑ i, g i := by
    have h1 : Disjoint b c := by
      apply disjoint_left.mpr
      intro i hi hj
      exact (mem_sdiff.mp hj).2 hi
    have h2 : b ∪ c = v := union_sdiff_of_subset hb
    have h3 : Disjoint a v := disjoint_compl_right
    rw [add_assoc, ← sum_union h1, h2, ← sum_union h3, show a ∪ v = univ by simp [v]]
  have hcapA := cap a (hu.imp (fun h => h.sub ha) (fun h => h.sub ha))
  have hcapB := cap b hbc
  have area : ∑ i, x i^2 ≤ S^2 := by
    have hs : 0 ≤ S := by simpa using cap ∅ (Or.inl (by simp [Piles.Chain]))
    have h := Piles.area (Piles.ups (k := 3) x) (Piles.downs (k := 3) x) (Piles.covers (k := 3) x) (fun i => (x i:ℝ)) (S:ℝ)
      (fun i => by exact_mod_cast hx i) (by exact_mod_cast hs)
      (fun z hz => by exact_mod_cast cap z (.inl hz))
      (fun z hz => by exact_mod_cast cap z (.inr hz))
    exact_mod_cast h
  rw [← hsplit x]
  exact area_ratio_arithmetic S _ _ _ _ _ _
    (by simpa using cap ∅ (Or.inl (by simp [Piles.Chain]))) hcapA hcapB
    (by simpa [ha4] using sq_sum_le_card_mul_sum_sq (s := a) (f := x))
    (by simpa [hb3] using sq_sum_le_card_mul_sum_sq (s := b) (f := x))
    (by simpa [hc2] using sq_sum_le_card_mul_sum_sq (s := c) (f := x))
    (by rw [hsplit]; exact area)

theorem exact37 (B : ℤ) (r : ℕ) (hb : 37 ≤ B) (hr : r < 9) :
    IsLeast (payout (9*B+r)) (predicted (9*B+r)) := by
  refine ⟨attain_prediction B r (by omega) hr,?_⟩
  rintro S ⟨x,hx,hm,hcap⟩
  let s : ℕ := if r = 0 then 0 else if r = 1 then 1 else if r ≤ 4 then 2 else 3
  have hs : s ≤ 3 := by unfold s; split_ifs <;> omega
  have hleast (t : ℕ) (ht : t < s) : t*t < r := by
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl|rfl|rfl <;> unfold s at ht <;> split_ifs at ht <;> omega
  have he : predicted (9*B+r) = (↑(3:ℕ):ℤ)*B+Piles.tri 3+s := by
    rw [Piles.tri_eq]
    unfold predicted s
    have hdiv : (9*B+(r:ℤ))/9 = B := by omega
    have hmod : (9*B+(r:ℤ))%9 = r := by omega
    rw [hdiv,hmod]
    split_ifs <;> omega
  rw [he]
  by_contra! bad
  have hsmall : ∀ u, Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u → u.card ≤ 3 := by
    intro u hu
    by_contra! hbig
    have hratio := long_area_ratio x hx S hcap u hu (by omega)
    rw [hm] at hratio
    have ht : Piles.tri 3 = 3 := by decide
    rw [ht] at bad
    unfold s at bad
    split_ifs at bad <;> omega
  exact (not_le_of_gt bad) (Piles.grid_bound (k := 3) (by decide) hx (by simpa using hm) hcap hsmall hs hleast)

theorem exact_from333 (N : ℤ) (hn : 333 ≤ N) :
    IsLeast (payout N) (predicted N) := by
  let B := N / 9
  let r := (N % 9).toNat
  have hb : 37 ≤ B := by dsimp [B]; omega
  have hr : r < 9 := by dsimp [r]; omega
  have he : 9*B+(r:ℤ) = N := by dsimp [B,r]; omega
  simpa only [he] using exact37 B r hb hr

#print axioms exact_from333
#print axioms exact37
#print axioms three_chain
#print axioms long_area_ratio
end NinePiles
