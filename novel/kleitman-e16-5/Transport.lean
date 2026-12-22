/- Copyright (c) 2026 Svyable. Released under Apache-2.0. -/
import Relabel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KleitmanLocalStability

theorem disj_subset_left {a b c : Nat} (hs : a &&& b = a)
    (hd : Disj b c) : Disj a c := by
  change a &&& c = 0
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun m => Nat.testBit m i) hs
  have e' := congrArg (fun m => Nat.testBit m i) hd
  simp only [Nat.testBit_and, Nat.zero_testBit] at e e' ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;> simp_all

theorem disj_ne_right {a b : Nat} (h : Disj a b) (hb : b ≠ 0) : a ≠ b := by
  intro he
  subst a
  unfold Disj at h
  rw [Nat.and_self] at h
  exact hb h

theorem wt_pos_ne_zero {a : Nat} (h : 4 ≤ wt a) : a ≠ 0 := by
  intro he
  subst a
  have : wt 0 = 0 := by decide
  omega

theorem row_lift (f : Nat → Nat) (b b0 : Nat) (r : List Nat)
    (hf : ∀ i < 16, f i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j)
    (hf3 : ∀ i < 16, (f i < 3) ↔ (i < 3))
    (hb : b &&& liftMask f b0 = b)
    (h : rowGood b0 r = true)
    (hw : ∀ m ∈ r, m < 65536 ∧ 4 ≤ wt m) :
    rowGood b (r.map (liftMask f)) = true := by
  cases r with
  | nil => simp [rowGood] at h
  | cons u t =>
    cases t with
    | nil => simp [rowGood] at h
    | cons v t =>
      cases t with
      | nil => simp [rowGood] at h
      | cons w t =>
        cases t with
        | nil => simp [rowGood] at h
        | cons z t =>
          cases t with
          | cons x xs => simp [rowGood] at h
          | nil =>
            simp only [rowGood, decide_eq_true_eq] at h
            rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_,_,_,_,h15,h16,h17,h18,h19,h20⟩
            have uok := hw u (by simp)
            have vok := hw v (by simp)
            have wok := hw w (by simp)
            have zok := hw z (by simp)
            have hu : Disj b (liftMask f u) := disj_subset_left hb (lift_disj f hinj h1)
            have hv : Disj b (liftMask f v) := disj_subset_left hb (lift_disj f hinj h2)
            have hw' : Disj b (liftMask f w) := disj_subset_left hb (lift_disj f hinj h3)
            have hz : Disj b (liftMask f z) := disj_subset_left hb (lift_disj f hinj h4)
            have ne : ∀ m ∈ [u,v,w,z], liftMask f m ≠ 0 := by
              intro m hm
              apply wt_pos_ne_zero
              rw [wt_lift f m hf hinj hf3]
              exact (hw m hm).2
            simp only [List.map_cons,List.map_nil,rowGood,decide_eq_true_eq]
            exact ⟨hu,hv,hw',hz,lift_disj f hinj h5,lift_disj f hinj h6,
              lift_disj f hinj h7,lift_disj f hinj h8,lift_disj f hinj h9,lift_disj f hinj h10,
              disj_ne_right hu (ne u (by simp)),disj_ne_right hv (ne v (by simp)),
              disj_ne_right hw' (ne w (by simp)),disj_ne_right hz (ne z (by simp)),
              fun he => h15 (lift_inj f u v uok.1 vok.1 hinj he),
              fun he => h16 (lift_inj f u w uok.1 wok.1 hinj he),
              fun he => h17 (lift_inj f u z uok.1 zok.1 hinj he),
              fun he => h18 (lift_inj f v w vok.1 wok.1 hinj he),
              fun he => h19 (lift_inj f v z vok.1 zok.1 hinj he),
              fun he => h20 (lift_inj f w z wok.1 zok.1 hinj he)⟩

theorem transport_bound (F : List Nat) (b b0 : Nat) (hb : b ∈ F) (hno : No5 F)
    (rs : List (List Nat)) (hflat : rs.flatten.Nodup)
    (hgood : rs.all (rowGood b0) = true)
    (hweights : rs.flatten.all (fun m => decide (m < 65536 ∧ 4 ≤ wt m)) = true)
    (f : Nat → Nat)
    (hf : ∀ i < 16, f i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j)
    (hf3 : ∀ i < 16, (f i < 3) ↔ (i < 3))
    (hsub : b &&& liftMask f b0 = b) :
    rs.length ≤ (P.filter (fun m => decide (m ∉ F))).length := by
  let L := rs.map (List.map (liftMask f))
  have hw : ∀ m ∈ rs.flatten, m < 65536 ∧ 4 ≤ wt m :=
    fun m hm => of_decide_eq_true ((List.all_eq_true).mp hweights m hm)
  have hLflat : L.flatten = rs.flatten.map (liftMask f) := (List.map_flatten).symm
  have hLnd : L.flatten.Nodup := by
    rw [hLflat]
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    have h1 := (hw _ (List.getElem_mem hi)).1
    have h2 := (hw _ (List.getElem_mem hj)).1
    exact (List.pairwise_iff_getElem.mp hflat i j hi hj hij)
      (lift_inj f _ _ h1 h2 hinj he)
  have hLgood : L.all (rowGood b) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hr
    rw [← he]
    exact row_lift f b b0 q hf hinj hf3 hsub
      ((List.all_eq_true).mp hgood q hq)
      (fun m hm => hw m (List.mem_flatten.mpr ⟨q,hq,hm⟩))
  have hLwt : L.flatten.all (fun m => decide (m < 65536 ∧ 4 ≤ wt m)) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    rw [hLflat] at hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    rw [← he,decide_eq_true_eq,wt_lift f x hf hinj hf3]
    exact ⟨lift_lt f x hf,(hw x hx).2⟩
  have h := packet_bound F b hb hno L hLnd hLgood hLwt
  simpa [L] using h

theorem ordinary_transport (F : List Nat) (b : Nat) (hb : b ∈ F) (hno : No5 F)
    (f : Nat → Nat)
    (hf : ∀ i < 16, f i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j)
    (hf3 : ∀ i < 16, (f i < 3) ↔ (i < 3))
    (hsub : b &&& liftMask f 56 = b) :
    47 ≤ (P.filter (fun m => decide (m ∉ F))).length :=
  transport_bound F b 56 hb hno rowsA (by decide) (by decide) (by decide) f hf hinj hf3 hsub

theorem heavy_transport (F : List Nat) (b : Nat) (hb : b ∈ F) (hno : No5 F)
    (f : Nat → Nat)
    (hf : ∀ i < 16, f i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j)
    (hf3 : ∀ i < 16, (f i < 3) ↔ (i < 3))
    (hsub : b &&& liftMask f 9 = b) :
    67 ≤ (P.filter (fun m => decide (m ∉ F))).length :=
  transport_bound F b 9 hb hno rowsB (by decide) (by decide) (by decide) f hf hinj hf3 hsub

#print axioms ordinary_transport
#print axioms heavy_transport
end KleitmanLocalStability

