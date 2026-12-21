namespace ProofAtlas500.PropertyB.Antipodal

/-!
# Antipodal (Möbius reflection) optimality of the 16-edge U–V block

Pure core Lean 4 (no Mathlib) optimality theorems extending
`novel/property-b-m5/PropertyB5.lean` (PR #235):

On `Fin 10` with five pairs `u i = i`, `v i = i + 5`:
- An **antipodal colouring** `antipodal g` sets `f (u i) = g i` and
  `f (v i) = !(g i)`. Every antipodal colouring respects *all* flags
  `(r, b)`, including both all-red (`r = 31`) and all-blue (`b = 31`).
- An edge `e : List (Fin 10)` is **transverse** if for every pair `i : Fin 5`,
  `e` contains at least one of `u i`, `v i` (for a 5-edge, equivalently
  *exactly* one from each pair).

Main theorems (no admitted steps, no compiled evaluation, standard axioms only):
1. `antipodal_hits_le_two`: every 5-edge `e` makes at most 2 of the 32
   antipodal colourings monochromatic (`0` if `e` contains any full pair
   `{u i, v i}`, and at most `2` otherwise).
2. `uv_block_min_16`: **any** 5-uniform hypergraph `B` on `Fin 10` (even
   non-transverse!) that forces a monochromatic edge on all 32 antipodal
   colourings satisfies `16 ≤ B.length`.
3. `transverse_shape_optimal`: **any** transverse 5-uniform hypergraph `B`
   on `Fin 10` (of *any* size!) that forces a monochromatic edge under flags
   `(R, B)` must satisfy `ShapePred R B` — the exact three-shape rule from
   `PropertyB5.lean`'s `forcesMono_iff` cannot be weakened by any transverse
   block.
-/

def u (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩
def v (i : Fin 5) : Fin 10 := ⟨i.val + 5, by omega⟩

/-- A hyperedge is monochromatic under `f`. -/
def IsMono (f : Fin 10 → Bool) (e : List (Fin 10)) : Prop :=
  ∃ b : Bool, ∀ x ∈ e, f x = b

/-- The antipodal (Möbius reflection) colouring induced by `g : Fin 5 → Bool`. -/
def antipodal (g : Fin 5 → Bool) : Fin 10 → Bool :=
  fun x => if h : x.val < 5 then g ⟨x.val, h⟩ else !(g ⟨x.val - 5, by omega⟩)

theorem antipodal_u (g : Fin 5 → Bool) (i : Fin 5) :
    antipodal g (u i) = g i := by
  simp [antipodal, u, i.isLt]

theorem antipodal_v (g : Fin 5 → Bool) (i : Fin 5) :
    antipodal g (v i) = !(g i) := by
  have h1 : ¬ (i.val + 5 < 5) := by omega
  have h2 : (i.val + 5) - 5 = i.val := by omega
  simp only [antipodal, v, h1, ↓reduceDIte, h2]

/-- Bitmask encoding of `g : Fin 5 → Bool` as `k : Fin 32`. -/
def maskOfFin5 (k : Fin 32) : Fin 5 → Bool :=
  fun i => k.val.testBit i.val

/-- Number of antipodal colourings `k : Fin 32` on which edge `e` is monochromatic. -/
def antipodalHitCount (e : List (Fin 10)) : Nat :=
  ((List.finRange 32).filter fun k =>
    let f := antipodal (maskOfFin5 k)
    (e.all fun x => f x) || (e.all fun x => !f x)).length

theorem isMono_iff_all_bool (f : Fin 10 → Bool) (e : List (Fin 10)) :
    IsMono f e ↔ ((e.all fun x => f x) || (e.all fun x => !f x)) = true := by
  simp only [IsMono, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- If `e` contains both vertices of a pair `{u i, v i}`, no antipodal colouring
is monochromatic on `e`. -/
theorem not_mono_antipodal_of_full_pair {e : List (Fin 10)} {i : Fin 5}
    (hu : u i ∈ e) (hv : v i ∈ e) (g : Fin 5 → Bool) :
    ¬ IsMono (antipodal g) e := by
  rintro ⟨b, hb⟩
  have h1 := hb (u i) hu
  have h2 := hb (v i) hv
  rw [antipodal_u] at h1
  rw [antipodal_v] at h2
  rw [h1] at h2
  cases b <;> cases h2

/-- If `e` covers every pair `i : Fin 5` (i.e. contains `u i` or `v i`), then
at most two antipodal colourings `k : Fin 32` are monochromatic on `e`
(namely the one uniquely determined by `b = true` and its complement `b = false`). -/
theorem antipodal_mono_eq_of_cover {e : List (Fin 10)}
    (hcov : ∀ i : Fin 5, u i ∈ e ∨ v i ∈ e)
    (g1 g2 : Fin 5 → Bool) (b : Bool)
    (h1 : ∀ x ∈ e, antipodal g1 x = b)
    (h2 : ∀ x ∈ e, antipodal g2 x = b) :
    g1 = g2 := by
  funext i
  rcases hcov i with hu | hv
  · have a1 := h1 (u i) hu
    have a2 := h2 (u i) hu
    rw [antipodal_u] at a1 a2
    rw [a1, a2]
  · have a1 := h1 (v i) hv
    have a2 := h2 (v i) hv
    rw [antipodal_v] at a1 a2
    cases hg1 : g1 i <;> cases hg2 : g2 i <;> simp [hg1, hg2] at a1 a2
    · rfl
    · rw [a1] at a2; cases a2
    · rw [a1] at a2; cases a2
    · rfl

private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) (xs : List α)
    (hnd : xs.Nodup) (hinj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a b ha hb => hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have heq := hinj y x (List.mem_cons_of_mem _ hy) (List.mem_cons_self ..) hyeq
    exact hnd.1 (heq ▸ hy)

/-- Every 5-element duplicate-free edge `e` either contains a full pair
`{u i, v i}` or covers all five pairs. -/
theorem full_pair_or_cover {e : List (Fin 10)} (hlen : e.length = 5) (hnd : e.Nodup) :
    (∃ i : Fin 5, u i ∈ e ∧ v i ∈ e) ∨ (∀ i : Fin 5, u i ∈ e ∨ v i ∈ e) := by
  by_cases hpair : ∃ i : Fin 5, u i ∈ e ∧ v i ∈ e
  · exact Or.inl hpair
  · right
    have hno : ∀ i : Fin 5, ¬ (u i ∈ e ∧ v i ∈ e) := fun i hi => hpair ⟨i, hi⟩
    let pairOf (x : Fin 10) : Fin 5 :=
      if h : x.val < 5 then ⟨x.val, h⟩ else ⟨x.val - 5, by omega⟩
    have pairOf_inj_on : ∀ x y, x ∈ e → y ∈ e → pairOf x = pairOf y → x = y := by
      intro x y hx hy heq
      have hv : (pairOf x).val = (pairOf y).val := congrArg Fin.val heq
      by_cases cx : x.val < 5 <;> by_cases cy : y.val < 5 <;>
        simp only [pairOf, cx, cy, ↓reduceDIte] at hv
      · exact Fin.ext hv
      · exfalso
        have hxu : x = u ⟨x.val, cx⟩ := Fin.ext rfl
        have hyv : y = v ⟨x.val, cx⟩ := Fin.ext (by simp [v]; omega)
        exact hno ⟨x.val, cx⟩ ⟨hxu ▸ hx, hyv ▸ hy⟩
      · exfalso
        have hxv : x = v ⟨y.val, cy⟩ := Fin.ext (by simp [v]; omega)
        have hyu : y = u ⟨y.val, cy⟩ := Fin.ext rfl
        exact hno ⟨y.val, cy⟩ ⟨hyu ▸ hy, hxv ▸ hx⟩
      · exact Fin.ext (by omega)
    let ps : List (Fin 5) := e.map pairOf
    have hps_len : ps.length = 5 := by simp [ps, hlen]
    have hps_nd : ps.Nodup := nodup_map_of_inj_on pairOf e hnd pairOf_inj_on
    have hsurj : ∀ {k : Nat} (xs : List (Fin k)), xs.Nodup → xs.length = k → ∀ i : Fin k, i ∈ xs := by
      intro k
      induction k with
      | zero => intro _ _ _ i; exact Fin.elim0 i
      | succ k ih =>
        intro xs hnd_x hlen_x i
        cases xs with
        | nil => simp at hlen_x
        | cons x xs =>
          rw [List.nodup_cons] at hnd_x
          by_cases hix : i = x
          · exact hix ▸ List.mem_cons_self ..
          · right
            let drop (y : Fin (k + 1)) (h : y ≠ x) : Fin k :=
              if hy : y.val < x.val then ⟨y.val, by omega⟩
              else ⟨y.val - 1, by omega⟩
            have drop_inj : ∀ y1 y2 (h1 : y1 ≠ x) (h2 : y2 ≠ x), drop y1 h1 = drop y2 h2 → y1 = y2 := by
              intro y1 y2 h1 h2 heq
              have hv : (drop y1 h1).val = (drop y2 h2).val := congrArg Fin.val heq
              by_cases c1 : y1.val < x.val <;> by_cases c2 : y2.val < x.val <;>
                simp only [drop, c1, c2, ↓reduceDIte] at hv
              · exact Fin.ext hv
              · have : y2.val ≠ x.val := fun h => h2 (Fin.ext h)
                omega
              · have : y1.val ≠ x.val := fun h => h1 (Fin.ext h)
                omega
              · have h1v : y1.val ≠ x.val := fun h => h1 (Fin.ext h)
                have h2v : y2.val ≠ x.val := fun h => h2 (Fin.ext h)
                exact Fin.ext (by omega)
            let ys : List (Fin k) := xs.pmap drop (fun y hy => fun heq => hnd_x.1 (heq ▸ hy))
            have hys_len : ys.length = k := by
              have : ys.length = xs.length := List.length_pmap ..
              simp only [List.length_cons] at hlen_x
              omega
            have hys_nd : ys.Nodup := by
              have hsub : ∀ {zs : List (Fin (k + 1))} (hz : ∀ y ∈ zs, y ≠ x),
                  zs.Nodup → (zs.pmap drop hz).Nodup := by
                intro zs
                induction zs with
                | nil => intro _ _; simp
                | cons z zs ihz =>
                  intro hz hndz
                  rw [List.nodup_cons] at hndz
                  simp only [List.pmap_cons, List.nodup_cons]
                  refine ⟨?_, ihz (fun y hy => hz y (by simp [hy])) hndz.2⟩
                  intro hm
                  rw [List.mem_pmap] at hm
                  obtain ⟨y, hy, hyeq⟩ := hm
                  have heq := drop_inj y z (hz y (by simp [hy])) (hz z (by simp)) hyeq
                  exact hndz.1 (heq ▸ hy)
              exact hsub _ hnd_x.2
            have hmem := ih ys hys_nd hys_len (drop i hix)
            rw [List.mem_pmap] at hmem
            obtain ⟨y, hy, hyeq⟩ := hmem
            have : y = i := drop_inj y i (fun heq => hnd_x.1 (heq ▸ hy)) hix hyeq
            exact this ▸ hy
    intro i
    have hmem : i ∈ ps := hsurj ps hps_nd hps_len i
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    by_cases cx : x.val < 5
    · left
      have : x = u i := by
        have hv : (pairOf x).val = i.val := congrArg Fin.val hxeq
        simp only [pairOf, cx, ↓reduceDIte] at hv
        exact Fin.ext hv
      exact this ▸ hx
    · right
      have : x = v i := by
        have hv : (pairOf x).val = i.val := congrArg Fin.val hxeq
        simp only [pairOf, cx, ↓reduceDIte] at hv
        exact Fin.ext (by simp [v]; omega)
      exact this ▸ hx

private theorem nodup_filter_of_nodup {α : Type} (P : α → Bool) {xs : List α} (hnd : xs.Nodup) :
    (xs.filter P).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hP : P x
    · exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩

private theorem filter_length_le_two_of_pairwise {α : Type} {xs : List α} (hnd : xs.Nodup)
    (P : α → Bool) (hpair : ∀ a b c : α, a ∈ xs → b ∈ xs → c ∈ xs →
      P a = true → P b = true → P c = true → a = b ∨ a = c ∨ b = c) :
    (xs.filter P).length ≤ 2 := by
  have hsub_nd : (xs.filter P).Nodup := nodup_filter_of_nodup P hnd
  cases h : xs.filter P with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      cases rest' with
      | nil => simp
      | cons c tail =>
        have hm : ∀ x, x ∈ xs.filter P → x ∈ xs ∧ P x = true := fun x hx => List.mem_filter.mp hx
        rw [h] at hm hsub_nd
        obtain ⟨ha, hPa⟩ := hm a (by simp)
        obtain ⟨hb, hPb⟩ := hm b (by simp)
        obtain ⟨hc, hPc⟩ := hm c (by simp)
        rw [List.nodup_cons, List.nodup_cons] at hsub_nd
        rcases hpair a b c ha hb hc hPa hPb hPc with rfl | rfl | rfl
        · exact absurd (by simp) hsub_nd.1
        · exact absurd (by simp) hsub_nd.1
        · exact absurd (by simp) hsub_nd.2.1

theorem maskOfFin5_inj {k1 k2 : Fin 32} (h : maskOfFin5 k1 = maskOfFin5 k2) : k1 = k2 := by
  have hbit : ∀ i : Fin 5, k1.val.testBit i.val = k2.val.testBit i.val :=
    fun i => congrFun h i
  have hval : ∀ (a b : Nat), a < 32 → b < 32 →
      (∀ i : Fin 5, a.testBit i.val = b.testBit i.val) → a = b := by
    intro a b ha hb hts
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 5
    · exact hts ⟨i, hi⟩
    · have hpow : 32 ≤ 2 ^ i := by
        change 2 ^ 5 ≤ 2 ^ i
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : a < 2 ^ i := Nat.lt_of_lt_of_le ha hpow
      have h2 : b < 2 ^ i := Nat.lt_of_lt_of_le hb hpow
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  exact Fin.ext (hval k1.val k2.val k1.isLt k2.isLt hbit)

/-- **Every 5-edge on `Fin 10` hits at most 2 of the 32 antipodal colourings.** -/
theorem antipodal_hits_le_two {e : List (Fin 10)} (hlen : e.length = 5) (hnd : e.Nodup) :
    antipodalHitCount e ≤ 2 := by
  unfold antipodalHitCount
  rcases full_pair_or_cover hlen hnd with ⟨i, hu, hv⟩ | hcov
  · have hzero : (List.finRange 32).filter (fun k =>
        let f := antipodal (maskOfFin5 k)
        (e.all fun x => f x) || (e.all fun x => !f x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k _ htrue
      have hm := (isMono_iff_all_bool (antipodal (maskOfFin5 k)) e).mpr htrue
      exact not_mono_antipodal_of_full_pair hu hv (maskOfFin5 k) hm
    rw [hzero]
    simp
  · refine filter_length_le_two_of_pairwise (List.nodup_finRange 32) _ ?_
    intro a b c _ _ _ ha hb hc
    obtain ⟨ba, hba⟩ := (isMono_iff_all_bool (antipodal (maskOfFin5 a)) e).mpr ha
    obtain ⟨bb, hbb⟩ := (isMono_iff_all_bool (antipodal (maskOfFin5 b)) e).mpr hb
    obtain ⟨bc, hbc⟩ := (isMono_iff_all_bool (antipodal (maskOfFin5 c)) e).mpr hc
    cases ba <;> cases bb <;> cases bc
    · exact Or.inl (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ false hba hbb))
    · exact Or.inl (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ false hba hbb))
    · exact Or.inr (Or.inl (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ false hba hbc)))
    · exact Or.inr (Or.inr (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ true hbb hbc)))
    · exact Or.inr (Or.inr (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ false hbb hbc)))
    · exact Or.inr (Or.inl (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ true hba hbc)))
    · exact Or.inl (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ true hba hbb))
    · exact Or.inl (maskOfFin5_inj (antipodal_mono_eq_of_cover hcov _ _ true hba hbb))

private theorem sum_le_two_mul_length (B : List (List (Fin 10))) (f : List (Fin 10) → Nat)
    (h : ∀ e ∈ B, f e ≤ 2) : (B.map f).sum ≤ 2 * B.length := by
  induction B with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have he := h e (List.mem_cons_self ..)
    have hes := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- **Minimum U–V block size theorem.**
Any 5-uniform hypergraph `B` on `Fin 10` (even non-transverse!) that forces a
monochromatic edge on every antipodal colouring (hence even under all-red flags
or all-blue flags alone) has at least **16** edges. -/
theorem uv_block_min_16 (B : List (List (Fin 10)))
    (hunif : ∀ e ∈ B, e.length = 5 ∧ e.Nodup)
    (hforce : ∀ g : Fin 5 → Bool, ∃ e ∈ B, IsMono (antipodal g) e) :
    16 ≤ B.length := by
  let hitList (e : List (Fin 10)) : List (Fin 32) :=
    (List.finRange 32).filter fun k =>
      let f := antipodal (maskOfFin5 k)
      (e.all fun x => f x) || (e.all fun x => !f x)
  have hsub : List.finRange 32 ⊆ B.flatMap hitList := by
    intro k _
    obtain ⟨e, he, hm⟩ := hforce (maskOfFin5 k)
    refine List.mem_flatMap.mpr ⟨e, he, List.mem_filter.mpr ⟨List.mem_finRange k, ?_⟩⟩
    exact (isMono_iff_all_bool (antipodal (maskOfFin5 k)) e).mp hm
  have hlen1 : 32 ≤ (B.flatMap hitList).length := by
    have := (List.nodup_finRange 32).length_le_of_subset hsub
    simpa [List.length_finRange] using this
  have hlen2 : (B.flatMap hitList).length ≤ 2 * B.length := by
    rw [List.length_flatMap]
    exact sum_le_two_mul_length B (fun e => (hitList e).length)
      (fun e he => antipodal_hits_le_two (hunif e he).1 (hunif e he).2)
  omega

/-- Respecting pair-wise flags `(R, B)`. -/
def AllowedPred (R B : Fin 5 → Prop) (f : Fin 10 → Bool) : Prop :=
  ∀ i : Fin 5,
    (R i → ¬ (f (u i) = true ∧ f (v i) = true)) ∧
    (B i → ¬ (f (u i) = false ∧ f (v i) = false))

/-- The three forcing shapes from `PropertyB5.lean`. -/
def ShapePred (R B : Fin 5 → Prop) : Prop :=
  (∀ i : Fin 5, R i) ∨
  (∀ i : Fin 5, B i) ∨
  ∃ k : Fin 5, ∀ i : Fin 5, i ≠ k → R i ∧ B i

/-- **Shape optimality theorem.**
No transverse 5-uniform hypergraph `B` on `Fin 10` — of *any* size — can force
a monochromatic edge under flags `(R, B)` unless `ShapePred R B` holds. -/
theorem transverse_shape_optimal (B : List (List (Fin 10)))
    (htrans : ∀ e ∈ B, ∀ i : Fin 5, u i ∈ e ∨ v i ∈ e)
    (R Bflag : Fin 5 → Prop)
    (hforce : ∀ f : Fin 10 → Bool, AllowedPred R Bflag f → ∃ e ∈ B, IsMono f e) :
    ShapePred R Bflag := by
  refine Classical.byContradiction fun hs => ?_
  have h1 : ¬ ∀ i : Fin 5, R i := fun h' => hs (Or.inl h')
  have h2 : ¬ ∀ i : Fin 5, Bflag i := fun h' => hs (Or.inr (Or.inl h'))
  have h3 : ¬ ∃ k : Fin 5, ∀ i : Fin 5, i ≠ k → R i ∧ Bflag i :=
    fun h' => hs (Or.inr (Or.inr h'))
  have hpair : ∃ i j : Fin 5, i ≠ j ∧ ¬ R i ∧ ¬ Bflag j := by
    obtain ⟨i, hi⟩ := Classical.not_forall.1 h1
    obtain ⟨j, hj⟩ := Classical.not_forall.1 h2
    by_cases hij : i = j
    · subst hij
      have := fun h' => h3 ⟨i, h'⟩
      obtain ⟨i', hi'⟩ := Classical.not_forall.1 this
      obtain ⟨hne, hrb⟩ := Classical.not_imp.1 hi'
      by_cases hri' : R i'
      · exact ⟨i, i', fun e => hne e.symm, hi, fun hbi' => hrb ⟨hri', hbi'⟩⟩
      · exact ⟨i', i, hne, hri', hj⟩
    · exact ⟨i, j, hij, hi, hj⟩
  obtain ⟨i, j, hij, hni, hnj⟩ := hpair
  let f : Fin 10 → Bool := fun x =>
    if x = u i ∨ x = v i then true
    else if x = u j ∨ x = v j then false
    else if x.val < 5 then true
    else false
  have hfu_i : f (u i) = true := by simp [f]
  have hfv_i : f (v i) = true := by simp [f]
  have hfu_j : f (u j) = false := by
    have h1 : u j ≠ u i := fun h => by
      have hv := congrArg Fin.val h; simp [u] at hv; exact hij (Fin.ext hv).symm
    have h2 : u j ≠ v i := fun h => by
      have hv := congrArg Fin.val h; simp [u, v] at hv; omega
    simp [f, h1, h2]
  have hfv_j : f (v j) = false := by
    have h1 : v j ≠ u i := fun h => by
      have hv := congrArg Fin.val h; simp [u, v] at hv; omega
    have h2 : v j ≠ v i := fun h => by
      have hv := congrArg Fin.val h; simp [v] at hv; exact hij (Fin.ext (by omega)).symm
    simp [f, h1, h2]
  have hall : AllowedPred R Bflag f := by
    intro k
    constructor
    · intro hrk ⟨huk, hvk⟩
      have hki : k ≠ i := fun h => hni (h ▸ hrk)
      by_cases hkj : k = j
      · subst hkj; rw [hfu_j] at huk; cases huk
      · have h1 : v k ≠ u i := fun h => by
          have hv := congrArg Fin.val h; simp [u, v] at hv; omega
        have h2 : v k ≠ v i := fun h => by
          have hv := congrArg Fin.val h; simp [v] at hv; exact hki (Fin.ext (by omega))
        have h3 : v k ≠ u j := fun h => by
          have hv := congrArg Fin.val h; simp [u, v] at hv; omega
        have h4 : v k ≠ v j := fun h => by
          have hv := congrArg Fin.val h; simp [v] at hv; exact hkj (Fin.ext (by omega))
        have h5 : ¬ (v k).val < 5 := by simp [v]
        simp only [f, h1, h2, h3, h4, h5, or_self, ↓reduceIte] at hvk
        cases hvk
    · intro hbk ⟨huk, hvk⟩
      have hkj : k ≠ j := fun h => hnj (h ▸ hbk)
      by_cases hki : k = i
      · subst hki; rw [hfu_i] at huk; cases huk
      · have h1 : u k ≠ u i := fun h => by
          have hv := congrArg Fin.val h; simp [u] at hv; exact hki (Fin.ext hv)
        have h2 : u k ≠ v i := fun h => by
          have hv := congrArg Fin.val h; simp [u, v] at hv; omega
        have h3 : u k ≠ u j := fun h => by
          have hv := congrArg Fin.val h; simp [u] at hv; exact hkj (Fin.ext hv)
        have h4 : u k ≠ v j := fun h => by
          have hv := congrArg Fin.val h; simp [u, v] at hv; omega
        have h5 : (u k).val < 5 := k.isLt
        simp only [f, h1, h2, h3, h4, h5, or_self, ↓reduceIte] at huk
        cases huk
  obtain ⟨e, he, ⟨b, hb⟩⟩ := hforce f hall
  have htrue : b = true := by
    rcases htrans e he i with hu | hv
    · have := hb (u i) hu; rw [hfu_i] at this; exact this.symm
    · have := hb (v i) hv; rw [hfv_i] at this; exact this.symm
  have hfalse : b = false := by
    rcases htrans e he j with hu | hv
    · have := hb (u j) hu; rw [hfu_j] at this; exact this.symm
    · have := hb (v j) hv; rw [hfv_j] at this; exact this.symm
  rw [htrue] at hfalse
  cases hfalse

#print axioms antipodal_hits_le_two
#print axioms uv_block_min_16
#print axioms transverse_shape_optimal

end ProofAtlas500.PropertyB.Antipodal
