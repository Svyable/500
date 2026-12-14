import Rigidity

namespace ProofAtlas500.Heilbronn

set_option maxHeartbeats 2000000

abbrev Axis := Fin 11 → ℝ

def Inside (x : Axis) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def Beats (x y : Axis) :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 < area x y i j k

/-- A double contact on the zero wall and at least one on the opposite wall. -/
def Pinned (x : Axis) :=
  ∃ i j k, i ≠ j ∧ x i = 0 ∧ x j = 0 ∧ x k = 1

private theorem swapBeats {x y : Axis} (h : Beats x y) : Beats y x := by
  intro i j k ij ik jk
  have e : D (y i) (x i) (y j) (x j) (y k) (x k) =
      -D (x i) (y i) (x j) (y j) (x k) (y k) := by unfold D; ring
  unfold area
  rw [e, abs_neg]
  exact h i j k ij ik jk

private theorem move {x y : Axis} (h : Beats x y) (a b c : ℝ) (ha : 1 ≤ |a|) :
    Beats (fun i => a*x i+b*y i+c) y := by
  intro i j k ij ik jk
  have e : D (a*x i+b*y i+c) (y i) (a*x j+b*y j+c) (y j) (a*x k+b*y k+c) (y k) =
      a * D (x i) (y i) (x j) (y j) (x k) (y k) := by unfold D; ring
  have u := h i j k ij ik jk
  unfold area at u ⊢
  rw [e, abs_mul]
  linarith only [u, mul_le_mul_of_nonneg_right ha
    (abs_nonneg (D (x i) (y i) (x j) (y j) (x k) (y k)))]

private theorem spanAxis {x y : Axis} (hx : Inside x) (h : Beats x y) :
    ∃ u, Inside u ∧ Beats u y ∧ ∃ l r, u l = 0 ∧ u r = 1 := by
  obtain ⟨l,_,lo⟩ := Finset.exists_min_image Finset.univ x ⟨0, Finset.mem_univ _⟩
  obtain ⟨r,_,hi⟩ := Finset.exists_max_image Finset.univ x ⟨0, Finset.mem_univ _⟩
  have hl (i) := lo i (Finset.mem_univ _)
  have hr (i) := hi i (Finset.mem_univ _)
  have pos : 0 < x r-x l := by
    apply lt_of_not_ge
    intro bad
    have eq (i) : x i = x l := by linarith only [hl i, hr i, bad]
    have u := h 0 1 2 (by decide) (by decide) (by decide)
    unfold area D at u
    rw [eq 0, eq 1, eq 2] at u
    norm_num at u
  let a := 1 / (x r-x l)
  have ha : 1 ≤ a := (le_div_iff₀ pos).mpr (by linarith [(hx r).2, (hx l).1])
  have ar : a * (x r-x l) = 1 := div_mul_cancel₀ _ pos.ne'
  have hn : 0 ≤ a := by linarith only [ha]
  refine ⟨_, ?_, move h a 0 (-(a*x l)) (ha.trans (le_abs_self _)), l, r, ?_, ?_⟩
  · intro i
    constructor <;> linarith only [ar, mul_le_mul_of_nonneg_left (hl i) hn,
      mul_le_mul_of_nonneg_left (hr i) hn]
  · ring
  · linarith only [ar]

/-- First wall hit along a nonconstant displacement, including possible time zero. -/
private theorem hit (x d : Axis) (hx : Inside x) (hd : ∃ i, d i ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ Inside (fun i => x i+t*d i) ∧
      ∃ i, d i ≠ 0 ∧ (x i+t*d i = 0 ∨ x i+t*d i = 1) := by
  classical
  let s := Finset.univ.filter (fun i => d i ≠ 0)
  let f := fun i => if 0 < d i then (1-x i)/d i else x i/(-d i)
  obtain ⟨j,hj⟩ := hd
  obtain ⟨k,hk,least⟩ := Finset.exists_min_image s f
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have kn := (Finset.mem_filter.mp hk).2
  have endpt : 0 ≤ f k ∧ (x k+f k*d k = 0 ∨ x k+f k*d k = 1) := by
    unfold f
    split
    · next h => exact ⟨div_nonneg (sub_nonneg.mpr (hx k).2) h.le,
        Or.inr (by rw [div_mul_cancel₀ _ kn]; ring)⟩
    · next h =>
      have u : 0 < -d k := by linarith [lt_of_le_of_ne (le_of_not_gt h) kn]
      exact ⟨div_nonneg (hx k).1 u.le, Or.inl (by
        linarith only [div_mul_cancel₀ (x k) u.ne'])⟩
  refine ⟨f k, endpt.1, ?_, k, kn, endpt.2⟩
  intro i
  by_cases z : d i = 0
  · simp only [z, mul_zero, add_zero]; exact hx i
  have h := least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
  change f k ≤ (if 0 < d i then (1-x i)/d i else x i/(-d i)) at h
  split at h
  · next p =>
    constructor <;> linarith only [(le_div_iff₀ p).mp h, (hx i).1, mul_nonneg endpt.1 p.le]
  · next p =>
    have u : 0 < -d i := by linarith [lt_of_le_of_ne (le_of_not_gt p) z]
    constructor <;> linarith only [(le_div_iff₀ u).mp h, (hx i).2, mul_nonneg endpt.1 u.le]

private theorem pinAxis {x y : Axis} (hx : Inside x) (h : Beats x y) :
    ∃ u, Inside u ∧ Beats u y ∧ Pinned u := by
  obtain ⟨v,hv,b,l,r,hl,hr⟩ := spanAxis hx h
  let s : ℝ := if y l ≤ y r then 1 else -1
  let a := s*(y r-y l)
  have ha : 0 ≤ a := by unfold a s; split <;> linarith
  have sn : s ≠ 0 := by unfold s; split <;> norm_num
  let d := fun i => a*v i - s*(y i-y l)
  have dl : d l = 0 := by simp [d,hl]
  have dr : d r = 0 := by simp [d,hr,a]
  have nonzero : ∃ i, d i ≠ 0 := by
    by_contra bad
    have z (i) : d i = 0 := Classical.byContradiction (fun u => bad ⟨i,u⟩)
    have e (i) : s*y i = a*v i+s*y l := by
      have u := z i
      unfold d at u
      linarith only [u]
    have det : D (v 0) (y 0) (v 1) (y 1) (v 2) (y 2) = 0 := by
      apply (mul_eq_zero.mp (show s * D (v 0) (y 0) (v 1) (y 1) (v 2) (y 2) = 0 from ?_)).resolve_left sn
      unfold D
      linear_combination (v 2-v 1) * e 0 + (v 0-v 2) * e 1 + (v 1-v 0) * e 2
    have u := b 0 1 2 (by decide) (by decide) (by decide)
    unfold area at u
    rw [det] at u
    norm_num at u
  obtain ⟨t,ht,box,i,hi,wall⟩ := hit v d hv nonzero
  let u := fun j => v j+t*d j
  have bu : Beats u y := by
    have eq : u = fun j => (1+t*a)*v j+(-(t*s))*y j+t*s*y l := by
      funext j
      unfold u d
      ring
    rw [eq]
    exact move b _ _ _ (le_trans (by linarith only [mul_nonneg ht ha]) (le_abs_self _))
  have ul : u l = 0 := by simp [u,hl,dl]
  have ur : u r = 1 := by simp [u,hr,dr]
  rcases wall with w | w
  · exact ⟨u,box,bu,l,i,r,fun e => hi (e ▸ dl),ul,w,ur⟩
  · have ui : u i = 1 := w
    refine ⟨fun j => 1-u j, ?_, ?_, r,i,l,fun e => hi (e ▸ dr), ?_, ?_, ?_⟩
    · intro j
      have hj : 0 ≤ u j ∧ u j ≤ 1 := box j
      constructor <;> linarith [hj.1,hj.2]
    · have eq : (fun j => 1-u j) = fun j => (-1)*u j+0*y j+1 := by funext j; ring
      rw [eq]
      exact move bu _ _ _ (by norm_num)
    · rw [ur]; ring
    · rw [ui]; ring
    · rw [ul]; ring

/-- Six boundary incidences suffice for the global strict-improvement search.
A corner can contribute to both axes. -/
theorem six_contacts {x y : Axis} (hx : Inside x) (hy : Inside y) (h : Beats x y) :
    ∃ u v, Inside u ∧ Inside v ∧ Pinned u ∧ Pinned v ∧ Beats u v := by
  obtain ⟨u,hu,b,pu⟩ := pinAxis hx h
  obtain ⟨v,hv,c,pv⟩ := pinAxis hy (swapBeats b)
  exact ⟨u,v,hu,hv,pu,pv,swapBeats c⟩

def UpperEleven : Prop :=
  ∀ x y, Inside x → Inside y → ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ area x y i j k ≤ 1/27

theorem global_iff_pinned : UpperEleven ↔
    ∀ x y, Inside x → Inside y → Pinned x → Pinned y → ¬ Beats x y := by
  constructor
  · intro upper x y hx hy _ _ b
    obtain ⟨i,j,k,ij,ik,jk,h⟩ := upper x y hx hy
    exact (not_lt_of_ge h) (b i j k ij ik jk)
  · intro test x y hx hy
    by_contra bad
    have b : Beats x y := by
      intro i j k ij ik jk
      exact lt_of_not_ge (fun h => bad ⟨i,j,k,ij,ik,jk,h⟩)
    obtain ⟨u,v,hu,hv,pu,pv,c⟩ := six_contacts hx hy b
    exact test u v hu hv pu pv c

#print axioms six_contacts
#print axioms global_iff_pinned
end ProofAtlas500.Heilbronn
