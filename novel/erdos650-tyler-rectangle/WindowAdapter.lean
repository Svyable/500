import Tyler650Replay

/-! # Actual-window transport for the normalized six-row rectangle.
The theorem uses the existing middle-double pruning, not a second window model.
A single positive affine change of coordinates preserves every mark, label,
and consecutive three-term progression. -/

namespace Tyler650
open Finset

/-- A full row with step strictly below N always contains three consecutive
marks in the open interval of length 3N. At step N we allow one exception. -/
theorem FullRow.three_of_lt {x N d p : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) (hd : d<N) :
    ∃ a : ℝ, a∈U ∧ a+d∈U ∧ a+2*d∈U := by
  let k : ℤ := ⌊(x-p)/d⌋ + 1
  let a : ℝ := p+(k:ℝ)*d
  have hfloor1 : ((⌊(x-p)/d⌋ : ℤ):ℝ) ≤ (x-p)/d := Int.floor_le _
  have hfloor2 : (x-p)/d < ((⌊(x-p)/d⌋ : ℤ):ℝ)+1 := Int.lt_floor_add_one _
  have hk1 : (k:ℝ) ≤ (x-p)/d+1 := by
    dsimp [k]
    push_cast
    linarith
  have hk2 : (x-p)/d < (k:ℝ) := by
    dsimp [k]
    push_cast
    exact hfloor2
  have hx1 : x<a := by
    have h := (div_lt_iff₀ W.positive).mp hk2
    dsimp [a]
    linarith
  have hx2 : a≤x+d := by
    have h : (k:ℝ)-1 ≤ (x-p)/d := by linarith
    have h' := (le_div_iff₀ W.positive).mp h
    dsimp [a]
    linarith
  have hupper : a+2*d < x+3*N := by linarith
  have ha : a∈U := (W.marks a).mpr ⟨hx1,by linarith [W.positive],k,rfl⟩
  refine ⟨a,ha,?_,?_⟩
  · have h := W.shift ha 1 (by norm_num; linarith [W.positive])
      (by norm_num; linarith [W.positive])
    simpa using h
  · have h := W.shift ha 2 (by norm_num; linarith [W.positive])
      (by norm_num; exact hupper)
    simpa using h

/-- The exact finite result consumed by both orientations. -/
def NormalizedCap : Prop := ∀ {P D : Finset ℝ} {t v w aligned : ℝ},
  0<v → 0<w → 4<t → v+w+2<t → v+w≠2 →
  normalizedPool t v w ⊆ P → P.card ≤ 15 →
  (∀ d∈D, d=aligned ∨ ∃ a∈P, ∃ b∈P, ∃ c∈P, a<b ∧ 2*b=a+c ∧ d=b-a) →
  D.card ≤ 13

/-- Boundary-free corner interface. This is the one affine accounting proof
used by both the original and reflected actual-window adapters. -/
theorem rectangle23_corners_card_label_bound (H : NormalizedCap)
    {a1 a2 b1 b2 b3 aligned : ℝ} {M D : Finset ℝ}
    (ha : a1<a2) (hb : b1<b2) (hc : b2<b3)
    (hsepL : 2*a2-b1<a1) (hsepR : b3<2*b1-a2)
    (hcross : b3-a2 ≠ b1-a1)
    (corners : ∀ a∈({a1,a2}:Finset ℝ), ∀ b∈({b1,b2,b3}:Finset ℝ),
      a∈M ∧ b∈M ∧ (2*a-b)∈M ∧ (2*b-a)∈M)
    (hcard : M.card≤15)
    (htriples : ∀ d∈D, d=aligned ∨ ∃ a∈M, ∃ b∈M, ∃ c∈M,
      a<b ∧ 2*b=a+c ∧ d=b-a) :
    15≤M.card ∧ D.card≤13 := by
  classical
  let s : ℝ := 2/(a2-a1)
  let f : ℝ→ℝ := fun y => s*(y-a1)
  have hs : 0<s := div_pos (by norm_num) (sub_pos.mpr ha)
  have hsf : s*(a2-a1)=2 := by
    dsimp [s]
    field_simp [sub_ne_zero.mpr ha.ne']
  have hmono : StrictMono f := by
    intro y z hyz
    dsimp [f]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hyz _) hs
  have hfa : f a1=0 := by simp [f]
  have hfb : f a2=2 := hsf
  have hleft (a b : ℝ) : f (2*a-b)=2*f a-f b := by dsimp [f]; ring
  have hright (a b : ℝ) : f (2*b-a)=2*f b-f a := by dsimp [f]; ring
  let t := f b1
  let v := f b2-f b1
  let w := f b3-f b2
  have hv : 0<v := sub_pos.mpr (hmono hb)
  have hw : 0<w := sub_pos.mpr (hmono hc)
  have hbt1 : f b1=t := rfl
  have hbt2 : f b2=t+v := by dsimp [t,v]; ring
  have hbt3 : f b3=t+v+w := by dsimp [t,v,w]; ring
  have q11 := corners a1 (by simp) b1 (by simp)
  have q12 := corners a1 (by simp) b2 (by simp)
  have q13 := corners a1 (by simp) b3 (by simp)
  have q21 := corners a2 (by simp) b1 (by simp)
  have q22 := corners a2 (by simp) b2 (by simp)
  have q23 := corners a2 (by simp) b3 (by simp)
  have hL : 4<t := by
    have hh := hmono (show 2*a2-b1<a1 by exact hsepL)
    rw [hleft,hfb,hfa,hbt1] at hh
    linarith
  have hR : v+w+2<t := by
    have hh := hmono (show b3<2*b1-a2 by exact hsepR)
    rw [hright,hfb,hbt1,hbt3] at hh
    linarith
  have hnvw : v+w≠2 := by
    intro h
    have heq : f b3-f b1 = f a2-f a1 := by
      rw [hbt1,hbt3,hfa,hfb]
      linarith
    dsimp [f] at heq
    have h' : s*((b3-a2)-(b1-a1))=0 := by linarith
    apply hcross
    rcases mul_eq_zero.mp h' with hz|hz
    · exact (hs.ne' hz).elim
    · linarith
  let P : Finset ℝ := M.image f
  let E : Finset ℝ := D.image (fun d => s*d)
  have hpc : P.card≤15 := by
    have h' : P.card≤M.card := Finset.card_image_le
    omega
  have hec : E.card=D.card :=
    Finset.card_image_of_injective _ (by intro a b h; dsimp at h; exact mul_left_cancel₀ hs.ne' h)
  have pmem (y : ℝ) (hy : y∈M) : f y∈P := mem_image.mpr ⟨y,hy,rfl⟩
  have m0 := pmem a1 q11.1
  have m2 := pmem a2 q21.1
  rw [hfa] at m0
  rw [hfb] at m2
  have mb1 := pmem b1 q11.2.1
  have mb2 := pmem b2 q12.2.1
  have mb3 := pmem b3 q13.2.1
  rw [hbt1] at mb1
  rw [hbt2] at mb2
  rw [hbt3] at mb3
  have l11 := pmem _ q11.2.2.1
  have l12 := pmem _ q12.2.2.1
  have l13 := pmem _ q13.2.2.1
  have l21 := pmem _ q21.2.2.1
  have l22 := pmem _ q22.2.2.1
  have l23 := pmem _ q23.2.2.1
  rw [hleft,hfa,hbt1,show 2*(0:ℝ)-t = -t by ring] at l11
  rw [hleft,hfa,hbt2,show 2*(0:ℝ)-(t+v) = -t-v by ring] at l12
  rw [hleft,hfa,hbt3,show 2*(0:ℝ)-(t+v+w) = -t-v-w by ring] at l13
  rw [hleft,hfb,hbt1,show 2*(2:ℝ)-t = 4-t by ring] at l21
  rw [hleft,hfb,hbt2,show 2*(2:ℝ)-(t+v) = 4-t-v by ring] at l22
  rw [hleft,hfb,hbt3,show 2*(2:ℝ)-(t+v+w) = 4-t-v-w by ring] at l23
  have r11 := pmem _ q11.2.2.2
  have r12 := pmem _ q12.2.2.2
  have r13 := pmem _ q13.2.2.2
  have r21 := pmem _ q21.2.2.2
  have r22 := pmem _ q22.2.2.2
  have r23 := pmem _ q23.2.2.2
  rw [hright,hfa,hbt1,show 2*t-(0:ℝ)=2*t by ring] at r11
  rw [hright,hfa,hbt2,show 2*(t+v)-(0:ℝ)=2*t+2*v by ring] at r12
  rw [hright,hfa,hbt3,show 2*(t+v+w)-(0:ℝ)=2*t+2*(v+w) by ring] at r13
  rw [hright,hfb,hbt1] at r21
  rw [hright,hfb,hbt2,show 2*(t+v)-(2:ℝ)=2*t+2*v-2 by ring] at r22
  rw [hright,hfb,hbt3,show 2*(t+v+w)-(2:ℝ)=2*t+2*(v+w)-2 by ring] at r23
  have hpool : normalizedPool t v w ⊆ P := by
    intro y hy
    simp only [normalizedPool,lowerMarks,middleMarks,upperMarks,mem_union,mem_insert,mem_singleton] at hy
    rcases hy with (hl|hm)|hr
    · rcases hl with h|h|h|h|h|h <;> rw [h] <;> assumption
    · rcases hm with h|h|h|h|h <;> rw [h] <;> assumption
    · rcases hr with h|h|h|h|h|h <;> rw [h] <;> assumption
  have hlabels : ∀ e∈E, e=s*aligned ∨
      ∃ a∈P, ∃ b∈P, ∃ c∈P, a<b ∧ 2*b=a+c ∧ e=b-a := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    rcases htriples d hd with h | h
    · left; rw [h]
    · right
      obtain ⟨a,ha',b,hb',c,hc',hab',he',rfl⟩ := h
      refine ⟨f a,pmem _ ha',f b,pmem _ hb',f c,pmem _ hc',?_,?_,?_⟩
      · exact hmono hab'
      · dsimp [f]; linarith [congrArg (fun z : ℝ => s*z) he']
      · dsimp [f]; ring
  have hcap := H hv hw hL hR hnvw hpool hpc hlabels
  have hg := normalized_pool_ge_fifteen t v w hv hw hL hR
  have hgp := card_le_card hpool
  have hpm : P.card≤M.card := Finset.card_image_le
  omega

/-- Existing middle-double theorem lifted once to rectangular sets of centers. -/
theorem window_corners {x N : ℝ} {A B M : Finset ℝ}
    (hA : ∀ a∈A, x+N<a) (hB : ∀ b∈B, b≤x+2*N)
    (hab : ∀ a∈A, ∀ b∈B, a<b)
    (hrectangle : ∀ a∈A, ∀ b∈B, ∃ p : ℝ, ∃ U : Finset ℝ,
      FullRow x N (b-a) p U ∧ U.card≤6 ∧ a∈U ∧ b∈U ∧ U⊆M) :
    ∀ a∈A, ∀ b∈B, a∈M ∧ b∈M ∧ (2*a-b)∈M ∧ (2*b-a)∈M ∧
      2*a-b≤x+N ∧ x+2*N<2*b-a := by
  intro a ha b hb
  obtain ⟨p,U,W,hcu,hau,hbu,hsub⟩ := hrectangle a ha b hb
  have ho := middle_double_outer W hcu hau hbu (hab a ha b hb) (hA a ha) (hB b hb) rfl
  exact ⟨hsub hau,hsub hbu,hsub ho.1,hsub ho.2.2.1,ho.2.1,ho.2.2.2⟩

theorem window_step_triples {x N : ℝ} {M D : Finset ℝ}
    (hrows : ∀ d∈D, ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N d p U ∧ U⊆M) :
    ∀ d∈D, d=N ∨ ∃ a∈M, ∃ b∈M, ∃ c∈M, a<b ∧ 2*b=a+c ∧ d=b-a := by
  intro d hd
  obtain ⟨p,U,W,hsub⟩ := hrows d hd
  by_cases h : d=N
  · exact Or.inl h
  · right
    obtain ⟨a,ha,hb,hc⟩ := W.three_of_lt (lt_of_le_of_ne W.step_le h)
    exact ⟨a,hsub ha,a+d,hsub hb,a+2*d,hsub hc,by linarith [W.positive],by ring,by ring⟩

/-- Oriented K(2,3), now through the shared corner interface. -/
theorem rectangle23_window_pair_bound_of_normalized (H : NormalizedCap)
    {x N a1 a2 b1 b2 b3 : ℝ} {M D : Finset ℝ}
    (ha : a1<a2) (hab : a2<b1) (hb : b1<b2) (hc : b2<b3)
    (hal : x+N<a1) (hbu : b3≤x+2*N)
    (hcross : b3-a2 ≠ b1-a1)
    (hrectangle : ∀ a∈({a1,a2}:Finset ℝ), ∀ b∈({b1,b2,b3}:Finset ℝ),
      ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N (b-a) p U ∧
        U.card≤6 ∧ a∈U ∧ b∈U ∧ U⊆M)
    (hcard : M.card≤15)
    (hrows : ∀ d∈D, ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N d p U ∧ U⊆M) :
    15≤M.card ∧ D.card≤13 := by
  have cs := window_corners (x:=x) (N:=N) (A:={a1,a2}) (B:={b1,b2,b3}) (M:=M)
    (by intro a h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl <;> linarith)
    (by intro b h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl <;> linarith)
    (by
      intro a h b h'
      simp only [mem_insert,mem_singleton] at h h'
      rcases h with rfl|rfl <;> rcases h' with rfl|rfl|rfl <;> linarith) hrectangle
  have h21 := cs a2 (by simp) b1 (by simp)
  have hsepL : 2*a2-b1<a1 := by linarith [h21.2.2.2.2.1]
  have hsepR : b3<2*b1-a2 := by linarith [h21.2.2.2.2.2]
  apply rectangle23_corners_card_label_bound H ha hb hc hsepL hsepR hcross _ hcard (window_step_triples hrows)
  intro a ha b hb
  have q := cs a ha b hb
  exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1⟩

/-- Reflection of the *open* window. No translation or endpoint perturbation. -/
noncomputable def reflectMark (x N y : ℝ) : ℝ := 2*x+3*N-y

theorem reflectMark_injective (x N : ℝ) : Function.Injective (reflectMark x N) := by
  intro a b h
  unfold reflectMark at h
  linarith

theorem FullRow.reflect {x N d p : ℝ} {U : Finset ℝ}
    (W : FullRow x N d p U) :
    FullRow x N d (reflectMark x N p) (U.image (reflectMark x N)) := by
  refine ⟨W.positive,W.step_le,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hl,hr,k,hk⟩ := (W.marks z).mp hz
    refine ⟨by unfold reflectMark; linarith,by unfold reflectMark; linarith,-k,?_⟩
    unfold reflectMark
    rw [hk]
    push_cast
    ring
  · rintro ⟨hl,hr,k,hk⟩
    refine mem_image.mpr ⟨reflectMark x N y,?_ ,?_⟩
    · apply (W.marks _).mpr
      refine ⟨by unfold reflectMark; linarith,by unfold reflectMark; linarith,-k,?_⟩
      rw [hk]
      unfold reflectMark
      push_cast
      ring
    · unfold reflectMark
      ring

/-- Reflected K(3,2). The reflected middle interval has reversed half-open
boundary, so we transport already established outer corners rather than
incorrectly applying the oriented middle-band theorem after reflection. -/
theorem rectangle32_window_pair_bound_of_normalized (H : NormalizedCap)
    {x N a1 a2 a3 b1 b2 : ℝ} {M D : Finset ℝ}
    (ha : a1<a2) (ha' : a2<a3) (hab : a3<b1) (hb : b1<b2)
    (hal : x+N<a1) (hbu : b2≤x+2*N)
    (hcross : b1-a1 ≠ b2-a3)
    (hrectangle : ∀ a∈({a1,a2,a3}:Finset ℝ), ∀ b∈({b1,b2}:Finset ℝ),
      ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N (b-a) p U ∧
        U.card≤6 ∧ a∈U ∧ b∈U ∧ U⊆M)
    (hcard : M.card≤15)
    (hrows : ∀ d∈D, ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N d p U ∧ U⊆M) :
    15≤M.card ∧ D.card≤13 := by
  let r := reflectMark x N
  let P := M.image r
  have hr (z : ℝ) : r z = 2*x+3*N-z := rfl
  have hrc (a b : ℝ) : r (2*a-b)=2*r a-r b := by simp only [hr]; ring
  have cs := window_corners (x:=x) (N:=N) (A:={a1,a2,a3}) (B:={b1,b2}) (M:=M)
    (by intro a h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl <;> linarith)
    (by intro b h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl <;> linarith)
    (by
      intro a h b h'
      simp only [mem_insert,mem_singleton] at h h'
      rcases h with rfl|rfl|rfl <;> rcases h' with rfl|rfl <;> linarith) hrectangle
  have h31 := cs a3 (by simp) b1 (by simp)
  have hsepL : 2*r b1-r a3<r b2 := by
    simp only [hr]
    linarith [h31.2.2.2.2.2]
  have hsepR : r a1<2*r a3-r b1 := by
    simp only [hr]
    linarith [h31.2.2.2.2.1]
  have hcross' : r a1-r b1 ≠ r a3-r b2 := by
    intro h
    apply hcross
    simp only [hr] at h
    linarith
  have hpc : P.card=M.card := Finset.card_image_of_injective _ (reflectMark_injective x N)
  have hrows' : ∀ d∈D, ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x N d p U ∧ U⊆P := by
    intro d hd
    obtain ⟨p,U,W,hsub⟩ := hrows d hd
    refine ⟨r p,U.image r,W.reflect,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨z,hsub hz,rfl⟩
  have hcorners : ∀ a∈({r b2,r b1}:Finset ℝ), ∀ b∈({r a3,r a2,r a1}:Finset ℝ),
      a∈P ∧ b∈P ∧ (2*a-b)∈P ∧ (2*b-a)∈P := by
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    have hA : ∃ B∈({b1,b2}:Finset ℝ), a=r B := by
      rcases ha with h|h
      · exact ⟨b2,by simp,h⟩
      · exact ⟨b1,by simp,h⟩
    have hB : ∃ A∈({a1,a2,a3}:Finset ℝ), b=r A := by
      rcases hb with h|h|h
      · exact ⟨a3,by simp,h⟩
      · exact ⟨a2,by simp,h⟩
      · exact ⟨a1,by simp,h⟩
    obtain ⟨B,hB',rfl⟩ := hA
    obtain ⟨A,hA',rfl⟩ := hB
    have q := cs A hA' B hB'
    refine ⟨mem_image.mpr ⟨B,q.2.1,rfl⟩,mem_image.mpr ⟨A,q.1,rfl⟩,?_,?_⟩
    · exact mem_image.mpr ⟨2*B-A,q.2.2.2.1,hrc B A⟩
    · exact mem_image.mpr ⟨2*A-B,q.2.2.1,hrc A B⟩
  have hh := rectangle23_corners_card_label_bound H
    (show r b2<r b1 by simp only [hr]; linarith)
    (show r a3<r a2 by simp only [hr]; linarith)
    (show r a2<r a1 by simp only [hr]; linarith)
    hsepL hsepR hcross' hcorners (by omega) (window_step_triples hrows')
  omega

/-- Exact natural-lattice row in the real model, preserving the inside-count
definition of F3Book.WindowAnchor (filter by divisibility). -/
noncomputable def castNatRow (M : Finset ℕ) (d : ℕ) : Finset ℝ :=
  (M.filter fun m => d∣m).image (fun m : ℕ => (m:ℝ))

theorem castNatRow_full {x : ℝ} {N d : ℕ} {S M : Finset ℕ}
    (hx : 1≤x) (hd : d∈S)
    (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m) :
    FullRow x (N:ℝ) (d:ℝ) 0 (castNatRow M d) := by
  have hp : (0:ℝ)<d := by exact_mod_cast (steps d hd).1
  refine ⟨hp,by exact_mod_cast (steps d hd).2,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    obtain ⟨hm',hdiv⟩ := mem_filter.mp hm
    obtain ⟨hl,hr,_⟩ := (marks m).mp hm'
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨hl,hr,(k:ℤ),?_⟩
    rw [hk]
    push_cast
    ring
  · rintro ⟨hl,hr,k,hk⟩
    have hk0 : 0≤k := by
      by_contra h
      have hkr : (k:ℝ)≤0 := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
      have hn := mul_nonpos_of_nonpos_of_nonneg hkr hp.le
      linarith
    let m : ℕ := d*k.toNat
    have hcast : ((k.toNat:ℕ):ℝ)=(k:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk0)
    have hm : (m:ℝ)=y := by
      dsimp [m]
      push_cast
      rw [hcast,hk]
      ring
    have hdiv : d∣m := dvd_mul_right _ _
    have hmem : m∈M := (marks m).mpr ⟨by rw [hm]; exact hl,by rw [hm]; exact hr,d,hd,hdiv⟩
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hmem,hdiv⟩,hm⟩

theorem castNatRow_card (M : Finset ℕ) (d : ℕ) :
    (castNatRow M d).card = (M.filter fun m => d∣m).card :=
  Finset.card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)

theorem castNatRow_subset (M : Finset ℕ) (d : ℕ) :
    castNatRow M d ⊆ M.image (fun m : ℕ => (m:ℝ)) := by
  intro y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨m,(mem_filter.mp hm).1,rfl⟩

/-- The actual natural-step rectangle data. These hypotheses match the
WindowAnchor Window and inside fields without introducing another window model. -/
def NatRect (S M A B : Finset ℕ) : Prop :=
  ∀ a∈A, ∀ b∈B, b-a∈S ∧ (M.filter fun m => (b-a)∣m).card≤6 ∧
    a∈M ∧ b∈M ∧ (b-a)∣a ∧ (b-a)∣b

theorem nat_rectangle_cast {x : ℝ} {N : ℕ} {S M A B : Finset ℕ}
    (hx : 1≤x)
    (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (hab : ∀ a∈A, ∀ b∈B, a<b) (hrect : NatRect S M A B) :
    ∀ a∈A.image (fun n : ℕ => (n:ℝ)), ∀ b∈B.image (fun n : ℕ => (n:ℝ)),
      ∃ p : ℝ, ∃ U : Finset ℝ, FullRow x (N:ℝ) (b-a) p U ∧ U.card≤6 ∧
        a∈U ∧ b∈U ∧ U⊆M.image (fun n : ℕ => (n:ℝ)) := by
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨hd,hc,him,hjm,hdi,hdj⟩ := hrect i hi j hj
  have hcast : ((j-i:ℕ):ℝ) = (j:ℝ)-(i:ℝ) := Nat.cast_sub (hab i hi j hj).le
  refine ⟨0,castNatRow M (j-i),?_,?_,?_,?_,castNatRow_subset M (j-i)⟩
  · rw [←hcast]
    exact castNatRow_full hx hd steps marks
  · rw [castNatRow_card]
    exact hc
  · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨him,hdi⟩,rfl⟩
  · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hjm,hdj⟩,rfl⟩

theorem nat_window_rows_cast {x : ℝ} {N : ℕ} {S M : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m) :
    ∀ d∈S.image (fun n : ℕ => (n:ℝ)), ∃ p : ℝ, ∃ U : Finset ℝ,
      FullRow x (N:ℝ) d p U ∧ U⊆M.image (fun n : ℕ => (n:ℝ)) := by
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  exact ⟨0,castNatRow M j,castNatRow_full hx hj steps marks,castNatRow_subset M j⟩

/-- Actual deficient-family cut for the 2-lower, 3-upper middle profile.
The WindowAnchor hypothesis fields are explicit, so no donor reproof is used. -/
theorem nat_window_rectangle23_no_deficit_of_normalized (H : NormalizedCap)
    {x : ℝ} {N a1 a2 b1 b2 b3 : ℕ} {S M : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (deficit : M.card<S.card) (small : S.card≤16)
    (ha : a1<a2) (hab : a2<b1) (hb : b1<b2) (hc : b2<b3)
    (hal : x+N<(a1:ℝ)) (hbu : (b3:ℝ)≤x+2*N)
    (hcross : b3-a2 ≠ b1-a1)
    (rect : NatRect S M {a1,a2} {b1,b2,b3}) : False := by
  have hM : (M.image (fun n : ℕ => (n:ℝ))).card=M.card :=
    Finset.card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)
  have hS : (S.image (fun n : ℕ => (n:ℝ))).card=S.card :=
    Finset.card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)
  have hcard : (M.image (fun n : ℕ => (n:ℝ))).card≤15 := by omega
  have hcross' : (b3:ℝ)-a2 ≠ (b1:ℝ)-a1 := by
    intro h
    apply hcross
    have h3 : ((b3-a2:ℕ):ℝ)=(b3:ℝ)-a2 := Nat.cast_sub (by omega)
    have h1 : ((b1-a1:ℕ):ℝ)=(b1:ℝ)-a1 := Nat.cast_sub (by omega)
    rw [←h3,←h1] at h
    exact_mod_cast h
  have hr := nat_rectangle_cast (A:={a1,a2}) (B:={b1,b2,b3}) hx steps marks
    (by
      intro a h b h'
      simp only [mem_insert,mem_singleton] at h h'
      rcases h with rfl|rfl <;> rcases h' with rfl|rfl|rfl <;> omega) rect
  simp only [Finset.image_insert,Finset.image_singleton] at hr
  have hh := rectangle23_window_pair_bound_of_normalized H
    (a1 := (a1:ℝ)) (a2 := (a2:ℝ)) (b1 := (b1:ℝ)) (b2 := (b2:ℝ)) (b3 := (b3:ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hb) (by exact_mod_cast hc)
    hal hbu hcross' hr hcard (nat_window_rows_cast hx steps marks)
  omega

/-- Actual deficient-family cut for the reflected 3-lower, 2-upper profile. -/
theorem nat_window_rectangle32_no_deficit_of_normalized (H : NormalizedCap)
    {x : ℝ} {N a1 a2 a3 b1 b2 : ℕ} {S M : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈M ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (deficit : M.card<S.card) (small : S.card≤16)
    (ha : a1<a2) (ha' : a2<a3) (hab : a3<b1) (hb : b1<b2)
    (hal : x+N<(a1:ℝ)) (hbu : (b2:ℝ)≤x+2*N)
    (hcross : b1-a1 ≠ b2-a3)
    (rect : NatRect S M {a1,a2,a3} {b1,b2}) : False := by
  have hM : (M.image (fun n : ℕ => (n:ℝ))).card=M.card :=
    Finset.card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)
  have hS : (S.image (fun n : ℕ => (n:ℝ))).card=S.card :=
    Finset.card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)
  have hcard : (M.image (fun n : ℕ => (n:ℝ))).card≤15 := by omega
  have hcross' : (b1:ℝ)-a1 ≠ (b2:ℝ)-a3 := by
    intro h
    apply hcross
    have h1 : ((b1-a1:ℕ):ℝ)=(b1:ℝ)-a1 := Nat.cast_sub (by omega)
    have h2 : ((b2-a3:ℕ):ℝ)=(b2:ℝ)-a3 := Nat.cast_sub (by omega)
    rw [←h1,←h2] at h
    exact_mod_cast h
  have hr := nat_rectangle_cast (A:={a1,a2,a3}) (B:={b1,b2}) hx steps marks
    (by
      intro a h b h'
      simp only [mem_insert,mem_singleton] at h h'
      rcases h with rfl|rfl|rfl <;> rcases h' with rfl|rfl <;> omega) rect
  simp only [Finset.image_insert,Finset.image_singleton] at hr
  have hh := rectangle32_window_pair_bound_of_normalized H
    (a1 := (a1:ℝ)) (a2 := (a2:ℝ)) (a3 := (a3:ℝ)) (b1 := (b1:ℝ)) (b2 := (b2:ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast ha') (by exact_mod_cast hab) (by exact_mod_cast hb)
    hal hbu hcross' hr hcard (nat_window_rows_cast hx steps marks)
  omega

/-- CRT-lifted, common-origin sharp fifteen-mark six-row control.
Relative positions are used so the kernel never scans the large starting point. -/
def sixWitnessRow (d : ℕ) : Finset ℕ :=
  (Finset.range 132).filter (fun y => 0<y ∧ d ∣ (21553232+y))

theorem six_witness_rows :
    sixWitnessRow 31={14,45,76,107} ∧ sixWitnessRow 37={8,45,82,119} ∧
    sixWitnessRow 43={2,45,88,131} ∧ sixWitnessRow 28={20,48,76,104} ∧
    sixWitnessRow 34={14,48,82,116} ∧ sixWitnessRow 40={8,48,88,128} := by
  decide +kernel

theorem six_witness_card :
    (sixWitnessRow 31 ∪ sixWitnessRow 37 ∪ sixWitnessRow 43 ∪ sixWitnessRow 28 ∪
      sixWitnessRow 34 ∪ sixWitnessRow 40).card=15 := by decide +kernel


/-- Exact seam counterexample: the reflected half-open middle is reversed,
so retaining the old convention would discard the lower reflected mark. -/
theorem reflection_middle_boundary_control :
    (((witnessRow 6).image (fun n : ℕ => 76-n)).filter (fun n => 34<n ∧ n≤42))={40} ∧
    (((witnessRow 6).image (fun n : ℕ => 76-n)).filter (fun n => 34≤n ∧ n<42))={34,40} := by
  decide +kernel

#print axioms reflection_middle_boundary_control
#print axioms FullRow.three_of_lt
#print axioms rectangle23_corners_card_label_bound
#print axioms window_corners
#print axioms window_step_triples
#print axioms rectangle23_window_pair_bound_of_normalized
#print axioms reflectMark_injective
#print axioms FullRow.reflect
#print axioms rectangle32_window_pair_bound_of_normalized
#print axioms castNatRow_full
#print axioms castNatRow_card
#print axioms castNatRow_subset
#print axioms nat_rectangle_cast
#print axioms nat_window_rows_cast
#print axioms nat_window_rectangle23_no_deficit_of_normalized
#print axioms nat_window_rectangle32_no_deficit_of_normalized
#print axioms six_witness_rows
#print axioms six_witness_card
end Tyler650
