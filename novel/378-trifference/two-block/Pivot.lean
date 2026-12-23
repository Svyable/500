import Board

namespace Trifference.ThreeBlock.Matrix
open Finset
open scoped Classical
set_option autoImplicit false

variable {Y : Type*} {X : Type} {t : Finset Y} {a b c : Y → X}

structure Linear (t : Finset Y) (a b c : Y → X) : Prop where
  ab : ∀ x ∈ t, ∀ y ∈ t, a x = a y → b x = b y → x = y
  ac : ∀ x ∈ t, ∀ y ∈ t, a x = a y → c x = c y → x = y
  bc : ∀ x ∈ t, ∀ y ∈ t, b x = b y → c x = c y → x = y
  cycle : ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, a x = a y → b y = b z → c z = c x → x = y

theorem Linear.flip (H : Linear t a b c) : Linear t a c b := by
  refine ⟨H.ac,H.ab,fun x hx y hy i j => H.bc x hx y hy j i,?_⟩
  intro x hx y hy z hz i j k
  exact (H.cycle y hy x hx z hz i.symm k.symm j.symm).symm

theorem Linear.rotate (H : Linear t a b c) : Linear t b c a := by
  refine ⟨H.bc,fun x hx y hy i j => H.ab x hx y hy j i,
    fun x hx y hy i j => H.ac x hx y hy j i,?_⟩
  intro x hx y hy z hz i j k
  have e := H.cycle z hz x hx y hy k i j
  subst z
  exact H.bc x hx y hy i j.symm

def Tables := ∀ d : ℕ, 2 ≤ d → d ≤ 5 → ∃ cert, covers d cert = true

def Allowed (d m w : ℕ) : Prop :=
  m < (if d ≤ 3 then d+13 else d+12) ∨
    ((d = 4 ∧ m = 16 ∨ d = 5 ∧ (m = 17 ∨ m = 18)) ∧ w ≤ limit d m)

theorem transfer (tables : Tables) (H : Linear t a b c)
    (u o : Finset Y) (B C T : Finset X)
    (hu : ∀ x ∈ u, x ∈ t ∧ a x ∈ T ∧ b x ∈ B ∧ c x ∈ C)
    (ho : ∀ x ∈ o, x ∈ t ∧ a x ∈ T ∧ b x ∉ B ∧ c x ∈ C)
    (dims : B.card + C.card = 10) (nine : T.card = 9)
    (lo : 2 ≤ B.card) (hi : B.card ≤ 5) : Allowed B.card u.card o.card := by
  classical
  let e := B.equivFin
  let g (x : Y) := if h : b x ∈ B then (e ⟨b x,h⟩).val else 0
  have gi (x : Y) (hx : x ∈ u) (y : Y) (hy : y ∈ u) (eq : g x = g y) :
      b x = b y := by
    simp only [g,dite_eq_left (hu x hx).2.2.1,dite_eq_left (hu y hy).2.2.1] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  have board : Board B.card u o a g c C T := by
    refine ⟨by omega,nine,?_,fun x hx => (hu x hx).2.2.2,fun x hx => (hu x hx).2.1,
      fun x hx => (ho x hx).2.2.2,fun x hx => (ho x hx).2.1,?_,?_,?_,?_,?_⟩
    · intro x hx
      simp only [g,dite_eq_left (hu x hx).2.2.1]
      exact Fin.isLt _
    · intro x hx y hy p q
      exact H.bc x (hu x hx).1 y (hu y hy).1 (gi x hx y hy p) q
    · intro x hx y hy p q
      exact H.ab x (hu x hx).1 y (hu y hy).1 p (gi x hx y hy q)
    · intro x hx y hy z hz p q r
      exact H.cycle x (hu x hx).1 y (hu y hy).1 z (hu z hz).1 p (gi y hy z hz q) r
    · intro x hx y hy p q
      exact H.ac x (ho x hx).1 y (ho y hy).1 p q
    · intro x hx y hy z hz p q r
      have eq := H.cycle x (ho x hx).1 y (hu y hy).1 z (hu z hz).1 p (gi y hy z hz q) r
      exact (ho x hx).2.2.1 (eq.symm ▸ (hu y hy).2.2.1)
  exact board.bound (tables _ lo hi)

def Profile (d m w : ℕ) : Prop :=
  m ≤ 18 ∧ (m = 18 → d = 5 ∧ w = 0) ∧
  (m = 17 → d = 5 ∧ w ≤ 5) ∧ (d = 4 → m = 16 → w ≤ 8) ∧
  (d = 3 → m ≤ 15) ∧ (d = 2 → m ≤ 14) ∧ (d ≤ 1 → m ≤ 9)

theorem profile (tables : Tables) (H : Linear t a b c)
    (u o : Finset Y) (B C T : Finset X)
    (hu : ∀ x ∈ u, x ∈ t ∧ a x ∈ T ∧ b x ∈ B ∧ c x ∈ C)
    (ho : ∀ x ∈ o, x ∈ t ∧ a x ∈ T ∧ b x ∉ B ∧ c x ∈ C)
    (dims : B.card + C.card = 10) (nine : T.card = 9) :
    Profile B.card u.card o.card := by
  classical
  have area : u.card ≤ B.card * C.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun x => (b x,c x))
    · exact fun x hx => mem_product.mpr (hu x hx).2.2
    · exact fun x hx y hy e => H.bc x (hu x hx).1 y (hu y hy).1
        (congrArg Prod.fst e) (congrArg Prod.snd e)
  unfold Profile
  by_cases l : B.card ≤ 1
  · have : B.card = 0 ∨ B.card = 1 := by omega
    rcases this with h|h <;> rw [h] at area <;> simp only [zero_mul,one_mul] at area <;> omega
  by_cases r : C.card ≤ 1
  · have : C.card = 0 ∨ C.card = 1 := by omega
    rcases this with h|h <;> rw [h] at area <;> simp only [mul_zero,mul_one] at area <;> omega
  by_cases small : B.card ≤ 5
  · have M := transfer tables H u o B C T hu ho dims nine (by omega) small
    unfold Allowed limit at M
    split_ifs at M <;> omega
  · have M := transfer tables H.flip u ∅ C B T
      (fun x hx => ⟨(hu x hx).1,(hu x hx).2.1,(hu x hx).2.2.2,(hu x hx).2.2.1⟩)
      (by simp) (by omega) nine (by omega) (by omega)
    unfold Allowed at M
    split_ifs at M <;> omega

private theorem arithmetic {m d u v w : ℕ} (A : Profile d u w) (B : Profile d v w)
    (count : m ≤ d + u + v + w) :
    (42 ≤ m → u ≤ 17) ∧ (45 ≤ m → u + v ≤ d + 27) := by
  unfold Profile at A B
  have first : 42 ≤ m → u ≤ 17 := by omega
  have second : 42 ≤ m → v ≤ 17 := by omega
  constructor
  · exact first
  intro large
  have x : u ≤ 16 := by omega
  have y : v ≤ 16 := by omega
  omega


private theorem leg (H : Linear t a b c) (i : X) :
    let r := t.filter fun x => a x = i
    let u := t.filter fun x => a x ≠ i ∧ b x ∈ r.image b
    (r.image b).card = r.card ∧
    (∀ x ∈ u, c x ∉ r.image c) ∧
    (∑ x ∈ r, (fiber t b x).card) ≤ r.card + u.card := by
  classical
  intro r u
  have inj : Set.InjOn b ↑r := by
    intro x hx y hy p
    obtain ⟨xt,xi⟩ := mem_filter.mp hx
    obtain ⟨yt,yi⟩ := mem_filter.mp hy
    exact H.ab x xt y yt (xi.trans yi.symm) p
  refine ⟨card_image_of_injOn inj,?_,?_⟩
  · intro x hx hx'
    obtain ⟨xt,xi,xb⟩ := mem_filter.mp hx
    obtain ⟨y,hy,yb⟩ := mem_image.mp xb
    obtain ⟨z,hz,zc⟩ := mem_image.mp hx'
    obtain ⟨yt,yi⟩ := mem_filter.mp hy
    obtain ⟨zt,zi⟩ := mem_filter.mp hz
    have eq := H.cycle z zt y yt x xt (zi.trans yi.symm) yb zc.symm
    subst z
    exact xi ((H.bc y yt x xt yb zc) ▸ yi)
  · have sub : t.filter (fun x => b x ∈ r.image b) ⊆ r ∪ u := by
      intro x hx
      obtain ⟨xt,xb⟩ := mem_filter.mp hx
      by_cases xi : a x = i
      · exact mem_union_left _ (mem_filter.mpr ⟨xt,xi⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨xt,xi,xb⟩)
    have E := sum_card_fiberwise_eq_card_filter t (r.image b) b
    rw [sum_image inj] at E
    exact E.le.trans ((card_le_card sub).trans (card_union_le _ _))

theorem localCaps [Fintype X] (q : Fintype.card X = 10) (tables : Tables) (H : Linear t a b c) :
    LocalCaps t a b c := by
  classical
  intro i r L R
  let B := r.image b
  let C := r.image c
  let T := (univ : Finset X).erase i
  let u := t.filter fun x => a x ≠ i ∧ b x ∈ B
  let v := t.filter fun x => a x ≠ i ∧ c x ∈ C
  let o := t.filter fun x => a x ≠ i ∧ b x ∉ B ∧ c x ∉ C
  obtain ⟨bs,ex,Lb⟩ := leg H i
  obtain ⟨cs,ey,Rb⟩ := leg H.flip i
  have bsize : B.card = r.card := bs
  have csize : C.card = r.card := cs
  have dims (D E : Finset X) (de : D.card = E.card) : D.card + Eᶜ.card = 10 := by
    rw [de,card_add_card_compl,q]
  have nine : T.card = 9 := by simp [T,q]
  have A : Profile r.card u.card o.card := by
    rw [← bsize]
    apply profile tables H u o B Cᶜ T _ _ (dims B C (bsize.trans csize.symm)) nine
    · intro x hx
      obtain ⟨xt,xi,xb⟩ := mem_filter.mp hx
      exact ⟨xt,mem_erase.mpr ⟨xi,mem_univ _⟩,xb,mem_compl.mpr (ex x hx)⟩
    · intro x hx
      obtain ⟨xt,xi,xb,xc⟩ := mem_filter.mp hx
      exact ⟨xt,mem_erase.mpr ⟨xi,mem_univ _⟩,xb,mem_compl.mpr xc⟩
  have D : Profile r.card v.card o.card := by
    rw [← csize]
    apply profile tables H.flip v o C Bᶜ T _ _ (dims C B (csize.trans bsize.symm)) nine
    · intro x hx
      obtain ⟨xt,xi,xc⟩ := mem_filter.mp hx
      exact ⟨xt,mem_erase.mpr ⟨xi,mem_univ _⟩,xc,mem_compl.mpr (ey x hx)⟩
    · intro x hx
      obtain ⟨xt,xi,xb,xc⟩ := mem_filter.mp hx
      exact ⟨xt,mem_erase.mpr ⟨xi,mem_univ _⟩,xc,mem_compl.mpr xb⟩
  have cover : t ⊆ r ∪ u ∪ v ∪ o := by
    intro x hx
    simp only [mem_union,u,v,o,mem_filter,hx,true_and]
    by_cases xi : a x = i
    · exact .inl (.inl (.inl (mem_filter.mpr ⟨hx,xi⟩)))
    by_cases xb : b x ∈ B
    · exact .inl (.inl (.inr ⟨xi,xb⟩))
    by_cases xc : c x ∈ C
    · exact .inl (.inr ⟨xi,xc⟩)
    exact .inr ⟨xi,xb,xc⟩
  have count : t.card ≤ r.card + u.card + v.card + o.card := by
    have h₁ := card_union_le r u
    have h₂ := card_union_le (r ∪ u) v
    have h₃ := card_union_le (r ∪ u ∪ v) o
    have := card_le_card cover
    omega
  change L ≤ r.card + u.card at Lb
  change R ≤ r.card + v.card at Rb
  have := arithmetic A D count
  omega

end Trifference.ThreeBlock.Matrix
