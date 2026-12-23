import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Finset
namespace TwoSpares
variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem move (X Y : Finset α) (h : X.card = Y.card) :
    ∃ σ : Equiv.Perm α, X.map σ.toEmbedding = Y := by
  have hc : Fintype.card {x // x ∈ X} = Fintype.card {x // x ∈ Y} := by simpa
  let e := Fintype.equivOfCardEq hc
  let f : {x // x ∉ X} ≃ {x // x ∉ Y} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc])
  refine ⟨Equiv.subtypeCongr e f, eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  change Equiv.subtypeCongr e f b ∈ Y
  simp [Equiv.subtypeCongr, Equiv.sumCompl, hb]

abbrev layer (α : Type*) [Fintype α] (k : ℕ) := (univ : Finset α).powersetCard k

private theorem average (w : Finset α → ℕ) {k : ℕ} {X : Finset α} (hx : X.card = k) :
    (Fintype.card α).choose k * (∑ σ : Equiv.Perm α, w (X.map σ.toEmbedding)) =
    Fintype.card (Equiv.Perm α) * ∑ Y ∈ layer α k, w Y := by
  have same : ∀ Y ∈ layer α k, (∑ σ : Equiv.Perm α, w (Y.map σ.toEmbedding)) =
      ∑ σ : Equiv.Perm α, w (X.map σ.toEmbedding) := by
    intro Y hy
    obtain ⟨τ,rfl⟩ := move X Y (hx.trans (mem_powersetCard.mp hy).2.symm)
    simp only [map_map]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm α => w (X.map σ.toEmbedding))
  have perm : ∀ σ : Equiv.Perm α, (∑ Y ∈ layer α k, w (Y.map σ.toEmbedding)) =
      ∑ Y ∈ layer α k, w Y := by
    intro σ
    have hi : (layer α k).image (fun Y => Y.map σ.toEmbedding) = layer α k := by
      refine eq_of_subset_of_card_le ?_ (le_of_eq (card_image_of_injective _
        (map_injective σ.toEmbedding)).symm)
      intro Z hz
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hy).2]⟩
    conv => rhs; rw [← hi, sum_image (map_injective σ.toEmbedding).injOn]
  have hh := sum_congr (s₁ := layer α k) rfl same
  rw [sum_comm, sum_congr rfl (fun σ _ => perm σ)] at hh
  simpa [layer] using hh.symm

section Local
omit [Fintype α]
variable (E : Finset (Finset α))

/-- A disjoint pair with an exchange available at either end. -/
def Marked (e : Finset α) : Prop :=
  ∃ (X Y : Finset α) (x y : α), e = insert x X ∧ x ∉ X ∧ y ∉ Y ∧
    Disjoint e (insert y Y) ∧ insert y Y ∈ E ∧ (insert y X ∈ E ∨ insert x Y ∈ E)

open Classical in
noncomputable def price (e : Finset α) : ℕ :=
  if e ∈ E then (if Marked E e then 1 else 2) else 0

private theorem diagonal {X Y : Finset α} {x y : α}
    (hx : x ∉ X) (hy : y ∉ Y) (hd : Disjoint (insert x X) (insert y Y))
    (hs : insert y X ∈ E ∨ insert x Y ∈ E) :
    price E (insert x X) + price E (insert y Y) ≤ 2 := by
  by_cases h : insert x X ∈ E ∧ insert y Y ∈ E
  · have a : Marked E (insert x X) := ⟨X,Y,x,y,rfl,hx,hy,hd,h.2,hs⟩
    have b : Marked E (insert y Y) := ⟨Y,X,y,x,rfl,hy,hx,hd.symm,h.1,hs.symm⟩
    simp [price, h.1, h.2, a, b]
  unfold price
  split_ifs <;> first | omega | tauto

private def Clean (x y : α) (X : Finset α) := x ∉ X ∧ y ∉ X

private theorem pair {X Y : Finset α} {x y : α} (hne : x ≠ y)
    (hx : Clean x y X) (hy : Clean x y Y) (hd : Disjoint X Y) :
    price E (insert x X) + price E (insert y X) +
    (price E (insert x Y) + price E (insert y Y)) ≤ 4 := by
  by_cases h : (insert x X ∈ E ∧ insert y X ∈ E) ∨ (insert x Y ∈ E ∧ insert y Y ∈ E)
  · have a := diagonal E hx.1 hy.2 (by
      simp [disjoint_insert_left, disjoint_insert_right, hne.symm, hy.1, hx.2, hd])
      (by tauto)
    have b := diagonal E hx.2 hy.1 (by
      simp [disjoint_insert_left, disjoint_insert_right, hne, hy.2, hx.1, hd])
      (by tauto)
    omega
  have single (X : Finset α) (h : ¬(insert x X ∈ E ∧ insert y X ∈ E)) :
      price E (insert x X) + price E (insert y X) ≤ 2 := by
    unfold price
    split_ifs <;> first | omega | tauto
  exact Nat.add_le_add (single X (fun a => h (.inl a))) (single Y (fun a => h (.inr a)))
end Local

variable (A B E : Finset (Finset α))

/-- The two singleton-centre links and the edges avoiding both centres. -/
def Compatible : Prop :=
  ∀ e ∈ E, ∀ X ∈ A, ∀ Y ∈ B, Disjoint e X → Disjoint e Y → Disjoint X Y → False

def loss (X : Finset α) : ℕ := (if X ∈ A then 0 else 1) + (if X ∈ B then 0 else 1)

omit [Fintype α] in
private theorem cross (h : Compatible A B E) {e X Y : Finset α} (he : e ∈ E)
    (hx : Disjoint e X) (hy : Disjoint e Y) (hd : Disjoint X Y) :
    2 ≤ loss A B X + loss A B Y := by
  have a := fun ha hb => h e he X ha Y hb hx hy hd
  have b := fun ha hb => h e he Y ha X hb hy hx hd.symm
  unfold loss
  split_ifs <;> first | omega | tauto

omit [Fintype α] in
private theorem frame (h : Compatible A B E) {X Y Z : Finset α} {x y : α}
    (hne : x ≠ y) (hx : Clean x y X) (hy : Clean x y Y) (hz : Clean x y Z)
    (hxy : Disjoint X Y) (hyz : Disjoint Y Z) (hzx : Disjoint Z X) :
    price E (insert x X) + price E (insert y X) +
    (price E (insert x Y) + price E (insert y Y)) +
    (price E (insert x Z) + price E (insert y Z)) ≤
    2 * (loss A B X + loss A B Y + loss A B Z) := by
  have force (U V W : Finset α) (hv : Clean x y V) (hw : Clean x y W)
      (a : Disjoint U V) (b : Disjoint U W) (c : Disjoint V W) :
      price E (insert x U) + price E (insert y U) = 0 ∨ 2 ≤ loss A B V + loss A B W := by
    by_cases ex : insert x U ∈ E
    · exact .inr (cross A B E h ex (disjoint_insert_left.mpr ⟨hv.1,a⟩)
        (disjoint_insert_left.mpr ⟨hw.1,b⟩) c)
    by_cases ey : insert y U ∈ E
    · exact .inr (cross A B E h ey (disjoint_insert_left.mpr ⟨hv.2,a⟩)
        (disjoint_insert_left.mpr ⟨hw.2,b⟩) c)
    exact .inl (by simp [price, ex, ey])
  have d := force X Y Z hy hz hxy hzx.symm hyz
  have e := force Y Z X hz hx hyz hxy.symm hzx
  have f := force Z X Y hx hy hzx hyz.symm hxy
  have a := pair E hne hx hy hxy
  have b := pair E hne hy hz hyz
  have c := pair E hne hz hx hzx
  omega

omit [Fintype α] in
private theorem cut (S : Finset α) (k n : ℕ) (h : S.card = k + n) :
    ∃ X T : Finset α, X ⊆ S ∧ T ⊆ S ∧ X.card = k ∧ T.card = n ∧ Disjoint X T := by
  obtain ⟨X,hx,hk⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
  exact ⟨X,S \ X,hx,sdiff_subset,hk,by rw [card_sdiff_of_subset hx]; omega,
    disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)⟩

private theorem ratio (k : ℕ) : (3*k+2).choose (k+1) = 2 * (3*k+2).choose k := by
  have h := Nat.add_one_mul_choose_eq (3*k+2) k
  rw [Nat.choose_succ_succ] at h
  apply Nat.mul_right_cancel (Nat.succ_pos k)
  simp only [Nat.succ_eq_add_one] at h
  conv at h => rhs; rw [Nat.add_mul]
  apply Nat.add_left_cancel (n := (3*k+2).choose k * (k+1))
  simp only [Nat.succ_eq_add_one]
  rw [← h]
  ring

theorem weighted {k : ℕ} (hn : Fintype.card α = 3*k+2) (h : Compatible A B E) :
    (∑ e ∈ layer α (k+1), price E e) ≤ 2 * ∑ X ∈ layer α k, loss A B X := by
  obtain ⟨X,S,_,_,cx,cs,dx⟩ := cut (univ : Finset α) k (2*k+2) (by rw [card_univ,hn]; omega)
  obtain ⟨Y,T,ys,ts,cy,ct,dy⟩ := cut S k (k+2) (by omega)
  obtain ⟨Z,U,zt,ut,cz,cu,dz⟩ := cut T k 2 ct
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp cu
  have clean (W : Finset α) (d : Disjoint W {x,y}) : Clean x y W := by
    simpa [Clean,disjoint_insert_left] using d.symm
  have hx := clean X (dx.mono_right (ut.trans ts))
  have hy := clean Y (dy.mono_right ut)
  have hz := clean Z dz
  have localSum (σ : Equiv.Perm α) :=
    frame A B E h (σ.injective.ne ne)
      (X := X.map σ.toEmbedding) (Y := Y.map σ.toEmbedding) (Z := Z.map σ.toEmbedding)
      (by simpa [Clean] using hx) (by simpa [Clean] using hy) (by simpa [Clean] using hz)
      ((disjoint_map _).mpr (dx.mono_right ys))
      ((disjoint_map _).mpr (dy.mono_right zt))
      ((disjoint_map _).mpr (dx.mono_right (zt.trans ts)).symm)
  have hh := sum_le_sum (s := univ) (fun σ _ => localSum σ)
  simp only [sum_add_distrib, ← mul_sum] at hh
  have calcRow (W : Finset α) (cw : W.card = k) (z : α) (hw : z ∉ W) :
      (2 * (Fintype.card α).choose k) *
        (∑ σ : Equiv.Perm α, price E (insert (σ z) (W.map σ.toEmbedding))) =
      Fintype.card (Equiv.Perm α) * ∑ e ∈ layer α (k+1), price E e := by
    simpa [hn, ratio] using average (price E) (X := insert z W) (k := k+1)
      (by rw [card_insert_of_notMem hw,cw])
  have total := Nat.mul_le_mul_left (2 * (Fintype.card α).choose k) hh
  simp only [Nat.mul_add, calcRow X cx x hx.1, calcRow X cx y hx.2,
    calcRow Y cy x hy.1, calcRow Y cy y hy.2, calcRow Z cz x hz.1, calcRow Z cz y hz.2] at total
  have dl (W : Finset α) (cw : W.card = k) :
      2 * (Fintype.card α).choose k * (2 * ∑ σ : Equiv.Perm α, loss A B (W.map σ.toEmbedding)) =
      4 * (Fintype.card (Equiv.Perm α) * ∑ t ∈ layer α k, loss A B t) := by
    rw [← average (loss A B) cw]
    ring
  rw [dl X cx, dl Y cy, dl Z cz] at total
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card (Equiv.Perm α)) _ Fintype.card_pos
  rw [Nat.mul_left_comm]
  omega

open Classical in
noncomputable def markedEdges := E.filter (Marked E)

/-- Each unit of excess over the two-star forces two distinct exchange endpoints. -/
theorem excess {k : ℕ} (hn : Fintype.card α = 3*k+2) (h : Compatible A B E)
    (a : A ⊆ layer α k) (b : B ⊆ layer α k) (e : E ⊆ layer α (k+1)) :
    2 * (A.card + B.card + E.card) ≤ 4 * (3*k+2).choose k + (markedEdges E).card := by
  classical
  have count (S L : Finset (Finset α)) (hs : S ⊆ L) :
      (∑ X ∈ L, if X ∈ S then 1 else 0 : ℕ) = S.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hs, Nat.cast_id]
  have cost : (∑ X ∈ layer α k, loss A B X) + A.card + B.card = 2 * (3*k+2).choose k := by
    rw [← count A _ a, ← count B _ b, ← sum_add_distrib, ← sum_add_distrib]
    have aux (X : Finset α) : loss A B X + (if X ∈ A then 1 else 0) +
        (if X ∈ B then 1 else 0) = 2 := by unfold loss; split_ifs <;> decide
    simp [aux,layer,hn,Nat.mul_comm]
  have val : (∑ X ∈ layer α (k+1), price E X) + (markedEdges E).card = 2 * E.card := by
    rw [← count (markedEdges E) _ ((filter_subset _ _).trans e), ← count E _ e,
      ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro X _
    by_cases ex : X ∈ E <;> by_cases m : Marked E X <;> simp [price,markedEdges,ex,m]
  have := weighted A B E hn h
  omega

section Ground
omit [Fintype α]
variable (V : Finset α) (p q : α) (F : Finset (Finset α))

def NoThree : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, Disjoint e f → Disjoint e g → Disjoint f g → False

def liftSet (X : Finset ↥V) := X.map (Function.Embedding.subtype (· ∈ V))

def outside (k : ℕ) := (layer ↥V (k+1)).filter (fun X => liftSet V X ∈ F)

private theorem represent {X : Finset α} {k : ℕ} (hx : X ⊆ V) (hc : X.card = k) :
    ∃ T ∈ layer ↥V k, liftSet V T = X := by
  have h : liftSet V (X.subtype (· ∈ V)) = X := subtype_map_of_mem (fun _ a => hx a)
  refine ⟨_,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,h⟩
  have he := congrArg Finset.card h
  rw [liftSet,card_map] at he
  exact he.trans hc

omit [DecidableEq α] in
private theorem avoid {a : α} (ha : a ∉ V) (X : Finset ↥V) : a ∉ liftSet V X := by
  intro h
  obtain ⟨z,_,rfl⟩ := mem_map.mp h
  exact ha z.property

/- All (k−1)-tails ruled out by two disjoint outside edges, counted once. -/
open Classical in
noncomputable def blocked (k : ℕ) :=
  (layer ↥V (k-1)).filter fun T =>
    ∃ e ∈ outside V F k, ∃ f ∈ outside V F k, Disjoint e f ∧ Disjoint e T ∧ Disjoint f T

/-- We can discard arbitrary exceptions before measuring exchange endpoints,
while still charging every blocked double-centre edge of the original family. -/
theorem recovery {k : ℕ} (hk : 0 < k) (hn : V.card = 3*k+2)
    (hp : p ∉ V) (hq : q ∉ V) (ne : p ≠ q)
    (uniform : F ⊆ (insert p (insert q V)).powersetCard (k+1)) (free : NoThree F)
    (U : Finset (Finset ↥V)) (hu : U ⊆ outside V F k) :
    2 * (F.card + (blocked V F k).card) ≤ 2 * (2 * V.card.choose k + V.card.choose (k-1)) +
      2 * ((outside V F k) \ U).card + (markedEdges U).card := by
  let L := layer ↥V k
  let P := fun X => insert p (liftSet V X)
  let Q := fun X => insert q (liftSet V X)
  let A := L.filter (fun X => P X ∈ F)
  let B := L.filter (fun X => Q X ∈ F)
  let E := outside V F k
  let D := layer ↥V (k-1) \ blocked V F k
  let R := fun X => insert p (Q X)
  have comp : Compatible A B E := by
    intro e he X hx Y hy a b c
    apply free _ (mem_filter.mp he).2 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
    · exact disjoint_insert_right.mpr ⟨avoid V hp e, (disjoint_map _).mpr a⟩
    · exact disjoint_insert_right.mpr ⟨avoid V hq e, (disjoint_map _).mpr b⟩
    · exact disjoint_insert_left.mpr ⟨by simp [Q,ne,avoid V hp Y],
        disjoint_insert_right.mpr ⟨avoid V hq X, (disjoint_map _).mpr c⟩⟩
  have bound := excess A B U (k := k) (by simpa using hn) (fun e he => comp e (hu he))
    (filter_subset _ _) (filter_subset _ _) (hu.trans (filter_subset _ _))
  have available (T : Finset ↥V) (ht : T ∈ layer ↥V (k-1)) (et : R T ∈ F) : T ∈ D := by
    classical
    refine mem_sdiff.mpr ⟨ht,fun hb => ?_⟩
    obtain ⟨_,a,ha,b,hb,d,da,db⟩ := mem_filter.mp hb
    have sep (W : Finset ↥V) (dw : Disjoint W T) : Disjoint (liftSet V W) (R T) :=
      disjoint_insert_right.mpr ⟨avoid V hp W,disjoint_insert_right.mpr
        ⟨avoid V hq W,(disjoint_map _).mpr dw⟩⟩
    exact free _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 _ et
      ((disjoint_map _).mpr d) (sep a da) (sep b db)
  have cover : F ⊆ ((A.image P ∪ B.image Q) ∪ E.image (liftSet V)) ∪ D.image R := by
    intro e he
    obtain ⟨sub,ce⟩ := mem_powersetCard.mp (uniform he)
    have mem : ∀ z ∈ e, z = p ∨ z = q ∨ z ∈ V := by
      intro z hz
      simpa using sub hz
    simp only [mem_union]
    by_cases a : p ∈ e
    · by_cases b : q ∈ e
      · have b' : q ∈ e.erase p := mem_erase.mpr ⟨ne.symm,b⟩
        obtain ⟨T,ht,eq⟩ := represent V (X := (e.erase p).erase q) (k := k-1)
          (by intro z hz; simp only [mem_erase] at hz; exact ((mem z hz.2.2).resolve_left hz.2.1).resolve_left hz.1)
          (by rw [card_erase_of_mem b',card_erase_of_mem a,ce]; omega)
        have et : R T = e := by simp only [R,Q,eq,insert_erase b',insert_erase a]
        exact .inr (mem_image.mpr ⟨T,available T ht (et.symm ▸ he),et⟩)
      obtain ⟨T,ht,eq⟩ := represent V (X := e.erase p) (k := k)
        (by intro z hz; obtain ⟨n,m⟩ := mem_erase.mp hz
            exact ((mem z m).resolve_left n).resolve_left (by rintro rfl; contradiction))
        (by rw [card_erase_of_mem a,ce]; omega)
      have et : P T = e := by rw [show P T = insert p (liftSet V T) from rfl,eq,insert_erase a]
      exact .inl (.inl (.inl (mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,et.symm ▸ he⟩,et⟩)))
    by_cases b : q ∈ e
    · obtain ⟨T,ht,eq⟩ := represent V (X := e.erase q) (k := k)
        (by intro z hz; obtain ⟨n,m⟩ := mem_erase.mp hz
            exact ((mem z m).resolve_left (by rintro rfl; contradiction)).resolve_left n)
        (by rw [card_erase_of_mem b,ce]; omega)
      have et : Q T = e := by simp only [Q,eq,insert_erase b]
      exact .inl (.inl (.inr (mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,et.symm ▸ he⟩,et⟩)))
    obtain ⟨T,ht,eq⟩ := represent V (X := e)
      (by intro z hz; specialize mem z hz; rcases mem with rfl|rfl|m <;> first | contradiction | assumption) ce
    exact .inl (.inr (mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,eq.symm ▸ he⟩,eq⟩))
  have size : F.card ≤ A.card + B.card + E.card + D.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)) card_image_le)) card_image_le))
  have cd : D.card + (blocked V F k).card = V.card.choose (k-1) := by
    unfold D
    rw [card_sdiff_add_card_eq_card (show blocked V F k ⊆ layer ↥V (k-1) from filter_subset _ _)]
    simp [layer]
  have ce : (E \ U).card + U.card = E.card := card_sdiff_add_card_eq_card hu
  rw [← hn] at bound
  change 2 * (F.card + _) ≤ _ + 2 * (E \ U).card + _
  omega

/-- Rank k+1 on 3(k+1)+1 vertices. Both centres are arbitrary. -/
theorem two_spares {k : ℕ} (hk : 0 < k) (hn : V.card = 3*k+2)
    (hp : p ∉ V) (hq : q ∉ V) (ne : p ≠ q)
    (uniform : F ⊆ (insert p (insert q V)).powersetCard (k+1)) (free : NoThree F) :
    2 * F.card ≤ 2 * (2 * V.card.choose k + V.card.choose (k-1)) +
      (markedEdges (outside V F k)).card := by
  have b := recovery V p q F hk hn hp hq ne uniform free (outside V F k) (Subset.refl _)
  simp at b
  omega

def IntersectingOutside : Prop :=
  ∀ e ∈ F, e ⊆ V → ∀ f ∈ F, f ⊆ V → ¬ Disjoint e f

omit [DecidableEq α] in
private theorem inside (X : Finset ↥V) : liftSet V X ⊆ V := by
  intro a ha
  obtain ⟨x,_,rfl⟩ := mem_map.mp ha
  exact x.property

theorem intersecting_bound {k : ℕ} (hk : 0 < k) (hn : V.card = 3*k+2)
    (hp : p ∉ V) (hq : q ∉ V) (ne : p ≠ q)
    (uniform : F ⊆ (insert p (insert q V)).powersetCard (k+1)) (free : NoThree F)
    (inter : IntersectingOutside V F) :
    F.card ≤ 2 * V.card.choose k + V.card.choose (k-1) := by
  classical
  have empty : markedEdges (outside V F k) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨mem,_,Y,_,y,_,_,_,d,g,_⟩ := mem_filter.mp he
    exact inter _ (mem_filter.mp mem).2 (inside V e) _ (mem_filter.mp g).2
      (inside V (insert y Y)) ((disjoint_map _).mpr d)
  have bound := two_spares V p q F hk hn hp hq ne uniform free
  rw [empty,card_empty] at bound
  omega

def stars (k : ℕ) := (insert p (insert q V)).powersetCard (k+1) \ V.powersetCard (k+1)

theorem sharp {k : ℕ} (hk : 0 < k) (hp : p ∉ V) (hq : q ∉ V) (ne : p ≠ q) :
    stars V p q k ⊆ (insert p (insert q V)).powersetCard (k+1) ∧
    NoThree (stars V p q k) ∧ IntersectingOutside V (stars V p q k) ∧
    (stars V p q k).card = 2 * V.card.choose k + V.card.choose (k-1) := by
  have out (e) (he : e ∈ stars V p q k) : ¬ e ⊆ V := fun sub =>
    (mem_sdiff.mp he).2 (mem_powersetCard.mpr ⟨sub,(mem_powersetCard.mp (mem_sdiff.mp he).1).2⟩)
  have hit (e) (he : e ∈ stars V p q k) : p ∈ e ∨ q ∈ e := by
    by_contra h
    apply out e he
    intro z hz
    have zz := (mem_powersetCard.mp (mem_sdiff.mp he).1).1 hz
    simp only [mem_insert] at zz
    rcases zz with rfl|rfl|m
    · exact (h (.inl hz)).elim
    · exact (h (.inr hz)).elim
    exact m
  refine ⟨sdiff_subset,?_,fun e he s => (out e he s).elim,?_⟩
  · intro e he f hf g hg a b c
    rw [disjoint_left] at a b c
    rcases hit e he with h|h <;> rcases hit f hf with i|i <;> rcases hit g hg with j|j <;>
      first | exact a h i | exact b h j | exact c i j
  · have sub : V.powersetCard (k+1) ⊆ (insert p (insert q V)).powersetCard (k+1) := by
      intro e he
      obtain ⟨s,t⟩ := mem_powersetCard.mp he
      exact mem_powersetCard.mpr ⟨s.trans ((subset_insert _ _).trans (subset_insert _ _)),t⟩
    rw [stars,card_sdiff_of_subset sub,card_powersetCard,card_powersetCard,
        card_insert_of_notMem (by simp [ne,hp]),card_insert_of_notMem hq]
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      omega

theorem blocked_lower {k : ℕ} (hk : 0 < k) (hn : V.card = 3*k+2)
    {e f : Finset ↥V} (he : e ∈ outside V F k) (hf : f ∈ outside V F k)
    (d : Disjoint e f) : k ≤ (blocked V F k).card := by
  classical
  let Z := (univ : Finset ↥V) \ (e ∪ f)
  have cz : Z.card = k := by
    have ce := (mem_powersetCard.mp (mem_filter.mp he).1).2
    have cf := (mem_powersetCard.mp (mem_filter.mp hf).1).2
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint d,
      card_univ,Fintype.card_coe,hn,ce,cf]
    omega
  have sub : Z.powersetCard (k-1) ⊆ blocked V F k := by
    intro T ht
    obtain ⟨s,c⟩ := mem_powersetCard.mp ht
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,c⟩,e,he,f,hf,d,
      disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (s b)).2 (mem_union_left _ a)),
      disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (s b)).2 (mem_union_right _ a))⟩
  have b := card_le_card sub
  rw [card_powersetCard,cz,Nat.choose_symm hk,Nat.choose_one_right] at b
  exact b

/-- A cover of the exchanges by at most r−1 exceptional outside edges suffices. -/
theorem small_cover {k : ℕ} (hk : 0 < k) (hn : V.card = 3*k+2)
    (hp : p ∉ V) (hq : q ∉ V) (ne : p ≠ q)
    (uniform : F ⊆ (insert p (insert q V)).powersetCard (k+1)) (free : NoThree F)
    (U : Finset (Finset ↥V)) (hu : U ⊆ outside V F k)
    (small : ((outside V F k) \ U).card ≤ k) (clean : markedEdges U = ∅) :
    F.card ≤ 2 * V.card.choose k + V.card.choose (k-1) := by
  classical
  by_cases h : markedEdges (outside V F k) = ∅
  · have b := two_spares V p q F hk hn hp hq ne uniform free
    rw [h,card_empty] at b
    omega
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨ee,_,Y,_,y,_,_,_,d,g,_⟩ := mem_filter.mp he
  have lb := blocked_lower V F hk hn ee g d
  have b := recovery V p q F hk hn hp hq ne uniform free U hu
  rw [clean,card_empty] at b
  omega
end Ground
end TwoSpares

#print axioms TwoSpares.recovery
#print axioms TwoSpares.blocked_lower
#print axioms TwoSpares.small_cover
#print axioms TwoSpares.excess
#print axioms TwoSpares.two_spares
#print axioms TwoSpares.intersecting_bound
#print axioms TwoSpares.sharp
