import Spares

/-! Stability for disjoint choices from labelled uniform layers. -/
open Finset
namespace Rainbow

variable {α ι : Type*} [DecidableEq α] [Fintype α] [DecidableEq ι]

def Frame (I : Finset ι) (k : ℕ) (X : ι → Finset α) : Prop :=
  (∀ i ∈ I, (X i).card = k) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (X i) (X j)

def Covers (I : Finset ι) (k t : ℕ) (w : ι → Finset α → ℕ) : Prop :=
  ∀ X, Frame I k X → t ≤ ∑ i ∈ I, w i (X i)

def cost (I : Finset ι) (k : ℕ) (w : ι → Finset α → ℕ) :=
  ∑ i ∈ I, ∑ X ∈ TwoSpares.layer α k, w i X

private abbrev N (α : Type*) [Fintype α] (k : ℕ) := (Fintype.card α).choose k
private abbrev P (α : Type*) [Fintype α] [DecidableEq α] := Fintype.card (Equiv.Perm α)

omit [Fintype α] in
private theorem pack (I : Finset ι) (k : ℕ) (S : Finset α) (h : I.card * k ≤ S.card) :
    ∃ X, Frame I k X ∧ ∀ i ∈ I, X i ⊆ S := by
  induction I using Finset.induction_on generalizing S with
  | empty => exact ⟨fun _ => ∅,by simp [Frame],by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul] at h
    obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
    obtain ⟨X,⟨cx,dx⟩,sx⟩ := ih (S \ T) (by rw [card_sdiff_of_subset sub]; omega)
    have d (j) (hj : j ∈ I) : Disjoint (X j) T :=
      disjoint_left.mpr fun _ a => (mem_sdiff.mp (sx j hj a)).2
    refine ⟨fun j => if j = i then T else X j,⟨?_,?_⟩,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | a
      · simp [ct]
      simp [show j ≠ i by rintro rfl; contradiction,cx j a]
    · intro j hj l hl ne
      by_cases a : j = i
      · subst j
        simpa [ne.symm] using (d l ((mem_insert.mp hl).resolve_left ne.symm)).symm
      have u := (mem_insert.mp hj).resolve_left a
      by_cases b : l = i
      · subst l
        simpa [a] using d j u
      simpa [a,b] using dx j u l ((mem_insert.mp hl).resolve_left b) ne
    · intro j hj
      dsimp only
      split
      · exact sub
      · rename_i ne
        exact (sx j ((mem_insert.mp hj).resolve_left ne)).trans sdiff_subset

variable {I : Finset ι} {k t : ℕ} {w : ι → Finset α → ℕ}
private def bill (I : Finset ι) (w : ι → Finset α → ℕ)
    (X : ι → Finset α) (σ : Equiv.Perm α) :=
  ∑ i ∈ I, w i ((X i).map σ.toEmbedding)

omit [DecidableEq ι] in
private theorem slack (h : Covers I k t w) {X : ι → Finset α} (f : Frame I k X) :
    N α k * (∑ σ : Equiv.Perm α, (bill I w X σ - t)) + P α * (N α k * t) =
      P α * cost I k w ∧ N α k * t ≤ cost I k w := by
  have a (σ : Equiv.Perm α) : t ≤ bill I w X σ :=
    h (fun i => (X i).map σ.toEmbedding)
      ⟨fun i hi => by rw [card_map,f.1 i hi],
       fun i hi j hj ne => (disjoint_map _).mpr (f.2 i hi j hj ne)⟩
  have b : N α k * (∑ σ : Equiv.Perm α, bill I w X σ) = P α * cost I k w := by
    simp only [bill,cost]
    rw [sum_comm,mul_sum,mul_sum]
    exact sum_congr rfl (fun i hi => TwoSpares.average (w i) (f.1 i hi))
  have c := sum_congr (s₁ := univ) rfl (fun σ _ => Nat.sub_add_cancel (a σ))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at c
  rw [← c,Nat.mul_add,Nat.mul_left_comm (N α k) (P α)] at b
  exact ⟨b,Nat.le_of_mul_le_mul_left (c := P α) (by omega) Fintype.card_pos⟩

theorem lower (h : Covers I k t w) (room : I.card * k ≤ Fintype.card α) :
    (Fintype.card α).choose k * t ≤ cost I k w := by
  obtain ⟨_,f,_⟩ := pack I k (univ : Finset α) (by simpa)
  exact (slack h f).2

variable {i : ι}

private def diff (g : Finset α → ℕ) (X Y : Finset α) :=
  ∑ σ : Equiv.Perm α, (g (X.map σ.toEmbedding) - g (Y.map σ.toEmbedding))

private theorem couple (h : Covers I k t w) (hi : i ∈ I)
    {X Y : Finset α} (cx : X.card = k) (cy : Y.card = k)
    (room : (I.erase i).card * k + (X ∪ Y).card ≤ Fintype.card α) :
    N α k * diff (w i) X Y ≤ P α * (cost I k w - N α k * t) := by
  obtain ⟨Z,f,s⟩ := pack (I.erase i) k (univ \ (X ∪ Y))
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  let put := fun (U : Finset α) j => if j = i then U else Z j
  have frame (U : Finset α) (cu : U.card = k) (sub : U ⊆ X ∪ Y) : Frame I k (put U) := by
    have d (j) (hj : j ∈ I) (ne : j ≠ i) : Disjoint (Z j) U :=
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp (s j (mem_erase.mpr ⟨ne,hj⟩) a)).2 (sub b)
    constructor
    · intro j hj
      by_cases a : j = i
      · simp [put,a,cu]
      simp [put,a,f.1 j (mem_erase.mpr ⟨a,hj⟩)]
    · intro j hj l hl ne
      by_cases a : j = i
      · subst j
        simpa [put,ne.symm] using (d l hl ne.symm).symm
      by_cases b : l = i
      · subst l
        simpa [put,a] using d j hj a
      simpa [put,a,b] using f.2 j (mem_erase.mpr ⟨a,hj⟩) l (mem_erase.mpr ⟨b,hl⟩) ne
  have fx := frame X cx subset_union_left
  have fy := frame Y cy subset_union_right
  have compare (σ : Equiv.Perm α) :
      w i (X.map σ.toEmbedding) - w i (Y.map σ.toEmbedding) ≤ bill I w (put X) σ - t := by
    have a : t ≤ bill I w (put Y) σ :=
      h (fun j => (put Y j).map σ.toEmbedding)
        ⟨fun j hj => by rw [card_map,fy.1 j hj],
          fun j hj l hl ne => (disjoint_map _).mpr (fy.2 j hj l hl ne)⟩
    have b (U : Finset α) : bill I w (put U) σ =
        (∑ j ∈ I.erase i, w j ((Z j).map σ.toEmbedding)) + w i (U.map σ.toEmbedding) := by
      unfold bill
      rw [← sum_erase_add _ _ hi]
      congr 1
      · exact sum_congr rfl fun j hj => by simp only [put,ite_eq_right (mem_erase.mp hj).1]
      · simp [put]
    rw [b] at a
    rw [b]
    omega
  apply (Nat.mul_le_mul_left _ (sum_le_sum (s := univ) (fun σ _ => compare σ))).trans
  rw [Nat.mul_sub]
  have := (slack h fx).1
  omega

/-- Move at most s points at a time. Each move costs at most the total slack. -/
private theorem path (h : Covers I k t w) (hi : i ∈ I)
    {s : ℕ} (room : I.card * k + s ≤ Fintype.card α)
    (d : ℕ) {X Y : Finset α} (cx : X.card = k) (cy : Y.card = k)
    (hd : (X \ Y).card ≤ d*s) :
    N α k * diff (w i) X Y ≤ d * (P α * (cost I k w - N α k * t)) := by
  induction d generalizing X with
  | zero =>
    have sub : X ⊆ Y := by
      by_contra hn
      have := card_pos.mpr (sdiff_nonempty.mpr hn)
      omega
    have eq := eq_of_subset_of_card_le sub (by omega)
    simp [eq,diff]
  | succ d ih =>
    let m := min s (X \ Y).card
    have e : (Y \ X).card = (X \ Y).card := by rw [card_sdiff,card_sdiff,inter_comm,cx,cy]
    obtain ⟨A,sa,ca⟩ := exists_subset_card_eq (s := X \ Y) (n := m) (min_le_right _ _)
    obtain ⟨B,sb,cb⟩ := exists_subset_card_eq (s := Y \ X) (n := m) (by rw [e]; exact min_le_right _ _)
    let Z := (X \ A) ∪ B
    have da : A ⊆ X := sa.trans sdiff_subset
    have db : Disjoint X B := disjoint_left.mpr (fun _ u v => (mem_sdiff.mp (sb v)).2 u)
    have cz : Z.card = k := by
      unfold Z
      rw [card_union_of_disjoint (db.mono_left sdiff_subset),card_sdiff_of_subset da,ca,cb]
      have := card_le_card da
      omega
    have hz : (Z \ Y).card ≤ d*s := by
      have sub : Z \ Y ⊆ (X \ Y) \ A := by
        intro a ha
        obtain ⟨u,v⟩ := mem_sdiff.mp ha
        rcases mem_union.mp u with p|p
        · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp p).1,v⟩,(mem_sdiff.mp p).2⟩
        exact (v (mem_sdiff.mp (sb p)).1).elim
      have l := card_le_card sub
      rw [card_sdiff_of_subset sa,ca] at l
      rw [Nat.succ_mul] at hd
      omega
    have step := couple h hi cx cz (by
      have u : X ∪ Z ⊆ X ∪ B := union_subset subset_union_left
        (union_subset (sdiff_subset.trans subset_union_left) subset_union_right)
      have b := (card_le_card u).trans (card_union_le X B)
      rw [← card_erase_add_one hi,Nat.add_mul,one_mul] at room
      omega)
    have tri : diff (w i) X Y ≤ diff (w i) X Z + diff (w i) Z Y := by
      unfold diff
      rw [← sum_add_distrib]
      exact sum_le_sum fun σ _ => by omega
    have z := Nat.mul_le_mul_left (N α k) tri
    rw [Nat.mul_add] at z
    rw [Nat.succ_mul]
    have := ih cz hz
    omega

/-- Total positive difference over ordered pairs in one layer. -/
def variation (k : ℕ) (g : Finset α → ℕ) :=
  ∑ X ∈ TwoSpares.layer α k, ∑ Y ∈ TwoSpares.layer α k, (g X - g Y)

/-- Quantitative stability. With s spare points take d = ⌈k/s⌉. -/
theorem stability (h : Covers I k t w) (hi : i ∈ I)
    {s d : ℕ} (room : I.card * k + s ≤ Fintype.card α) (steps : k ≤ d*s) :
    variation k (w i) ≤ d * (Fintype.card α).choose k *
      (cost I k w - (Fintype.card α).choose k * t) := by
  let L := TwoSpares.layer α k
  have fit : k ≤ Fintype.card α := by
    have := Nat.mul_le_mul_right k (card_pos.mpr ⟨i,hi⟩)
    omega
  obtain ⟨X,hx⟩ : L.Nonempty := powersetCard_nonempty.mpr (by rwa [card_univ])
  have cx := (mem_powersetCard.mp hx).2
  let g := fun U => ∑ Y ∈ L, (w i U - w i Y)
  have perm (σ : Equiv.Perm α) :
      (∑ Y ∈ L, (w i (X.map σ.toEmbedding) - w i (Y.map σ.toEmbedding))) =
      g (X.map σ.toEmbedding) := by
    have eq : L.image (fun Y => Y.map σ.toEmbedding) = L := by
      refine eq_of_subset_of_card_le ?_ (le_of_eq (card_image_of_injective _
        (map_injective σ.toEmbedding)).symm)
      intro Z hz
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
      exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp hy).2]⟩
    unfold g
    conv => rhs; rw [← eq,sum_image (map_injective σ.toEmbedding).injOn]
  have b := sum_le_sum (s := L) (fun Y hy =>
    path h hi room d cx (mem_powersetCard.mp hy).2
      ((card_le_card sdiff_subset).trans (cx.le.trans steps)))
  unfold diff at b
  rw [← mul_sum,sum_comm,sum_congr rfl (fun σ _ => perm σ),sum_const,nsmul_eq_mul,Nat.cast_id] at b
  have av := TwoSpares.average g cx
  rw [show L.card = N α k by simp [L,TwoSpares.layer,N]] at b
  change N α k * _ = P α * variation k (w i) at av
  rw [av] at b
  apply Nat.le_of_mul_le_mul_left (c := P α) _ Fintype.card_pos
  apply b.trans
  unfold N
  exact le_of_eq (by ring)

/-- A deletion set in each row. -/
def loss (D : ι → Finset (Finset α)) (i : ι) (X : Finset α) : ℕ :=
  if X ∈ D i then 1 else 0

omit [DecidableEq ι] in
theorem binary_variation (D : ι → Finset (Finset α)) (sub : D i ⊆ TwoSpares.layer α k) :
    variation k (loss D i) = (D i).card * ((Fintype.card α).choose k - (D i).card) := by
  let L := TwoSpares.layer α k
  have row (X : Finset α) :
      (∑ Y ∈ L, (loss D i X - loss D i Y)) =
      if X ∈ D i then (L \ D i).card else 0 := by
    by_cases hx : X ∈ D i
    · rw [ite_eq_left hx,show L \ D i = L.filter (fun Y => Y ∉ D i) by ext; simp,card_filter]
      apply sum_congr rfl
      intro Y _
      by_cases hy : Y ∈ D i <;> simp [loss,hx,hy]
    simp [loss,hx]
  unfold variation
  rw [sum_congr rfl (fun X _ => row X),sum_ite_mem,inter_eq_right.mpr sub,sum_const,
    nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset sub]
  simp [TwoSpares.layer]

variable {D : ι → Finset (Finset α)}

omit [DecidableEq ι] in
theorem cost_loss (sub : ∀ j ∈ I, D j ⊆ TwoSpares.layer α k) :
    cost I k (loss D) = ∑ j ∈ I, (D j).card := by
  apply sum_congr rfl
  intro j hj
  simp only [loss,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (sub j hj),Nat.cast_id]

/-- The sharp lower bound and its equality cases. -/
theorem exact_deletions (sub : ∀ j ∈ I, D j ⊆ TwoSpares.layer α k)
    (h : Covers I k t (loss D)) (room : I.card * k < Fintype.card α) :
    (Fintype.card α).choose k * t ≤ ∑ j ∈ I, (D j).card ∧
    ((∑ j ∈ I, (D j).card) = (Fintype.card α).choose k * t ↔
      ∃ J ⊆ I, J.card = t ∧ ∀ j ∈ I,
        D j = if j ∈ J then TwoSpares.layer α k else ∅) := by
  have c := cost_loss sub
  have lb := lower h room.le
  rw [c] at lb
  refine ⟨lb,?_⟩
  have total (J : Finset ι) (hj : J ⊆ I)
      (e : ∀ j ∈ I, D j = if j ∈ J then TwoSpares.layer α k else ∅) :
      (∑ j ∈ I, (D j).card) = (Fintype.card α).choose k * J.card := by
    have q (j) (u : j ∈ I) : (D j).card = if j ∈ J then (Fintype.card α).choose k else 0 := by
      rw [e j u]
      split <;> simp [TwoSpares.layer]
    rw [sum_congr rfl q,sum_ite_mem,inter_eq_right.mpr hj,sum_const,nsmul_eq_mul,Nat.cast_id,
      Nat.mul_comm]
  constructor
  · intro eq
    let J := I.filter (fun j => (D j).Nonempty)
    have sj : J ⊆ I := filter_subset _ _
    have form (j) (u : j ∈ I) : D j = if j ∈ J then TwoSpares.layer α k else ∅ := by
      split
      · rename_i hj
        have pos := card_pos.mpr (mem_filter.mp hj).2
        have v := stability h u (s := 1) (d := k) room (by simp)
        rw [binary_variation D (sub j u),c,eq,Nat.sub_self,Nat.mul_zero] at v
        apply eq_of_subset_of_card_le (sub j u)
        simp only [TwoSpares.layer,card_powersetCard,card_univ]
        exact Nat.le_of_sub_eq_zero ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero v)).resolve_left pos.ne')
      · rename_i hj
        exact not_nonempty_iff_eq_empty.mp (fun a => hj (mem_filter.mpr ⟨u,a⟩))
    refine ⟨J,sj,?_,form⟩
    by_cases z : I = ∅
    · subst I
      have a := h (fun _ => ∅) (by simp [Frame])
      simp at a
      simp [J,a]
    have fit := Nat.mul_le_mul_right k (card_pos.mpr (nonempty_iff_ne_empty.mpr z))
    exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) ((total J sj form).symm.trans eq)
  · rintro ⟨J,sj,rfl,e⟩
    exact total J sj e

/-- Whole-row deletion attains the bound, even with no spare. -/
theorem attain (α : Type*) [Fintype α] [DecidableEq α] {J : Finset ι} (hj : J ⊆ I)
    (k : ℕ) :
    let B := fun i => if i ∈ J then TwoSpares.layer α k else ∅
    Covers I k J.card (loss B) ∧ cost I k (loss B) = (Fintype.card α).choose k * J.card := by
  intro B
  constructor
  · intro X f
    have eq (i) (hi : i ∈ I) : loss B i (X i) = if i ∈ J then 1 else 0 := by
      by_cases a : i ∈ J <;> simp [loss,B,a,TwoSpares.layer,f.1 i hi]
    rw [sum_congr rfl eq,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hj,Nat.cast_id]
  · have sub (i) (_ : i ∈ I) : B i ⊆ TwoSpares.layer α k := by
      unfold B
      split <;> simp
    rw [cost_loss sub]
    have eq (i : ι) : (B i).card = if i ∈ J then (Fintype.card α).choose k else 0 := by
      unfold B
      split <;> simp [TwoSpares.layer]
    simp only [eq]
    rw [sum_ite_mem,inter_eq_right.mpr hj,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

/-- Every row has at most 2d times the excess many entries on its minority side. -/
theorem minority (sub : ∀ j ∈ I, D j ⊆ TwoSpares.layer α k)
    (h : Covers I k t (loss D)) (hi : i ∈ I)
    {s d : ℕ} (room : I.card * k + s ≤ Fintype.card α) (steps : k ≤ d*s) :
    min (D i).card ((Fintype.card α).choose k - (D i).card) ≤
      2*d * ((∑ j ∈ I, (D j).card) - (Fintype.card α).choose k * t) := by
  have v := stability h hi room steps
  rw [binary_variation D (sub i hi),cost_loss sub] at v
  have a := card_le_card (sub i hi)
  rw [TwoSpares.layer,card_powersetCard,card_univ] at a
  have b := Nat.mul_le_mul_right k (card_pos.mpr ⟨i,hi⟩)
  have fit : k ≤ Fintype.card α := by omega
  apply Nat.le_of_mul_le_mul_left (c := (Fintype.card α).choose k) _ (Nat.choose_pos fit)
  let x := (D i).card
  let y := (Fintype.card α).choose k - x
  have p : (Fintype.card α).choose k * min x y ≤ 2 * (x*y) := by
    calc
      _ = (x+y) * min x y := by rw [Nat.add_sub_of_le a]
      _ ≤ x*y + y*x := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right _ _))
          (Nat.mul_le_mul_left _ (min_le_left _ _))
      _ = _ := by ring
  exact p.trans ((Nat.mul_le_mul_left 2 v).trans (le_of_eq (by ring)))


/-- With small excess the majority decision in each row selects exactly
t rows. The sum counts single-entry edits to this optimal pattern. -/
theorem rounding (sub : ∀ j ∈ I, D j ⊆ TwoSpares.layer α k)
    (h : Covers I k t (loss D))
    {s d δ : ℕ} (room : I.card * k + s ≤ Fintype.card α) (steps : k ≤ d*s)
    (budget : (∑ j ∈ I, (D j).card) = (Fintype.card α).choose k * t + δ)
    (small : I.card * (2*d*δ) + δ < (Fintype.card α).choose k) :
    ∃ J ⊆ I, J.card = t ∧
      (∑ j ∈ I, if j ∈ J then ((TwoSpares.layer α k) \ D j).card else (D j).card)
        ≤ I.card * (2*d*δ) := by
  let n := (Fintype.card α).choose k
  let J := I.filter (fun j => n - (D j).card ≤ (D j).card)
  let edits := fun j => if j ∈ J then ((TwoSpares.layer α k) \ D j).card else (D j).card
  let size := fun j => if j ∈ J then n else 0
  have sj : J ⊆ I := filter_subset _ _
  have tot : (∑ j ∈ I, size j) = n * J.card := by
    unfold size
    rw [sum_ite_mem,inter_eq_right.mpr sj,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  have out (j) (hj : j ∈ I) :
      edits j ≤ 2*d*δ ∧ size j ≤ (D j).card + edits j ∧ (D j).card ≤ size j + edits j := by
    have m := minority sub h hj room steps
    rw [budget,Nat.add_sub_cancel_left] at m
    have a := card_le_card (sub j hj)
    unfold edits size J n
    rw [card_sdiff_of_subset (sub j hj),TwoSpares.layer,card_powersetCard,card_univ]
    rw [TwoSpares.layer,card_powersetCard,card_univ] at a
    simp only [mem_filter,hj,true_and]
    split <;> omega
  have dist := sum_le_sum (s := I) (fun j hj => (out j hj).1)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at dist
  refine ⟨J,sj,?_,dist⟩
  have a := sum_le_sum (s := I) (fun j hj => (out j hj).2.1)
  have b := sum_le_sum (s := I) (fun j hj => (out j hj).2.2)
  rw [sum_add_distrib,tot,budget] at a b
  change I.card * (2*d*δ) + δ < n at small
  change n * J.card ≤ n * t + δ + _ at a
  change n * t + δ ≤ n * J.card + _ at b
  rcases lt_trichotomy J.card t with lt|eq|gt
  · have q := Nat.mul_le_mul_left n (show J.card + 1 ≤ t from lt)
    rw [Nat.mul_add,Nat.mul_one] at q
    omega
  · exact eq
  · have q := Nat.mul_le_mul_left n (show t+1 ≤ J.card from gt)
    rw [Nat.mul_add,Nat.mul_one] at q
    omega

/-- At exact packing a column, rather than a whole row, is also optimal. -/
theorem tight_column (x : α) (room : I.card * k = Fintype.card α) :
    let B := fun _ : ι => (TwoSpares.layer α k).filter (fun X => x ∈ X)
    Covers I k 1 (loss B) ∧ cost I k (loss B) = (Fintype.card α).choose k := by
  intro B
  have one (X : ι → Finset α) (f : Frame I k X) :
      (∑ j ∈ I, loss B j (X j)) = 1 := by
    have dx : (↑I : Set ι).PairwiseDisjoint X := fun i hi j hj ne => f.2 i hi j hj ne
    have full : I.biUnion X = univ := by
      rw [← card_eq_iff_eq_univ,card_biUnion dx,sum_congr rfl f.1,sum_const,
        nsmul_eq_mul,Nat.cast_id,room]
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp (show x ∈ I.biUnion X by rw [full]; exact mem_univ _)
    rw [sum_eq_single_of_mem i hi]
    · simp [loss,B,TwoSpares.layer,f.1 i hi,xi]
    · intro j hj ne
      have n := disjoint_left.mp (f.2 i hi j hj ne.symm) xi
      simp [loss,B,n]
  have h : Covers I k 1 (loss B) := fun X f => (one X f).ge
  refine ⟨h,?_⟩
  obtain ⟨X,f,_⟩ := pack I k (univ : Finset α) (by rw [card_univ,room])
  have eq (σ : Equiv.Perm α) : bill I (loss B) X σ = 1 :=
    one (fun i => (X i).map σ.toEmbedding)
      ⟨fun i hi => by rw [card_map,f.1 i hi],
       fun i hi j hj ne => (disjoint_map _).mpr (f.2 i hi j hj ne)⟩
  have b := (slack h f).1
  simp only [eq,Nat.sub_self,sum_const_zero,Nat.mul_zero,zero_add,Nat.mul_one] at b
  exact Nat.eq_of_mul_eq_mul_left (n := P α) Fintype.card_pos b.symm

section Application
variable {β : Type*} [DecidableEq β]

def MatchingBound (F : Finset (Finset β)) (m : ℕ) : Prop :=
  ∀ H ⊆ F, (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) → H.card ≤ m

/-- Missing single-centre edges, indexed by their tails in the untouched pool. -/
def missing (F : Finset (Finset β)) (b : α ↪ β) (k : ℕ) (j : β) :=
  (TwoSpares.layer α k).filter fun X => insert j (X.map b) ∉ F

variable {C : Finset β} {F G : Finset (Finset β)} {b : α ↪ β}

/-- The outside matching G may use d slots beyond the selected rows. -/
theorem forced_partial {d : ℕ} (lim : MatchingBound F (C.card+d)) (sub : G ⊆ F)
    (pair : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint e f)
    (out : ∀ e ∈ G, Disjoint e C) (pool : ∀ x, b x ∉ C)
    (away : ∀ e ∈ G, ∀ x, b x ∉ e) (k : ℕ) :
    Covers C k (G.card-d) (loss (missing F b k)) := by
  intro X frame
  let edge := fun j => insert j ((X j).map b)
  let A := C.filter (fun j => edge j ∈ F)
  have center (j) (hj : j ∈ C) (l) : j ∉ (X l).map b := by
    intro h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact pool x hj
  have inj : Set.InjOn edge ↑A := by
    intro i hi j _ e
    have a : i ∈ edge j := e ▸ (show i ∈ edge i from mem_insert_self _ _)
    exact (mem_insert.mp a).resolve_right (center i (mem_filter.mp hi).1 j)
  have sep (e) (he : e ∈ G) (j) (hj : j ∈ A) : Disjoint e (edge j) := by
    refine disjoint_insert_right.mpr ⟨disjoint_left.mp (out e he).symm (mem_filter.mp hj).1,?_⟩
    apply disjoint_right.mpr
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_map.mp hz
    exact away e he x
  have cross (e) (he : e ∈ G) (f) (hf : f ∈ A.image edge) : Disjoint e f := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact sep e he j hj
  have bound : (G ∪ A.image edge).card ≤ C.card+d := by
    apply lim
    · refine union_subset sub ?_
      intro e he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hj).2
    intro e he f hf ne
    rcases mem_union.mp he with a|a <;> rcases mem_union.mp hf with z|z
    · exact pair _ a _ z ne
    · exact cross _ a _ z
    · exact (cross _ z _ a).symm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    obtain ⟨j,hj,rfl⟩ := mem_image.mp z
    have u := (mem_filter.mp hi).1
    have v := (mem_filter.mp hj).1
    have n : i ≠ j := fun e => ne (congrArg edge e)
    exact disjoint_insert_left.mpr ⟨fun h => (center i u j) ((mem_insert.mp h).resolve_left n),
      disjoint_insert_right.mpr ⟨center j v i,(disjoint_map b).mpr (frame.2 i u j v n)⟩⟩
  have dis : Disjoint G (A.image edge) := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact disjoint_left.mp (out _ he) (mem_insert_self _ _) (mem_filter.mp hj).1
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at bound
  have eq (j) (hj : j ∈ C) : loss (missing F b k) j (X j) = if edge j ∉ F then 1 else 0 := by
    simp [loss,missing,TwoSpares.layer,frame.1 j hj,edge]
  rw [sum_congr rfl eq,sum_boole,Nat.cast_id]
  have cp := card_filter_add_card_filter_not (s := C) (fun j => edge j ∈ F)
  unfold A at bound
  omega

/-- The outside matching G consumes |G| slots of every frame. -/
theorem forced (lim : MatchingBound F C.card) (sub : G ⊆ F)
    (pair : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint e f)
    (out : ∀ e ∈ G, Disjoint e C) (pool : ∀ x, b x ∉ C)
    (away : ∀ e ∈ G, ∀ x, b x ∉ e) (k : ℕ) :
    Covers C k G.card (loss (missing F b k)) := by
  simpa using forced_partial (d := 0) lim sub pair out pool away k

theorem matching_repair (lim : MatchingBound F C.card) (sub : G ⊆ F)
    (pair : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint e f)
    (out : ∀ e ∈ G, Disjoint e C) (pool : ∀ x, b x ∉ C)
    (away : ∀ e ∈ G, ∀ x, b x ∉ e) (room : C.card * k < Fintype.card α) :
    (Fintype.card α).choose k * G.card ≤ ∑ j ∈ C, (missing F b k j).card ∧
    ((∑ j ∈ C, (missing F b k j).card) = (Fintype.card α).choose k * G.card ↔
      ∃ J ⊆ C, J.card = G.card ∧ ∀ j ∈ C,
        missing F b k j = if j ∈ J then TwoSpares.layer α k else ∅) :=
  exact_deletions (fun _ _ => filter_subset _ _) (forced lim sub pair out pool away k) room

/-- A sharp family. Keep the prescribed outside matching and all the
single-centre rows at the remaining centres. -/
def model (G : Finset (Finset β)) (C J : Finset β) (b : α ↪ β) (k : ℕ) :=
  G ∪ (C \ J).biUnion (fun j => (TwoSpares.layer α k).image (fun X => insert j (X.map b)))

omit [DecidableEq α] in
theorem model_sharp (out : ∀ e ∈ G, Disjoint e C) (pool : ∀ x, b x ∉ C)
    {J : Finset β} (sj : J ⊆ C) (cj : J.card = G.card) (k : ℕ) :
    G ⊆ model G C J b k ∧ MatchingBound (model G C J b k) C.card ∧
    ∀ j ∈ C, missing (model G C J b k) b k j =
      if j ∈ J then TwoSpares.layer α k else ∅ := by
  refine ⟨subset_union_left,?_,?_⟩
  · intro H sub pair
    have hit (e) (he : e ∈ H \ G) : ∃ j ∈ C \ J, j ∈ e := by
      obtain ⟨u,v⟩ := mem_sdiff.mp he
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp ((mem_union.mp (sub u)).resolve_left v)
      obtain ⟨X,_,rfl⟩ := mem_image.mp h
      exact ⟨j,hj,mem_insert_self _ _⟩
    have count : (H \ G).card ≤ (C \ J).card := by
      classical
      choose f memf hf using hit
      by_cases z : Nonempty β
      · let g := fun e => if he : e ∈ H \ G then f e he else Classical.choice z
        apply card_le_card_of_injOn g
        · intro e he
          change g e ∈ C \ J
          unfold g
          rw [dite_eq_left (show e ∈ H \ G from he)]
          exact memf e he
        intro e he g' hg eq
        unfold g at eq
        by_contra ne
        simp only [dite_eq_left (show e ∈ H \ G from he),dite_eq_left (show g' ∈ H \ G from hg)] at eq
        exact disjoint_left.mp (pair e (mem_sdiff.mp he).1 g' (mem_sdiff.mp hg).1 ne)
          (hf e he) (eq.symm ▸ hf g' hg)
      have no : H \ G = ∅ := eq_empty_of_forall_notMem (fun e he => z ⟨f e he⟩)
      simp [no]
    have a : H.card ≤ (H \ G).card + G.card := card_le_card_sdiff_add_card
    rw [card_sdiff_of_subset sj,cj] at count
    have z := card_le_card sj
    omega
  · intro j hj
    split
    · rename_i h
      refine Subset.antisymm (filter_subset _ _) ?_
      intro X hx
      refine mem_filter.mpr ⟨hx,fun m => ?_⟩
      rcases mem_union.mp m with a|a
      · exact disjoint_left.mp (out _ a) (mem_insert_self _ _) hj
      obtain ⟨l,hl,em⟩ := mem_biUnion.mp a
      obtain ⟨Y,_,eq⟩ := mem_image.mp em
      have hm : j ∈ insert l (Y.map b) := by rw [eq]; exact mem_insert_self _ _
      rcases mem_insert.mp hm with rfl|m
      · exact (mem_sdiff.mp hl).2 h
      obtain ⟨x,_,rfl⟩ := mem_map.mp m
      exact pool x hj
    · rename_i h
      apply eq_empty_of_forall_notMem
      intro X hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      exact v (mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_sdiff.mpr ⟨hj,h⟩,mem_image.mpr ⟨X,u,rfl⟩⟩))

end Application
end Rainbow

#print axioms Rainbow.lower
#print axioms Rainbow.stability
#print axioms Rainbow.binary_variation
#print axioms Rainbow.exact_deletions
#print axioms Rainbow.attain
#print axioms Rainbow.minority
#print axioms Rainbow.rounding
#print axioms Rainbow.forced_partial
#print axioms Rainbow.forced
#print axioms Rainbow.matching_repair
#print axioms Rainbow.model_sharp
#print axioms Rainbow.tight_column
