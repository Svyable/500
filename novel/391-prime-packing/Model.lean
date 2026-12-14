import Sequence

/-!
An infinite set satisfying every interval capacity and every finite
admissibility constraint. It realizes exactly the allowed finite
patterns, at arbitrarily large translates.
-/
namespace PrimePatterns.Selection
open Finset Intervals
open scoped Classical

def Within (c : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ A : Finset ℕ, (∀ t ∈ A, P t) → Legal c A

def Sifted (P : ℕ → Prop) : Prop :=
  ∀ A : Finset ℕ, (∀ t ∈ A, P t) → Admissible A

def Complete (c : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ H : Finset ℕ, Admissible H → Legal c H →
    ∀ N : ℕ, ∃ v ≥ N, ∀ t ∈ H, P (v+t)

variable {c : ℕ → ℕ} {A B : Finset ℕ}

private theorem thin_legal (h : Legal c A) (hs : B ⊆ A) : Legal c B :=
  fun l r => (card_le_card (filter_subset_filter _ hs)).trans (h l r)

private theorem translate_legal (hc : Monotone c) (h : Legal c B) (v : ℕ) : Legal c (B.image (v + ·)) := by
  intro l r
  have sub : part (B.image (v + ·)) l r ⊆ (part B (l-v) (r-v)).image (v + ·) := by
    intro t ht
    obtain ⟨ht',hl,hr⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩,rfl⟩
  exact ((card_le_card sub).trans card_image_le).trans ((h _ _).trans (hc (by omega)))

private theorem class_choices {A : Finset ℕ} (ha : Admissible A) :
    ∃ r : ℕ → ℕ, ∀ p : ℕ, p.Prime → Avoids A p (r p) := by
  have h (p : ℕ) : ∃ a, p.Prime → Avoids A p a := by
    by_cases hp : p.Prime
    · obtain ⟨a,hh⟩ := ha p hp
      exact ⟨a,fun _ => hh⟩
    · exact ⟨0,fun h => False.elim (hp h)⟩
  exact Classical.axiomOfChoice h

/-- Append a translated block, aligning the two systems of omitted residues. -/
private theorem append_legal (hc : Monotone c) (inf : ∀ k, ∃ w, k ≤ c w)
    (ha : Positive A) (ga : Legal c A) (hb : Admissible B) (gb : Legal c B) (N : ℕ) :
    ∃ (C : Finset ℕ) (v : ℕ), Positive C ∧ Legal c C ∧ A ⊆ C ∧ N ≤ v ∧
      ∀ t ∈ B, v+t ∈ C := by
  obtain ⟨a,ha'⟩ := class_choices ha.1
  obtain ⟨b,hb'⟩ := class_choices hb
  let k := A.card+B.card
  obtain ⟨w,hw⟩ := inf k
  let P := primes k
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  let f := fun p => a p + p - b p
  let z := Nat.chineseRemainderOfFinset f id P (fun p h => (hp p h).ne_zero)
    (fun p h q hq hn => (Nat.coprime_primes (hp p h) (hp q hq)).mpr hn)
  let v := z.val + (A.sup id + 1 + w + N)*k.factorial
  have hv : A.sup id + w + N < v := by
    have := Nat.le_mul_of_pos_right (A.sup id + 1 + w + N) (Nat.factorial_pos k)
    unfold v
    omega
  let D := B.image (v + ·)
  have hd (y) (h : y ∈ D) : A.sup id < y := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    omega
  have dis : Disjoint A D := by
    apply disjoint_left.mpr
    exact fun y hy h => (hd y h).not_ge (le_sup (f := id) hy)
  have inj : Function.Injective (v + ·) := fun _ _ => Nat.add_left_cancel
  have hcard : (A ∪ D).card = k := by rw [card_union_of_disjoint dis, card_image_of_injective _ inj]
  refine ⟨A ∪ D,v,⟨?_,?_⟩,?_,subset_union_left,by omega,?_⟩
  · intro p hpr
    by_cases hle : p ≤ k
    · have h : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hpr⟩
      have hm : v ≡ f p [MOD p] := by
        have h0 : (A.sup id + 1 + w + N)*k.factorial ≡ 0 [MOD p] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_factorial hpr.pos hle) _)
        exact (show z.val ≡ f p [MOD p] from z.property p h).add h0
      have he : v + b p ≡ a p [MOD p] := by
        refine (hm.add_right (b p)).trans ?_
        have ht := (hb' p hpr).1
        rw [show f p + b p = a p + p by unfold f; omega]
        exact Nat.add_mod_right _ _
      refine ⟨a p,(ha' p hpr).1,?_⟩
      intro u hu
      rcases mem_union.mp hu with h1 | h2
      · exact (ha' p hpr).2 u h1
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
      intro hhit
      have hh : v+y ≡ a p [MOD p] := Eq.trans hhit (Nat.mod_eq_of_lt (ha' p hpr).1).symm
      have hy' : y ≡ b p [MOD p] := Nat.ModEq.add_left_cancel' v (hh.trans he.symm)
      exact (hb' p hpr).2 y hy (Eq.trans hy' (Nat.mod_eq_of_lt (hb' p hpr).1))
    · exact large_prime (by omega)
  · intro u hu
    rcases mem_union.mp hu with h | h
    · exact ha.2 u h
    have := hd u h
    omega
  · intro l r
    by_cases far : w ≤ r-l
    · refine (card_le_card (show part (A ∪ D) l r ⊆ A ∪ D from filter_subset _ _)).trans ?_
      rw [hcard]
      exact hw.trans (hc far)
    by_cases left : r ≤ v
    · have hs : part (A ∪ D) l r ⊆ part A l r := by
        intro t ht
        obtain ⟨hu,h⟩ := mem_filter.mp ht
        rcases mem_union.mp hu with hh | hh
        · exact mem_filter.mpr ⟨hh,h⟩
        obtain ⟨i,_,rfl⟩ := mem_image.mp hh
        omega
      exact (card_le_card hs).trans (ga l r)
    · have hs : part (A ∪ D) l r ⊆ part D l r := by
        intro t ht
        obtain ⟨hu,h⟩ := mem_filter.mp ht
        rcases mem_union.mp hu with hh | hh
        · have : t ≤ A.sup id := le_sup (f := id) hh
          omega
        exact mem_filter.mpr ⟨hh,h⟩
      exact (card_le_card hs).trans (translate_legal hc gb v l r)
  · exact fun t ht => mem_union_right _ (mem_image.mpr ⟨t,ht,rfl⟩)

private theorem extend_stage (hc : Monotone c) (inf : ∀ k, ∃ w, k ≤ c w)
    (n : ℕ) (F : Finset (Finset ℕ)) (ha : Positive A) (ga : Legal c A) :
    ∃ C, Positive C ∧ Legal c C ∧ A ⊆ C ∧
      ∀ H ∈ F, Admissible H → Legal c H → ∃ v ≥ n, ∀ t ∈ H, v+t ∈ C := by
  induction F using Finset.induction_on with
  | empty => exact ⟨A,ha,ga,Subset.rfl,by simp⟩
  | @insert H F _ ih =>
    obtain ⟨B,hb,gb,hs,he⟩ := ih
    by_cases ok : Admissible H ∧ Legal c H
    · obtain ⟨C,v,hC,gC,hs',hv,h⟩ := append_legal hc inf hb gb ok.1 ok.2 n
      refine ⟨C,hC,gC,hs.trans hs',?_⟩
      intro D hd had gd
      rcases mem_insert.mp hd with rfl | hm
      · exact ⟨v,hv,h⟩
      obtain ⟨w,hw,h⟩ := he D hm had gd
      exact ⟨w,hw,fun t ht => hs' (h t ht)⟩
    · refine ⟨B,hb,gb,hs,?_⟩
      intro D hd had gd
      rcases mem_insert.mp hd with rfl | hm
      · exact (ok ⟨had,gd⟩).elim
      exact he D hm had gd

/-- A single target works for all finite patterns and all tolerances. -/
theorem complete_target (hc : Monotone c) (inf : ∀ k, ∃ w, k ≤ c w) :
    ∃ P, Sifted P ∧ Within c P ∧ Complete c P := by
  let State := {A : Finset ℕ // Positive A ∧ Legal c A}
  have step (n : ℕ) (A : State) : ∃ C : State, A.val ⊆ C.val ∧
      ∀ H ⊆ range n, Admissible H → Legal c H → ∃ v ≥ n, ∀ t ∈ H, v+t ∈ C.val := by
    obtain ⟨B,hb,gb,hs,h⟩ := extend_stage hc inf n (range n).powerset A.property.1 A.property.2
    exact ⟨⟨B,hb,gb⟩,hs,fun H hm => h H (mem_powerset.mpr hm)⟩
  choose nextA hnext using step
  let init : State := ⟨∅,⟨fun _ hp => ⟨0,hp.pos,by simp⟩,by simp⟩,fun _ _ => by simp [part]⟩
  let J : ℕ → State := Nat.rec init nextA
  have inc (i j : ℕ) (h : i ≤ j) : (J i).val ⊆ (J j).val := by
    induction j,h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j _ ih => exact ih.trans (hnext j (J j)).1
  let P := fun t => ∃ i, t ∈ (J i).val
  have bounded (F : Finset ℕ) (hf : ∀ t ∈ F, P t) : ∃ n, F ⊆ (J n).val := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,empty_subset _⟩
    | @insert x F _ ih =>
      obtain ⟨m,hm⟩ := ih (fun t ht => hf t (mem_insert_of_mem ht))
      obtain ⟨i,hi⟩ := hf x (mem_insert_self _ _)
      exact ⟨max m i,insert_subset (inc _ _ (le_max_right _ _) hi) (hm.trans (inc _ _ (le_max_left _ _)))⟩
  refine ⟨P,?_,?_,?_⟩
  · intro F hf p hp
    obtain ⟨n,hn⟩ := bounded F hf
    obtain ⟨r,hr,h⟩ := (J n).property.1.1 p hp
    exact ⟨r,hr,fun t ht => h t (hn ht)⟩
  · intro F hf
    obtain ⟨n,hn⟩ := bounded F hf
    exact thin_legal (J n).property.2 hn
  · intro H ha hg N
    obtain ⟨m,hm⟩ := exists_nat_subset_range H
    let n := max N m
    have hs : H ⊆ range n := hm.trans (range_mono (le_max_right _ _))
    obtain ⟨v,hv,h⟩ := (hnext n (J n)).2 H hs ha hg
    exact ⟨v,(le_max_left _ _).trans hv,fun t ht => ⟨n+1,h t ht⟩⟩

theorem cap_unbounded (k : ℕ) : ∃ w, k ≤ cap w := by
  suffices ∃ w, k ≤ Window.pi w by
    obtain ⟨w,hw⟩ := this
    exact ⟨w,hw.trans (le_max_right _ _)⟩
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (n+1)
    let A := (range (n+1)).filter Nat.Prime
    have hs : insert p A ⊆ (range (p+1)).filter Nat.Prime := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega),hprime⟩
      obtain ⟨hm,ht'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hm).trans_le (by omega)),ht'⟩
    have hnot : p ∉ A := fun h => (mem_range.mp (mem_filter.mp h).1).not_ge hp
    refine ⟨p,le_trans ?_ (card_le_card hs)⟩
    rw [card_insert_of_notMem hnot]
    exact Nat.succ_le_succ hn

def Feasible (c : ℕ → ℕ) (a b : ℕ) (H : Finset ℕ) : Prop :=
  ∃ B ⊆ H, Legal c B ∧ b * (H.card - B.card) ≤ a * H.card

def WindowRate (c : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ A : Finset ℕ, Admissible A → ∀ l r,
    b * ((part A l r).card - c (r-l)) ≤ a * (part A l r).card

variable {P : ℕ → Prop} {a b z : ℕ}

theorem Within.feasible (hp : Within c P) (h : Good P a b A z) : Feasible c a b A := by
  let F := fun t => P (z+t)
  let B := A.filter F
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · have hg : Legal c (B.image (z + ·)) := by
      apply hp
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ht).2
    intro l r
    have hs : (part B l r).image (z + ·) ⊆ part (B.image (z + ·)) (z+l) (z+r) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨hm,hl,hr⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_image.mpr ⟨t,hm,rfl⟩,by omega⟩
    have H := (card_le_card hs).trans (hg _ _)
    rw [card_image_of_injective _ (fun _ _ => Nat.add_left_cancel),
      show z+r-(z+l)=r-l by omega] at H
    exact H
  · have he : B.card + toll A (fun t => ¬ P (z+t)) = A.card := by
      have eq : toll A (fun t => ¬ P (z+t)) = (A.filter (fun t => ¬ F t)).card :=
        congrArg Finset.card (Finset.ext fun i => by simp [F])
      rw [eq]
      exact card_filter_add_card_filter_not F
    rw [show A.card - B.card = toll A (fun t => ¬ P (z+t)) by omega]
    exact h

private theorem good_of_copy (hs : B ⊆ A) (loss : b*(A.card-B.card) ≤ a*A.card)
    (copy : ∀ t ∈ B, P (z+t)) : Good P a b A z := by
  have sub : A.filter (fun t => ¬ P (z+t)) ⊆ A \ B := by
    intro t ht
    obtain ⟨hm,hn⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨hm,fun h => hn (copy t h)⟩
  have h : toll A (fun t => ¬ P (z+t)) ≤ (A \ B).card := by
    have eq : toll A (fun t => ¬ P (z+t)) = (A.filter (fun t => ¬ P (z+t))).card :=
      congrArg Finset.card (Finset.ext fun i => by simp)
    rw [eq]
    exact card_le_card sub
  rw [card_sdiff_of_subset hs] at h
  exact (Nat.mul_le_mul_left b h).trans loss

private theorem thin_adm (ha : Admissible A) (hs : B ⊆ A) : Admissible B := by
  intro p hp
  obtain ⟨r,hr,h⟩ := ha p hp
  exact ⟨r,hr,fun t ht => h t (hs ht)⟩

theorem Complete.realize (hp : Complete c P) (ha : Admissible A)
    (h : Feasible c a b A) (N : ℕ) : ∃ z ≥ N, Good P a b A z := by
  obtain ⟨B,hs,hg,hl⟩ := h
  obtain ⟨v,hv,h⟩ := hp B (thin_adm ha hs) hg N
  exact ⟨v,hv,good_of_copy hs hl h⟩

theorem Within.window_rate (hc : Monotone c) (hp : Within c P)
    (h : TailRate P a b) : WindowRate c a b := by
  apply (ratio_iff hc b a).mp
  intro H ha
  obtain ⟨z,_,hz⟩ := h H ha 0
  exact hp.feasible (z := z) hz

theorem Complete.tail_rate (hc : Monotone c) (hp : Complete c P)
    (h : WindowRate c a b) : TailRate P a b :=
  fun A ha => hp.realize ha ((ratio_iff hc b a).mpr h A ha)

/-- No window can use two copies unless it can afford the whole set. -/
private theorem repeat_legal (hc : Monotone c) {T : Finset ℕ} {q w : ℕ}
    (h : Legal c B) (hw : T.card*B.card ≤ c w) (hq : B.sup id + w < q) :
    Legal c (packed 0 q T B) := by
  intro l r
  by_cases long : w ≤ r-l
  · refine (card_le_card (filter_subset _ _)).trans (card_image_le.trans ?_)
    rw [card_product]
    exact hw.trans (hc long)
  by_cases he : (part (packed 0 q T B) l r).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hxm,hxl,hxr⟩ := mem_filter.mp hx
    obtain ⟨⟨i,t⟩,hit,rfl⟩ := mem_image.mp hxm
    change l ≤ 0+i*q+t at hxl
    change 0+i*q+t < r at hxr
    have ht : t ≤ B.sup id := le_sup (f := id) (mem_product.mp hit).2
    have sub : part (packed 0 q T B) l r ⊆ part (B.image (i*q + ·)) l r := by
      intro y hy
      obtain ⟨hym,hyl,hyr⟩ := mem_filter.mp hy
      obtain ⟨⟨j,u⟩,hju,rfl⟩ := mem_image.mp hym
      have hu : u ≤ B.sup id := le_sup (f := id) (mem_product.mp hju).2
      change l ≤ 0+j*q+u at hyl
      change 0+j*q+u < r at hyr
      have he : i = j := by
        rcases lt_trichotomy i j with hij | hij | hij
        · have hle := Nat.mul_le_mul_right q hij
          rw [Nat.succ_mul] at hle
          omega
        · exact hij
        · have hle := Nat.mul_le_mul_right q hij
          rw [Nat.succ_mul] at hle
          omega
      subst j
      exact mem_filter.mpr ⟨mem_image.mpr ⟨u,(mem_product.mp hju).2,by simp [put,startAt]⟩,hyl,hyr⟩
    exact (card_le_card sub).trans (translate_legal hc h _ l r)
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

/-- A feasible thinning can be repeated on any prescribed finite stencil
at a sufficiently large dilation. The very same copy pattern recurs. -/
theorem Complete.stencil (hc : Monotone c) (inf : ∀ k, ∃ w, k ≤ c w)
    (hp : Complete c P) (ha : Positive A) (hf : Feasible c a b A)
    (T : Finset ℕ) (L : ℕ) :
    ∃ q ≥ L, ∀ N : ℕ, ∃ z ≥ N, ∀ i ∈ T, Good P a b A (z+i*q) := by
  obtain ⟨B,hs,hg,hl⟩ := hf
  obtain ⟨w,hw⟩ := inf (T.card*B.card)
  let q := (B.sup id+w+1+L)*(T.card*B.card).factorial
  have hq : B.sup id+w+1+L ≤ q := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hi : ∀ t ∈ B, 1 ≤ t ∧ t ≤ q := by
    intro t ht
    exact ⟨ha.2 t (hs ht),(le_sup (f := id) ht).trans (by omega)⟩
  have had : Admissible (packed 0 q T B) :=
    repeat_admissible (thin_adm ha.1 hs) hi (dvd_mul_left _ _)
  refine ⟨q,by omega,?_⟩
  intro N
  obtain ⟨z,hz,h⟩ := hp _ had (repeat_legal hc hg hw (by omega)) N
  refine ⟨z,hz,?_⟩
  intro i hi'
  apply good_of_copy hs hl
  intro t ht
  have hm : i*q+t ∈ packed 0 q T B :=
    mem_image.mpr ⟨(i,t),mem_product.mpr ⟨hi',ht⟩,by simp [put,startAt]⟩
  rw [Nat.add_assoc]
  exact h _ hm

def AllStencils (P : ℕ → Prop) (a b : ℕ) (A : Finset ℕ) : Prop :=
  ∀ (T : Finset ℕ) (L : ℕ), ∃ q ≥ L, ∀ N : ℕ, ∃ z ≥ N, ∀ i ∈ T, Good P a b A (z+i*q)

theorem AllStencils.cubes (h : AllStencils P a b A) : CubeHits P a b A := by
  intro d L
  obtain ⟨T,ht,_,grid⟩ := cube_grid d 2 (by decide)
  have he : toll T (fun _ => True) = T.card := by simp [toll]
  obtain ⟨S,_,hs,_⟩ := grid (fun _ => True) (by rw [he]; omega)
  obtain ⟨q,hq,hh⟩ := h S L
  exact ⟨q,hq,S,hs,hs.size,hh⟩

theorem CubeHits.feasible (h : CubeHits P a b A) (hp : Within c P) : Feasible c a b A := by
  obtain ⟨q,_,S,_,hs,hr⟩ := h 0 0
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [hs]; decide)
  obtain ⟨z,_,hz⟩ := hr 0
  exact hp.feasible (hz i hi)

/-- An exact envelope both for a single positive pattern and for all
admissible patterns at once. A single target realizes all these optima. -/
def Sharp (c : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  Sifted P ∧ Within c P ∧ Complete c P ∧
  (∀ A : Finset ℕ, Positive A → ∀ a b : ℕ,
    (AllStencils P a b A ↔ Feasible c a b A) ∧
    (CubeHits P a b A ↔ Feasible c a b A)) ∧
  (∀ (e : ℕ → ℕ), (∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) → ∀ a b,
    (BoxRate e P a b ↔ WindowRate c a b) ∧
    (∀ Q, Within c Q → BoxRate e Q a b → BoxRate e P a b))

theorem sharp_model (hc : Monotone c) (inf : ∀ k, ∃ w, k ≤ c w) : ∃ P, Sharp c P := by
  obtain ⟨P,hs,hp,hc'⟩ := complete_target hc inf
  refine ⟨P,hs,hp,hc',?_,?_⟩
  · intro A ha a b
    have ret : Feasible c a b A → AllStencils P a b A := fun h => hc'.stencil hc inf ha h
    exact ⟨⟨fun h => h.cubes.feasible hp,ret⟩,⟨fun h => h.feasible hp,fun h => (ret h).cubes⟩⟩
  · intro e growth a b
    rw [rate_iff e growth P]
    refine ⟨⟨hp.window_rate hc,hc'.tail_rate hc⟩,?_⟩
    intro Q hQ h
    exact hc'.tail_rate hc (hQ.window_rate hc ((rate_iff e growth Q a b).mp h))

theorem prime_envelope : ∃ P, Sharp cap P := sharp_model cap_mono cap_unbounded

end PrimePatterns.Selection
