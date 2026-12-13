module

public import Cut
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace MatchingGap.Frame
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

private noncomputable local instance perms : Fintype (Equiv.Perm X) :=
  Fintype.ofInjective (fun σ : Equiv.Perm X => (σ : X → X)) (fun _ _ h => Equiv.ext (congrFun h))

private theorem transport {s t : Finset X} (h : s.card = t.card) :
    ∃ σ : Equiv.Perm X, s.map σ.toEmbedding = t := by
  classical
  let e : (↑s : Set X) ≃ (↑t : Set X) := Finset.equivOfCardEq h
  let f : ↥((↑s : Set X)ᶜ) ≃ ↥((↑t : Set X)ᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr e])
  let σ := (Equiv.Set.sumCompl (s : Set X)).symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.Set.sumCompl (t : Set X)))
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  change σ x ∈ t
  unfold σ
  rw [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem (show x ∈ (s : Set X) from hx)]
  exact (e ⟨x, hx⟩).property

private noncomputable def orbit (g : Finset X → ℕ) (s : Finset X) :=
  ∑ σ : Equiv.Perm X, g (s.map σ.toEmbedding)

private theorem orbit_eq (g : Finset X → ℕ) {s t : Finset X} (h : s.card = t.card) :
    orbit g s = orbit g t := by
  obtain ⟨σ, rfl⟩ := transport h
  symm
  unfold orbit
  simp_rw [map_map]
  exact (Equiv.equivCongr σ.symm (Equiv.refl X)).sum_comp
    (fun τ : Equiv.Perm X => g (s.map τ.toEmbedding))

private theorem uniform (g : Finset X → ℕ) (s : Finset X) {k : ℕ} (hs : s.card = k) :
    (Fintype.card X).choose k * orbit g s =
      Fintype.card (Equiv.Perm X) * ∑ u ∈ (univ : Finset X).powersetCard k, g u := by
  let U := (univ : Finset X).powersetCard k
  have same (σ : Equiv.Perm X) : ∑ u ∈ U, g (u.map σ.toEmbedding) = ∑ u ∈ U, g u := by
    have eq : univ.map σ.toEmbedding = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_map])
    have em : U.map (mapEmbedding σ.toEmbedding).toEmbedding = U := by
      unfold U
      rw [← powersetCard_map, eq]
    conv => rhs; rw [← em, sum_map]
    rfl
  calc
    _ = ∑ _ ∈ U, orbit g s := by simp [U]
    _ = ∑ u ∈ U, orbit g u := sum_congr rfl (fun u hu => orbit_eq g
      (hs.trans (mem_powersetCard.mp hu).2.symm))
    _ = _ := by
      unfold orbit
      rw [sum_comm]
      simp_rw [same]
      simp [U]

/-- Each test uses three disjoint cores and two spare points. -/
structure Board (k : ℕ) (a b c : Finset X) (p q : X) : Prop where
  ca : a.card = k
  cb : b.card = k
  cc : c.card = k
  ab : Disjoint a b
  ac : Disjoint a c
  bc : Disjoint b c
  pfree : p ∉ a ∪ b ∪ c
  qfree : q ∉ a ∪ b ∪ c
  diff : p ≠ q

private theorem board_exists {k : ℕ} (size : Fintype.card X = 3*k+2) :
    ∃ (a b c : Finset X) (p q : X), Board k a b c p q := by
  have h : (univ : Finset X).card = 3*k+2 := size
  obtain ⟨a, _, ha⟩ := exists_subset_card_eq (show k ≤ (univ : Finset X).card by omega)
  obtain ⟨b, hb, hb'⟩ := exists_subset_card_eq (show k ≤ (univ \ a).card by
    rw [card_sdiff_of_subset (subset_univ _), h]; omega)
  have ab : Disjoint a b := disjoint_left.mpr fun _ u v => (mem_sdiff.mp (hb v)).2 u
  obtain ⟨c, hc, hc'⟩ := exists_subset_card_eq (show k ≤ (univ \ (a ∪ b)).card by
    rw [card_sdiff_of_subset (subset_univ _), h, card_union_of_disjoint ab]; omega)
  have abc : Disjoint (a ∪ b) c :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp (hc v)).2 u
  have rest : (univ \ (a ∪ b ∪ c)).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), h, card_union_of_disjoint abc, card_union_of_disjoint ab]
    omega
  obtain ⟨p, q, hpq, eq⟩ := card_eq_two.mp rest
  exact ⟨a, b, c, p, q, ha, hb', hc', ab, (disjoint_union_left.mp abc).1,
    (disjoint_union_left.mp abc).2, (mem_sdiff.mp (by rw [eq]; simp :
      p ∈ univ \ (a ∪ b ∪ c))).2, (mem_sdiff.mp (by rw [eq]; simp :
      q ∈ univ \ (a ∪ b ∪ c))).2, hpq⟩

omit [Fintype X] in
private theorem Board.map {k : ℕ} {a b c : Finset X} {p q : X} (h : Board k a b c p q)
    (σ : Equiv.Perm X) :
    Board k (a.map σ.toEmbedding) (b.map σ.toEmbedding) (c.map σ.toEmbedding) (σ p) (σ q) := by
  obtain ⟨ha,hb,hc,ab,ac,bc,hp,hq,ne⟩ := h
  refine ⟨by rwa [card_map], by rwa [card_map], by rwa [card_map],
    (disjoint_map _).mpr ab, (disjoint_map _).mpr ac, (disjoint_map _).mpr bc,
    ?_, ?_, σ.injective.ne ne⟩
  · change σ.toEmbedding p ∉ _
    rwa [← map_union, ← map_union, mem_map']
  · change σ.toEmbedding q ∉ _
    rwa [← map_union, ← map_union, mem_map']

theorem average {k : ℕ} (size : Fintype.card X = 3*k+2)
    (A D : Finset X → ℕ)
    (localBound : ∀ a b c p q, Board k a b c p q →
      A (insert p a) + A (insert q a) + A (insert p b) + A (insert q b) +
        A (insert p c) + A (insert q c) ≤ D a + D b + D c) :
    (∑ e ∈ (univ : Finset X).powersetCard (k+1), A e) ≤
    ∑ e ∈ (univ : Finset X).powersetCard k, D e := by
  obtain ⟨a,b,c,p,q,h⟩ := board_exists size
  have z : orbit A (insert p a) + orbit A (insert q a) + orbit A (insert p b) +
      orbit A (insert q b) + orbit A (insert p c) + orbit A (insert q c) ≤
      orbit D a + orbit D b + orbit D c := by
    unfold orbit
    simp_rw [← sum_add_distrib]
    apply sum_le_sum
    intro σ _
    simp_rw [map_insert]
    exact localBound _ _ _ _ _ (h.map σ)
  obtain ⟨ha,hb,hc,_,_,_,hp,hq,_⟩ := h
  simp only [mem_union, not_or] at hp hq
  have ratio : (Fintype.card X).choose (k+1) = 2 * (Fintype.card X).choose k := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+1)
    rw [Nat.choose_succ_right_eq, show Fintype.card X - k = 2*(k+1) by omega]
    ac_rfl
  have hz := Nat.mul_le_mul_left ((Fintype.card X).choose (k+1)) z
  simp only [Nat.mul_add, uniform A _ ((card_insert_of_notMem hp.1.1).trans (congrArg Nat.succ ha)),
    uniform A _ ((card_insert_of_notMem hp.1.2).trans (congrArg Nat.succ hb)),
    uniform A _ ((card_insert_of_notMem hp.2).trans (congrArg Nat.succ hc)),
    uniform A _ ((card_insert_of_notMem hq.1.1).trans (congrArg Nat.succ ha)),
    uniform A _ ((card_insert_of_notMem hq.1.2).trans (congrArg Nat.succ hb)),
    uniform A _ ((card_insert_of_notMem hq.2).trans (congrArg Nat.succ hc))] at hz
  rw [ratio] at hz
  simp only [Nat.mul_assoc, uniform D _ ha, uniform D _ hb, uniform D _ hc, Nat.succ_eq_add_one] at hz
  let _ : Nonempty (Equiv.Perm X) := ⟨Equiv.refl X⟩
  exact Nat.le_of_mul_le_mul_left (by omega) (Fintype.card_pos (α := Equiv.Perm X))

/-- Transfer the averaging inequality from a type to an actual tail set. -/
theorem tail_average {k : ℕ} {T : Edge} (size : T.card = 3*k+2)
    (A D : Edge → ℕ)
    (localBound : ∀ a b c p q, Board k a b c p q →
      a ⊆ T → b ⊆ T → c ⊆ T → p ∈ T → q ∈ T →
      A (insert p a) + A (insert q a) + A (insert p b) + A (insert q b) +
        A (insert p c) + A (insert q c) ≤ D a + D b + D c) :
    (∑ e ∈ T.powersetCard (k+1), A e) ≤ ∑ e ∈ T.powersetCard k, D e := by
  let f : ↥T ↪ ℕ := Function.Embedding.subtype (fun z => z ∈ T)
  have sub (s : Finset ↥T) : s.map f ⊆ T := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact i.property
  have lift {a b c : Finset ↥T} {p q : ↥T} (h : Board k a b c p q) :
      Board k (a.map f) (b.map f) (c.map f) (f p) (f q) := by
    exact ⟨by rw [card_map, h.ca], by rw [card_map, h.cb], by rw [card_map, h.cc],
      (disjoint_map _).mpr h.ab, (disjoint_map _).mpr h.ac, (disjoint_map _).mpr h.bc,
      by rw [← map_union, ← map_union, mem_map']; exact h.pfree,
      by rw [← map_union, ← map_union, mem_map']; exact h.qfree, f.injective.ne h.diff⟩
  have eq : univ.map f = T := eq_of_subset_of_card_le (sub _) (by simp)
  have z := average (X := ↥T) ((Fintype.card_coe T).trans size)
    (fun s => A (s.map f)) (fun s => D (s.map f)) (by
      intro a b c p q h
      simp only [map_insert]
      exact localBound _ _ _ _ _ (lift h) (sub _) (sub _) (sub _) p.property q.property)
  have convert (i : ℕ) (g : Edge → ℕ) : (∑ e ∈ T.powersetCard i, g e) =
      ∑ e ∈ (univ : Finset ↥T).powersetCard i, g (e.map f) := by
    conv => lhs; rw [← eq, powersetCard_map, sum_map]
    rfl
  rw [convert, convert]
  exact z

private theorem split {T : Edge} {x : ℕ} (hx : x ∉ T) (k : ℕ) (f : Edge → ℕ) :
    (∑ e ∈ (insert x T).powersetCard (k+1), f e) =
    (∑ e ∈ T.powersetCard (k+1), f e) + ∑ e ∈ T.powersetCard k, f (insert x e) := by
  have hn : ∀ {j} {e : Edge}, e ∈ T.powersetCard j → x ∉ e :=
    fun h h' => hx ((mem_powersetCard.mp h).1 h')
  rw [powersetCard_succ_insert hx, sum_union, sum_image]
  · intro e he g hg h
    simpa only [erase_insert (hn he), erase_insert (hn hg)] using congrArg (fun s : Edge => s.erase x) h
  · apply disjoint_left.mpr
    intro e he hi
    obtain ⟨s, _, rfl⟩ := mem_image.mp hi
    exact hn he (mem_insert_self _ _)

noncomputable def row (F : Edge → Prop) (x y p q : ℕ) (a : Edge) :=
  flag (F (insert x a)) + flag (F (insert y a)) + flag (F (insert p a)) + flag (F (insert q a))

def Sparse (F : Edge → Prop) (T : Edge) (k x y : ℕ) : Prop :=
  ∀ a b c p q, Board k a b c p q →
    a ⊆ T → b ⊆ T → c ⊆ T → p ∈ T → q ∈ T →
    row F x y p q a + row F x y p q b + row F x y p q c ≤ 6

private theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> omega

/-- A local test with no shifting or matching hypothesis. -/
theorem sparse_bound {k x y : ℕ} {T : Edge} (size : T.card = 3*k+2)
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) {F : Edge → Prop} (hs : Sparse F T k x y) :
    ((insert x (insert y T)).powersetCard (k+1) |>.filter F).card ≤
      (3*k+4).choose (k+1) - (3*k+2).choose (k+1) := by
  let f := fun e => flag (F e)
  let D := fun a => (1 - f (insert x a)) + (1 - f (insert y a))
  have h := tail_average size f D (by
    intro a b c p q board sa sb sc hp hq
    have z := hs _ _ _ _ _ board sa sb sc hp hq
    unfold row at z
    unfold D f
    omega)
  have hx' : x ∉ insert y T := by simp [hx, ne]
  have hxsum : (∑ e ∈ (insert y T).powersetCard k, f (insert x e)) ≤
      (∑ e ∈ T.powersetCard k, f (insert x e)) +
      ((3*k+3).choose k - (3*k+2).choose k) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [split hy, show 3*(k+1)+3 = 3*(k+1)+2+1 from rfl, Nat.choose_succ_succ', Nat.add_sub_cancel]
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ ∈ T.powersetCard k, (1 : ℕ) := sum_le_sum fun _ _ => flag_le _
        _ = _ := by simp [size]
  have balance : (∑ e ∈ T.powersetCard k, D e) +
      (∑ e ∈ T.powersetCard k, f (insert x e)) + (∑ e ∈ T.powersetCard k, f (insert y e)) =
      (3*k+2).choose k * 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    have h2 : ∀ e, D e + f (insert x e) + f (insert y e) = 2 := by
      intro e
      have := flag_le (F (insert x e))
      have := flag_le (F (insert y e))
      unfold D f
      omega
    simp_rw [h2]
    simp [size]
  have iden : (3*k+4).choose (k+1) =
      (3*k+3).choose k + ((3*k+2).choose k + (3*k+2).choose (k+1)) := by
    rw [← Nat.choose_succ_succ', ← Nat.choose_succ_succ']
  have mono : (3*k+2).choose k ≤ (3*k+3).choose k := Nat.choose_le_choose k (by omega)
  have total : (∑ e ∈ (insert x (insert y T)).powersetCard (k+1), f e) ≤
      (3*k+4).choose (k+1) - (3*k+2).choose (k+1) := by
    rw [split hx', split hy]
    omega
  simpa only [f, flag, sum_boole, Nat.cast_id] using total

/-- No assumptions on edges outside the specified layer. -/
def Free (F : Edge → Prop) (V : Edge) (r : ℕ) : Prop :=
  ∀ a b c, a ∈ V.powersetCard r → b ∈ V.powersetCard r → c ∈ V.powersetCard r →
    F a → F b → F c → Disjoint a b → Disjoint a c → Disjoint b c → False

private theorem extend_apart {a b : Edge} {u v : ℕ} (ab : Disjoint a b)
    (uout : u ∉ b) (vout : v ∉ a) (ne : u ≠ v) : Disjoint (insert u a) (insert v b) := by
  simp only [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
  exact ⟨⟨ne.symm,vout⟩,uout,ab⟩

private theorem escape {s t : Edge} (h : t.card < s.card) : ∃ x ∈ s, x ∉ t :=
  not_subset.mp (fun hs => (not_le.mpr h) (card_le_card hs))

private noncomputable def cols (F : Edge → Prop) (S a : Edge) :=
  S.filter (fun i => F (insert i a))

private theorem greedy {F : Edge → Prop} {V S a b c : Edge} {k : ℕ}
    (hf : Free F V (k+1)) (ss : S ⊆ V)
    (ha : a ∈ V.powersetCard k) (hb : b ∈ V.powersetCard k) (hc : c ∈ V.powersetCard k)
    (da : Disjoint S a) (db : Disjoint S b) (dc : Disjoint S c)
    (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c)
    (pa : 1 ≤ (cols F S a).card) (pb : 2 ≤ (cols F S b).card)
    (pc : 3 ≤ (cols F S c).card) : False := by
  obtain ⟨u,hu⟩ := card_pos.mp pa
  obtain ⟨v,hv,vu⟩ := escape (show ({u} : Edge).card < (cols F S b).card by
    rw [card_singleton]; omega)
  obtain ⟨w,hw,wn⟩ := escape (show ({u,v} : Edge).card < (cols F S c).card by
    have := card_insert_le u ({v} : Edge); rw [card_singleton] at this; omega)
  simp only [mem_insert, mem_singleton, not_or] at vu wn
  obtain ⟨us,fu⟩ := mem_filter.mp hu
  obtain ⟨vs,fv⟩ := mem_filter.mp hv
  obtain ⟨ws,fw⟩ := mem_filter.mp hw
  have lift {i : ℕ} {e : Edge} (is : i ∈ S) (he : e ∈ V.powersetCard k)
      (de : Disjoint S e) : insert i e ∈ V.powersetCard (k+1) :=
    mem_powersetCard.mpr ⟨insert_subset (ss is) (mem_powersetCard.mp he).1,
      by rw [card_insert_of_notMem (disjoint_left.mp de is), (mem_powersetCard.mp he).2]⟩
  exact hf _ _ _ (lift us ha da) (lift vs hb db) (lift ws hc dc) fu fv fw
    (extend_apart ab (disjoint_left.mp db us) (disjoint_left.mp da vs) (Ne.symm vu))
    (extend_apart ac (disjoint_left.mp dc us) (disjoint_left.mp da ws) (Ne.symm wn.1))
    (extend_apart bc (disjoint_left.mp dc vs) (disjoint_left.mp db ws) (Ne.symm wn.2))

private theorem row_eq {x y p q : ℕ} (hx : x ∉ ({y,p,q} : Edge))
    (hy : y ∉ ({p,q} : Edge)) (hp : p ≠ q) (F : Edge → Prop) (a : Edge) :
    row F x y p q a = (cols F {x,y,p,q} a).card := by
  have h := sum_boole (R := ℕ) (fun i => F (insert i a)) ({x,y,p,q} : Edge)
  rw [sum_insert hx, sum_insert hy, sum_insert (by simpa using hp : p ∉ ({q} : Edge)),
    sum_singleton, Nat.cast_id] at h
  simpa only [row, cols, flag, Nat.add_assoc] using h

/-- A rectangle of two cores with at least seven of eight extensions. -/
def DensePair (F : Edge → Prop) (T : Edge) (k x y : ℕ) : Prop :=
  ∃ a b p q, a ∈ T.powersetCard k ∧ b ∈ T.powersetCard k ∧ Disjoint a b ∧
    p ∈ T ∧ q ∈ T ∧ p ≠ q ∧ p ∉ a ∪ b ∧ q ∉ a ∪ b ∧
      7 ≤ row F x y p q a + row F x y p q b

private theorem sparse_of_no_pair {k x y : ℕ} {T : Edge} (hx : x ∉ T)
    (hy : y ∉ T) (ne : x ≠ y) {F : Edge → Prop}
    (hf : Free F (insert x (insert y T)) (k+1)) (no : ¬ DensePair F T k x y) :
    Sparse F T k x y := by
  intro a b c p q h sa sb sc hp hq
  let S : Edge := {x,y,p,q}
  let V : Edge := insert x (insert y T)
  have sub : T ⊆ V := fun _ hi => mem_insert_of_mem (mem_insert_of_mem hi)
  have ss : S ⊆ V := by
    intro i hi
    simp only [S, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp_all only [V, mem_insert, true_or, or_true]
  have xp := ne_of_mem_of_not_mem hp hx
  have xq := ne_of_mem_of_not_mem hq hx
  have yp := ne_of_mem_of_not_mem hp hy
  have yq := ne_of_mem_of_not_mem hq hy
  have xout : x ∉ ({y,p,q} : Edge) := by simp [ne, xp.symm, xq.symm]
  have yout : y ∉ ({p,q} : Edge) := by simp [yp.symm, yq.symm]
  have cs : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem xout, card_insert_of_notMem yout,
      card_insert_of_notMem (by simp [h.diff] : p ∉ ({q} : Edge)), card_singleton]
  have card (e : Edge) : (cols F S e).card ≤ 4 :=
    (card_le_card (filter_subset _ _)).trans cs.le
  have pair {u v : Edge} (su : u ⊆ T) (sv : v ⊆ T) (cu : u.card = k) (cv : v.card = k)
      (uv : Disjoint u v) (pu : p ∉ u ∪ v) (qu : q ∉ u ∪ v) :
      (cols F S u).card + (cols F S v).card ≤ 6 := by
    apply Nat.le_of_not_lt
    intro big
    apply no
    refine ⟨u,v,p,q,mem_powersetCard.mpr ⟨su,cu⟩,mem_powersetCard.mpr ⟨sv,cv⟩,
      uv,hp,hq,h.diff,pu,qu,?_⟩
    rw [row_eq xout yout h.diff, row_eq xout yout h.diff]
    exact big
  have pfree := h.pfree
  have qfree := h.qfree
  simp only [mem_union, not_or] at pfree qfree
  have apart {e : Edge} (se : e ⊆ T) (pe : p ∉ e) (qe : q ∉ e) : Disjoint S e := by
    simp [S, disjoint_insert_left, notMem_mono se hx, notMem_mono se hy, pe, qe]
  have da := apart sa pfree.1.1 qfree.1.1
  have db := apart sb pfree.1.2 qfree.1.2
  have dc := apart sc pfree.2 qfree.2
  have ha := mem_powersetCard.mpr ⟨sa.trans sub, h.ca⟩
  have hb := mem_powersetCard.mpr ⟨sb.trans sub, h.cb⟩
  have hc := mem_powersetCard.mpr ⟨sc.trans sub, h.cc⟩
  have pab := pair sa sb h.ca h.cb h.ab (by simp [pfree]) (by simp [qfree])
  have pac := pair sa sc h.ca h.cc h.ac (by simp [pfree]) (by simp [qfree])
  have pbc := pair sb sc h.cb h.cc h.bc (by simp [pfree]) (by simp [qfree])
  have abc := greedy hf ss ha hb hc da db dc h.ab h.ac h.bc
  have acb := greedy hf ss ha hc hb da dc db h.ac h.ab h.bc.symm
  have bac := greedy hf ss hb ha hc db da dc h.ab.symm h.bc h.ac
  have bca := greedy hf ss hb hc ha db dc da h.bc h.ab.symm h.ac.symm
  have cab := greedy hf ss hc ha hb dc da db h.ac.symm h.bc.symm h.ab
  have cba := greedy hf ss hc hb ha dc db da h.bc.symm h.ac.symm h.ab.symm
  have := card a
  have := card b
  have := card c
  simp only [row_eq xout yout h.diff]
  change (cols F S a).card + (cols F S b).card + (cols F S c).card ≤ 6
  have sorted {x y z : ℕ} (xy : x ≤ y) (yz : y ≤ z) (mx : z ≤ 4)
      (sm : y+z ≤ 6) (bad : 1 ≤ x → 2 ≤ y → 3 ≤ z → False) : x+y+z ≤ 6 := by
    by_contra! h
    exact bad (by omega) (by omega) (by omega)
  rcases le_total (cols F S a).card (cols F S b).card with h₁|h₁
  · rcases le_total (cols F S b).card (cols F S c).card with h₂|h₂
    · exact sorted h₁ h₂ (card c) pbc abc
    rcases le_total (cols F S a).card (cols F S c).card with h₃|h₃
    · have := sorted h₃ h₂ (card b) (by omega) acb; omega
    · have := sorted h₃ h₁ (card b) pab cab; omega
  · rcases le_total (cols F S a).card (cols F S c).card with h₂|h₂
    · have := sorted h₁ h₂ (card c) pac bac; omega
    rcases le_total (cols F S b).card (cols F S c).card with h₃|h₃
    · have := sorted h₃ h₂ (card a) (by omega) bca; omega
    · have := sorted h₃ h₁ (card a) (by omega) cba; omega

theorem rectangle_bound {k x y : ℕ} {T : Edge} (size : T.card = 3*k+2)
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) {F : Edge → Prop}
    (hf : Free F (insert x (insert y T)) (k+1)) (no : ¬ DensePair F T k x y) :
    ((insert x (insert y T)).powersetCard (k+1) |>.filter F).card ≤
      (3*k+4).choose (k+1) - (3*k+2).choose (k+1) :=
  sparse_bound size hx hy ne (sparse_of_no_pair hx hy ne hf no)

theorem intersecting_bound {k x y : ℕ} {T : Edge} (size : T.card = 3*k+2)
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) {F : Edge → Prop}
    (hf : Free F (insert x (insert y T)) (k+1))
    (tail : ∀ a b, a ∈ T.powersetCard (k+1) → b ∈ T.powersetCard (k+1) →
      F a → F b → Disjoint a b → False) :
    ((insert x (insert y T)).powersetCard (k+1) |>.filter F).card ≤
      (3*k+4).choose (k+1) - (3*k+2).choose (k+1) := by
  apply rectangle_bound size hx hy ne hf
  rintro ⟨a,b,p,q,ha,hb,ab,hp,hq,ne',pa,qa,rows⟩
  simp only [mem_union, not_or] at pa qa
  have lift {i : ℕ} {s : Edge} (hi : i ∈ T) (hs : s ∈ T.powersetCard k) (hn : i ∉ s) :
      insert i s ∈ T.powersetCard (k+1) :=
    mem_powersetCard.mpr ⟨insert_subset hi (mem_powersetCard.mp hs).1,
      by rw [card_insert_of_notMem hn, (mem_powersetCard.mp hs).2]⟩
  have bound {u v : Edge} (hu : u ∈ T.powersetCard (k+1)) (hv : v ∈ T.powersetCard (k+1))
      (dis : Disjoint u v) : flag (F u) + flag (F v) ≤ 1 := by
    unfold flag
    split_ifs <;> first | omega | exact (tail u v hu hv (by assumption) (by assumption) dis).elim
  have b₁ := bound (lift hp ha pa.1) (lift hq hb qa.2) (extend_apart ab pa.2 qa.1 ne')
  have b₂ := bound (lift hq ha qa.1) (lift hp hb pa.2) (extend_apart ab qa.2 pa.1 ne'.symm)
  have := flag_le (F (insert x a))
  have := flag_le (F (insert y a))
  have := flag_le (F (insert x b))
  have := flag_le (F (insert y b))
  unfold row at rows
  omega

end MatchingGap.Frame
