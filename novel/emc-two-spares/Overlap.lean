import Middle
import Partition

/-! Simultaneous charging of escaping edges using integer multiplicities. -/
open Finset Rainbow FarEMC
namespace OverlapEMC

private theorem tangent (d q : ℕ) : (2*q+1)*d ≤ q*(q+1)+d*d := by
  rcases le_or_gt d q with h|h
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ (2*(d+a)+1)*d + a*(a+1) := Nat.le_add_right _ _
      _ = _ := by ring
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    _ ≤ (2*q+1)*(q+1+a) + a*(a+1) := Nat.le_add_right _ _
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

/-- The first two incidence moments, retaining any integer tangent q. -/
theorem incidence {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (A : Finset ι) (H : Finset β) (D : ι → Finset β) (sub : ∀ i ∈ A, D i ⊆ H)
    (q : ℕ) :
    2*q*(∑ i ∈ A, (D i).card) ≤ q*(q+1)*H.card +
      ∑ i ∈ A, ∑ j ∈ A.erase i, (D i ∩ D j).card := by
  let w := fun i x => if x ∈ D i then 1 else 0
  let d := fun x => ∑ i ∈ A, w i x
  have one (i) (hi : i ∈ A) : ∑ x ∈ H, w i x = (D i).card := by
    simp only [w,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (sub i hi),Nat.cast_id]
  have first : ∑ x ∈ H, d x = ∑ i ∈ A, (D i).card := by
    unfold d
    rw [sum_comm]
    exact sum_congr rfl one
  have prod (i j) (hi : i ∈ A) : ∑ x ∈ H, w i x * w j x = (D i ∩ D j).card := by
    rw [← show H.filter (· ∈ D i ∩ D j) = D i ∩ D j from
      (filter_mem_eq_inter ..).trans (inter_eq_right.mpr (inter_subset_left.trans (sub i hi))),
      card_filter]
    apply sum_congr rfl
    intro x _
    by_cases a : x ∈ D i <;> simp [w,a]
  have second : ∑ x ∈ H, d x * d x =
      (∑ i ∈ A, ∑ j ∈ A.erase i, (D i ∩ D j).card) + ∑ i ∈ A, (D i).card := by
    unfold d
    simp only [sum_mul,mul_sum]
    rw [sum_comm,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm,← sum_erase_add _ _ hi,prod i i hi,inter_self]
    exact congrArg (· + (D i).card) (sum_congr rfl fun j _ => by
      simpa only [Nat.mul_comm] using prod i j hi)
  have h := sum_le_sum (s := H) (fun x _ => tangent (d x) q)
  rw [← mul_sum,sum_add_distrib,first,second,sum_const,nsmul_eq_mul,Nat.cast_id,
    Nat.mul_comm H.card,Nat.add_mul,one_mul,← add_assoc] at h
  exact Nat.le_of_add_le_add_right h

variable {α : Type*} [DecidableEq α] {S C : Finset α}
  {F A : Finset (Finset α)} {k s : ℕ}

private def holes (F : Finset (Finset α)) (C V : Finset α) (k : ℕ) :=
  (C ×ˢ V.powersetCard k).filter fun p => insert p.1 p.2 ∉ F

private theorem inject (c : C ⊆ S) :
    (holes F C (S \ C) k).card ≤ (star S C (k+1) \ F).card := by
  have off {i T} (hi : i ∈ C) (ht : T ∈ (S \ C).powersetCard k) : i ∉ T :=
    fun a => (mem_sdiff.mp ((mem_powersetCard.mp ht).1 a)).2 hi
  apply card_le_card_of_injOn (fun p => insert p.1 p.2)
  · rintro ⟨i,T⟩ h
    obtain ⟨p,m⟩ := mem_filter.mp h
    obtain ⟨hi,ht⟩ := mem_product.mp p
    obtain ⟨a,b⟩ := mem_powersetCard.mp ht
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (c hi) (a.trans sdiff_subset),?_⟩,?_⟩,m⟩
    · rw [card_insert_of_notMem (off hi ht),b]
    · intro z
      exact (mem_sdiff.mp ((mem_powersetCard.mp z).1 (mem_insert_self _ _))).2 hi
  rintro ⟨i,T⟩ h ⟨j,U⟩ l eq
  obtain ⟨hi,ht⟩ := mem_product.mp (mem_filter.mp h).1
  have hu := (mem_product.mp (mem_filter.mp l).1).2
  change insert i T = insert j U at eq
  have ij : i = j := (mem_insert.mp (eq ▸ mem_insert_self i T : i ∈ insert j U)).resolve_right
    (off hi hu)
  subst j
  have e := congrArg (fun X : Finset α => X.erase i) eq
  simp only [erase_insert (off hi ht),erase_insert (off hi hu)] at e
  exact Prod.ext rfl e

private theorem outside (u : F ⊆ S.powersetCard (k+1))
    {e} (he : e ∈ F \ star S C (k+1)) : e ⊆ S \ C := by
  obtain ⟨h,g⟩ := mem_sdiff.mp he
  by_contra bad
  exact g (mem_sdiff.mpr ⟨u h,fun z => bad (mem_powersetCard.mp z).1⟩)

private theorem charge {I W : Finset α} {G : Finset (Finset α)}
    (lim : MatchingBound F s) (cap : I.card ≤ s) (sub : G ⊆ F)
    (pair : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint e f)
    (out : ∀ e ∈ G, Disjoint e I) (pool : Disjoint W I)
    (away : ∀ e ∈ G, Disjoint W e) (room : I.card*k ≤ W.card) :
    W.card.choose k * (G.card-(s-I.card)) ≤ (holes F I W k).card := by
  let b := Function.Embedding.subtype (· ∈ W)
  have h := forced_partial (b := b) (C := I) (d := s-I.card)
    (by rwa [Nat.add_sub_of_le cap] : MatchingBound F (I.card+(s-I.card))) sub pair out
    (fun x => disjoint_left.mp pool x.property)
    (fun e he x => disjoint_left.mp (away e he) x.property) k
  have low := lower h (by rwa [Fintype.card_coe])
  rw [cost_loss (D := missing F b k) (fun _ _ => filter_subset _ _),
    Fintype.card_coe,← card_sigma] at low
  apply low.trans
  apply card_le_card_of_injOn (fun z => (z.1,z.2.map b))
  · rintro ⟨j,T⟩ hz
    obtain ⟨hj,ht⟩ := mem_sigma.mp hz
    obtain ⟨hl,hn⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hj,mem_powersetCard.mpr ⟨?_,?_⟩⟩,hn⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact y.property
    · rw [card_map,(mem_powersetCard.mp hl).2]
  rintro ⟨i,T⟩ _ ⟨j,U⟩ _ eq
  change (i,T.map b) = (j,U.map b) at eq
  obtain ⟨rfl,hm⟩ := Prod.mk.inj eq
  rw [map_injective b hm]

/-- Simultaneous cuts with different matchings, centre rows and tail pools.
The overlap is restricted in both coordinates. -/
theorem simultaneous {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (I W : ι → Finset α) (G : ι → Finset (Finset α))
    (lim : MatchingBound F s) (c : C ⊆ S) (cs : C.card = s)
    (rows : ∀ i ∈ J, I i ⊆ C) (pools : ∀ i ∈ J, W i ⊆ S \ C)
    (sub : ∀ i ∈ J, G i ⊆ F)
    (pair : ∀ i ∈ J, ∀ e ∈ G i, ∀ f ∈ G i, e ≠ f → Disjoint e f)
    (out : ∀ i ∈ J, ∀ e ∈ G i, Disjoint e (I i))
    (away : ∀ i ∈ J, ∀ e ∈ G i, Disjoint (W i) e)
    (room : ∀ i ∈ J, (I i).card*k ≤ (W i).card) (q : ℕ) :
    2*q*(∑ i ∈ J, (W i).card.choose k * ((G i).card-(s-(I i).card))) ≤
      q*(q+1)*(star S C (k+1) \ F).card +
      ∑ i ∈ J, ∑ j ∈ J.erase i, (I i ∩ I j).card * (W i ∩ W j).card.choose k := by
  let D := fun i => holes F (I i) (W i) k
  have small (i) (hi : i ∈ J) : D i ⊆ holes F C (S \ C) k := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨l,t⟩ := mem_product.mp a
    obtain ⟨m,n⟩ := mem_powersetCard.mp t
    exact mem_filter.mpr ⟨mem_product.mpr ⟨rows i hi l,
      mem_powersetCard.mpr ⟨m.trans (pools i hi),n⟩⟩,b⟩
  have low := sum_le_sum (s := J) fun i hi =>
    charge lim ((card_le_card (rows i hi)).trans cs.le) (sub i hi) (pair i hi) (out i hi)
      (disjoint_left.mpr fun _ x y => (mem_sdiff.mp (pools i hi x)).2 (rows i hi y))
      (away i hi) (room i hi)
  apply (Nat.mul_le_mul_left (2*q) low).trans
  apply (incidence J _ D small q).trans
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (inject c)) (sum_le_sum fun i _ =>
    sum_le_sum fun j _ => ?_)
  have cap : D i ∩ D j ⊆ (I i ∩ I j) ×ˢ (W i ∩ W j).powersetCard k := by
    intro p hp
    obtain ⟨x,y⟩ := mem_inter.mp hp
    obtain ⟨l,a⟩ := mem_product.mp (mem_filter.mp x).1
    obtain ⟨m,b⟩ := mem_product.mp (mem_filter.mp y).1
    obtain ⟨z,n⟩ := mem_powersetCard.mp a
    exact mem_product.mpr ⟨mem_inter.mpr ⟨l,m⟩,mem_powersetCard.mpr
      ⟨fun _ h => mem_inter.mpr ⟨z h,(mem_powersetCard.mp b).1 h⟩,n⟩⟩
  apply (card_le_card cap).trans
  rw [card_product,card_powersetCard]

/-- Each pair pays only for tails in the complement of its union. -/
theorem pressure (u : F ⊆ S.powersetCard (k+1)) (lim : MatchingBound F s)
    (c : C ⊆ S) (cs : C.card = s) (room : (s+1)*(k+1) ≤ S.card)
    (sub : A ⊆ F \ star S C (k+1)) (q : ℕ) :
    2*q*(A.card * (S.card-s-(k+1)).choose k) ≤
      q*(q+1)*(star S C (k+1) \ F).card +
      ∑ e ∈ A, ∑ f ∈ A.erase e, s * (S.card-s-(e ∪ f).card).choose k := by
  let V := S \ C
  let W := fun e => V \ e
  have vc : V.card = S.card-s := by unfold V; rw [card_sdiff_of_subset c,cs]
  have wc (e) (he : e ∈ A) : (W e).card = S.card-s-(k+1) := by
    unfold W
    rw [card_sdiff_of_subset (outside u (sub he)),vc,
      (mem_powersetCard.mp (u (mem_sdiff.mp (sub he)).1)).2]
  have z := simultaneous (k := k) A (fun _ => C) W (fun e => {e}) lim c cs
    (fun _ _ => Subset.refl _) (fun _ _ => sdiff_subset)
    (fun _ he => singleton_subset_iff.mpr (mem_sdiff.mp (sub he)).1) (by simp)
    (by
      intro e he f hf
      rw [mem_singleton.mp hf]
      exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp (outside u (sub he) hx)).2)
    (by
      intro e _ f hf
      rw [mem_singleton.mp hf]
      exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
    (by
      intro e he
      rw [wc e he,cs]
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,one_mul] at room
      omega) q
  have top : ∑ e ∈ A, (W e).card.choose k * (({e} : Finset _).card-(s-C.card)) =
      A.card * (S.card-s-(k+1)).choose k := by
    simp only [cs,Nat.sub_self,Nat.sub_zero,card_singleton,Nat.mul_one]
    rw [sum_congr rfl (fun e he => congrArg (fun a : ℕ => a.choose k) (wc e he))]
    simp
  rw [top] at z
  apply z.trans
  refine Nat.add_le_add_left (sum_le_sum fun e he => sum_le_sum fun f hf => ?_) _
  have t : e ∪ f ⊆ V := union_subset (outside u (sub he)) (outside u (sub (mem_of_mem_erase hf)))
  have eq : W e ∩ W f = V \ (e ∪ f) := by
    ext x
    simp only [W,mem_sdiff,mem_inter,mem_union,not_or]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  rw [eq,inter_self,cs,card_sdiff_of_subset t,vc]

private def separated (A : Finset (Finset α)) (d : ℕ) :=
  ∀ e ∈ A, ∀ f ∈ A, e ≠ f → d ≤ (e ∪ f).card

/-- A ball of radius i is covered by extensions of the (r-i)-faces. -/
private theorem ball {V e : Finset α} {i r : ℕ} (a : e ⊆ V) (b : e.card = r)
    (small : i ≤ r) (u : A ⊆ V.powersetCard r) :
    (A.filter fun f => (e ∪ f).card ≤ r+i).card ≤
      r.choose (r-i) * (V.card-(r-i)).choose i := by
  let ext := fun T : Finset α => ((V \ T).powersetCard i).image (fun X => T ∪ X)
  have sub : A.filter (fun f => (e ∪ f).card ≤ r+i) ⊆
      (e.powersetCard (r-i)).biUnion ext := by
    intro f hf
    obtain ⟨l,m⟩ := mem_filter.mp hf
    obtain ⟨n,p⟩ := mem_powersetCard.mp (u l)
    have := card_union_add_card_inter e f
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (s := e ∩ f) (n := r-i) (by omega)
    have tf := ht.trans inter_subset_right
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ht.trans inter_subset_left,ct⟩,
      mem_image.mpr ⟨f \ T,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨n (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset tf]; omega
    · ext x
      by_cases h : x ∈ T
      · simp [h,tf h]
      simp [h]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have v (T) (h : T ∈ e.powersetCard (r-i)) :
      (ext T).card ≤ (V.card-(r-i)).choose i := by
    obtain ⟨l,m⟩ := mem_powersetCard.mp h
    unfold ext
    apply card_image_le.trans
    rw [card_powersetCard,card_sdiff_of_subset (l.trans a),m]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_powersetCard,b] using sum_le_sum v

private theorem packing {V : Finset α} {i r t : ℕ} (small : i ≤ r)
    (u : A ⊆ V.powersetCard r)
    (many : t * (r.choose (r-i) * (V.card-(r-i)).choose i) < A.card) :
    ∃ P ⊆ A, P.card = t+1 ∧ separated P (r+i+1) := by
  induction t generalizing A with
  | zero =>
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨{e},singleton_subset_iff.mpr he,card_singleton _,by simp [separated]⟩
  | succ t ih =>
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨a,b⟩ := mem_powersetCard.mp (u he)
    let B := A.filter fun f => (e ∪ f).card ≤ r+i
    have cap := ball a b small u
    have bound : t * (r.choose (r-i) * (V.card-(r-i)).choose i) < (A \ B).card := by
      rw [card_sdiff_of_subset (show B ⊆ A from filter_subset _ _)]
      rw [Nat.succ_mul] at many
      unfold B
      omega
    obtain ⟨P,hp,cp,sp⟩ := ih (sdiff_subset.trans u) bound
    have far (f) (hf : f ∈ P) : r+i+1 ≤ (e ∪ f).card := by
      obtain ⟨l,m⟩ := mem_sdiff.mp (hp hf)
      exact Nat.lt_of_not_ge fun z => m (mem_filter.mpr ⟨l,z⟩)
    have ne : e ∉ P := by
      intro h
      have := far e h
      rw [union_idempotent,b] at this
      omega
    refine ⟨insert e P,insert_subset he (hp.trans sdiff_subset),by
      rw [card_insert_of_notMem ne,cp],?_⟩
    intro f hf g hg n
    rcases mem_insert.mp hf with rfl|x <;> rcases mem_insert.mp hg with rfl|y
    · exact False.elim (n rfl)
    · exact far _ y
    · rw [union_comm]; exact far _ x
    exact sp _ x _ y n

/-- No geometric assumption on the escaping family. More than t balls' worth
of escapes forces the cost of t+1 separated witnesses, minus their overlaps. -/
theorem amplify {i t : ℕ} (u : F ⊆ S.powersetCard (k+1)) (lim : MatchingBound F s)
    (c : C ⊆ S) (cs : C.card = s) (room : (s+1)*(k+1) ≤ S.card)
    (small : i ≤ k+1)
    (many : t * ((k+1).choose (k+1-i) * (S.card-s-(k+1-i)).choose i) <
      (F \ star S C (k+1)).card) (q : ℕ) :
    2*q*((t+1)*(S.card-s-(k+1)).choose k) ≤
      q*(q+1)*(star S C (k+1) \ F).card +
      (t+1)*(t*(s*(S.card-s-(k+1+i+1)).choose k)) := by
  have a : F \ star S C (k+1) ⊆ (S \ C).powersetCard (k+1) := by
    intro e h
    exact mem_powersetCard.mpr ⟨outside u h,(mem_powersetCard.mp (u (mem_sdiff.mp h).1)).2⟩
  obtain ⟨P,sub,card,sep⟩ := packing (t := t) small a
    (by rwa [card_sdiff_of_subset c,cs])
  have z := pressure u lim c cs room sub q
  rw [card] at z
  apply z.trans
  apply Nat.add_le_add_left
  have bound (e) (he : e ∈ P) : ∑ f ∈ P.erase e, s*(S.card-s-(e ∪ f).card).choose k ≤
      t*(s*(S.card-s-(k+1+i+1)).choose k) := by
    have h (f) (hf : f ∈ P.erase e) : s*(S.card-s-(e ∪ f).card).choose k ≤
        s*(S.card-s-(k+1+i+1)).choose k := by
      have p := sep e he f (mem_of_mem_erase hf) (mem_erase.mp hf).1.symm
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose k (by omega))
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem he,card,
      Nat.add_sub_cancel] using sum_le_sum h
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card] using sum_le_sum bound

/-- Reusable iteration step. A lower bound on escapes plus deficit supplies
the next packing when the deficit is small enough. -/
theorem step {i t δ : ℕ} (u : F ⊆ S.powersetCard (k+1)) (lim : MatchingBound F s)
    (c : C ⊆ S) (cs : C.card = s) (room : (s+1)*(k+1) ≤ S.card)
    (big : S.card.choose (k+1) - (S.card-s).choose (k+1) ≤ F.card+δ)
    (small : i ≤ k+1)
    (many : t * ((k+1).choose (k+1-i) * (S.card-s-(k+1-i)).choose i) <
      (F \ star S C (k+1)).card) :
    2*((t+1)*(S.card-s-(k+1)).choose k) ≤
      2*((F \ star S C (k+1)).card+δ) +
      (t+1)*(t*(s*(S.card-s-(k+1+i+1)).choose k)) := by
  have p := amplify u lim c cs room small many 1
  have a : (star S C (k+1) \ F).card + F.card =
      (F \ star S C (k+1)).card + (star S C (k+1)).card := by
    rw [card_sdiff_add_card,card_sdiff_add_card,union_comm]
  rw [size c,cs] at a
  apply p.trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) _

/-- Numerical amplification at n = 25 for matching number at most 2. -/
theorem escapes_25 (hn : S.card = 25) (u : F ⊆ S.powersetCard 8)
    (lim : MatchingBound F 2) (c : C ⊆ S) (cs : C.card = 2)
    (big : 591261 ≤ F.card) (out : ¬ F ⊆ star S C 8) :
    16335 ≤ (F \ star S C 8).card := by
  have room : (2+1)*(7+1) ≤ S.card := by omega
  have b : S.card.choose (7+1) - (S.card-2).choose (7+1) ≤ F.card+0 := by
    rw [hn,Nat.add_zero]
    exact big
  have pos : 0 < (F \ star S C 8).card := by
    obtain ⟨e,he,ne⟩ := not_subset.mp out
    exact card_pos.mpr ⟨e,mem_sdiff.mpr ⟨he,ne⟩⟩
  have h0 := step (i := 0) (t := 0) u lim c cs room b (by decide)
    (by rw [hn]; change 0 < (F \ star S C 8).card; omega)
  rw [hn] at h0
  change 12870 ≤ 2*((F \ star S C 8).card+0)+0 at h0
  have h1 := step (i := 2) (t := 1) u lim c cs room b (by decide)
    (by rw [hn]; change 3808 < (F \ star S C 8).card; omega)
  rw [hn] at h1
  change 25740 ≤ 2*((F \ star S C 8).card+0)+3168 at h1
  have h2 := step (i := 2) (t := 2) u lim c cs room b (by decide)
    (by rw [hn]; change 7616 < (F \ star S C 8).card; omega)
  rw [hn] at h2
  change 38610 ≤ 2*((F \ star S C 8).card+0)+9504 at h2
  have h3 := step (i := 2) (t := 3) u lim c cs room b (by decide)
    (by rw [hn]; change 11424 < (F \ star S C 8).card; omega)
  rw [hn] at h3
  change 51480 ≤ 2*((F \ star S C 8).card+0)+19008 at h3
  have h4 := step (i := 2) (t := 4) u lim c cs room b (by decide)
    (by rw [hn]; change 15232 < (F \ star S C 8).card; omega)
  rw [hn] at h4
  change 64350 ≤ 2*((F \ star S C 8).card+0)+31680 at h4
  omega

/-- Numerical amplification at n = 33 for matching number at most 3. -/
theorem escapes_33 (hn : S.card = 33) (u : F ⊆ S.powersetCard 8)
    (lim : MatchingBound F 3) (c : C ⊆ S) (cs : C.card = 3)
    (big : 8031231 ≤ F.card) (out : ¬ F ⊆ star S C 8) :
    245616 ≤ (F \ star S C 8).card := by
  have room : (3+1)*(7+1) ≤ S.card := by omega
  have b : S.card.choose (7+1) - (S.card-3).choose (7+1) ≤ F.card+0 := by
    rw [hn,Nat.add_zero]
    exact big
  have pos : 0 < (F \ star S C 8).card := by
    obtain ⟨e,he,ne⟩ := not_subset.mp out
    exact card_pos.mpr ⟨e,mem_sdiff.mpr ⟨he,ne⟩⟩
  have h0 := step (i := 0) (t := 0) u lim c cs room b (by decide)
    (by rw [hn]; change 0 < (F \ star S C 8).card; omega)
  rw [hn] at h0
  change 341088 ≤ 2*((F \ star S C 8).card+0)+0 at h0
  have h1 := step (i := 3) (t := 1) u lim c cs room b (by decide)
    (by rw [hn]; change 128800 < (F \ star S C 8).card; omega)
  rw [hn] at h1
  change 682176 ≤ 2*((F \ star S C 8).card+0)+190944 at h1
  omega

/-- Numerical amplification at n = 51 for matching number at most 4. -/
theorem escapes_51 (hn : S.card = 51) (u : F ⊆ S.powersetCard 10)
    (lim : MatchingBound F 4) (c : C ⊆ S) (cs : C.card = 4)
    (big : 7599645119 ≤ F.card) (out : ¬ F ⊆ star S C 10) :
    136612040 ≤ (F \ star S C 10).card := by
  have room : (4+1)*(9+1) ≤ S.card := by omega
  have b : S.card.choose (9+1) - (S.card-4).choose (9+1) ≤ F.card+0 := by
    rw [hn,Nat.add_zero]
    exact big
  have pos : 0 < (F \ star S C 10).card := by
    obtain ⟨e,he,ne⟩ := not_subset.mp out
    exact card_pos.mpr ⟨e,mem_sdiff.mpr ⟨he,ne⟩⟩
  have h0 := step (i := 0) (t := 0) u lim c cs room b (by decide)
    (by rw [hn]; change 0 < (F \ star S C 10).card; omega)
  rw [hn] at h0
  change 248807240 ≤ 2*((F \ star S C 10).card+0)+0 at h0
  have h1 := step (i := 4) (t := 1) u lim c cs room b (by decide)
    (by rw [hn]; change 21266700 < (F \ star S C 10).card; omega)
  rw [hn] at h1
  change 497614480 ≤ 2*((F \ star S C 10).card+0)+224390400 at h1
  omega

/-- Convert any amplified escape threshold to a sharp size and rigidity
statement for approximate (s+1)-covers. -/
theorem rigidity {d b T : ℕ} (u : F ⊆ S.powersetCard (k+1)) (lim : MatchingBound F s)
    (c : C ⊆ S) (cs : C.card = s+1)
    (room : (s+1)*(k+1)+b ≤ S.card) (steps : k ≤ d*b)
    (big : S.card.choose (k+1) - (S.card-s).choose (k+1) ≤ F.card)
    (threshold : ∀ P ⊆ S, P.card = s → ¬ F ⊆ star S P (k+1) →
      T ≤ (F \ star S P (k+1)).card)
    (few : (1+(s+1)*d)*(F \ star S C (k+1)).card < T) :
    ∃ j ∈ C, F = star S (C.erase j) (k+1) := by
  obtain ⟨j,hj,h⟩ := MiddleEMC.shrink (δ := 0) u lim c cs room steps big
  have sub := (erase_subset j C).trans c
  have sz : (C.erase j).card = s := by rw [card_erase_of_mem hj,cs,Nat.add_sub_cancel]
  refine ⟨j,hj,eq_of_subset_of_card_le ?_ ?_⟩
  · by_contra bad
    exact (Nat.not_le_of_gt few) ((threshold _ sub sz bad).trans h)
  rw [size sub,sz]
  exact big

theorem sharp_25 (hn : S.card = 25) (u : F ⊆ S.powersetCard 8)
    (lim : MatchingBound F 2) (c : C ⊆ S) (cs : C.card = 3)
    (few : (F \ star S C 8).card ≤ 742) :
    F.card ≤ 591261 ∧ (F.card = 591261 ↔ ∃ j ∈ C, F = star S (C.erase j) 8) := by
  have value (j) (hj : j ∈ C) (eq : F = star S (C.erase j) 8) : F.card = 591261 := by
    rw [eq,size ((erase_subset j C).trans c),card_erase_of_mem hj,cs,hn]
    rfl
  have force (big : 591261 ≤ F.card) : ∃ j ∈ C, F = star S (C.erase j) 8 := by
    apply rigidity (k := 7) (b := 1) (d := 7) (T := 16335) u lim c cs
      (by omega) (by decide) (by rw [hn]; exact big)
    · exact fun _ a b => escapes_25 hn u lim a b big
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ few) (by decide)
  constructor
  · by_contra h
    obtain ⟨j,hj,eq⟩ := force (by omega)
    exact h (value j hj eq).le
  exact ⟨fun e => force e.ge,fun ⟨j,hj,e⟩ => value j hj e⟩

theorem sharp_33 (hn : S.card = 33) (u : F ⊆ S.powersetCard 8)
    (lim : MatchingBound F 3) (c : C ⊆ S) (cs : C.card = 4)
    (few : (F \ star S C 8).card ≤ 8469) :
    F.card ≤ 8031231 ∧ (F.card = 8031231 ↔ ∃ j ∈ C, F = star S (C.erase j) 8) := by
  have value (j) (hj : j ∈ C) (eq : F = star S (C.erase j) 8) : F.card = 8031231 := by
    rw [eq,size ((erase_subset j C).trans c),card_erase_of_mem hj,cs,hn]
    rfl
  have force (big : 8031231 ≤ F.card) : ∃ j ∈ C, F = star S (C.erase j) 8 := by
    apply rigidity (k := 7) (b := 1) (d := 7) (T := 245616) u lim c cs
      (by omega) (by decide) (by rw [hn]; exact big)
    · exact fun _ a b => escapes_33 hn u lim a b big
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ few) (by decide)
  constructor
  · by_contra h
    obtain ⟨j,hj,eq⟩ := force (by omega)
    exact h (value j hj eq).le
  exact ⟨fun e => force e.ge,fun ⟨j,hj,e⟩ => value j hj e⟩

theorem sharp_51 (hn : S.card = 51) (u : F ⊆ S.powersetCard 10)
    (lim : MatchingBound F 4) (c : C ⊆ S) (cs : C.card = 5)
    (few : (F \ star S C 10).card ≤ 2969826) :
    F.card ≤ 7599645119 ∧ (F.card = 7599645119 ↔ ∃ j ∈ C, F = star S (C.erase j) 10) := by
  have value (j) (hj : j ∈ C) (eq : F = star S (C.erase j) 10) : F.card = 7599645119 := by
    rw [eq,size ((erase_subset j C).trans c),card_erase_of_mem hj,cs,hn]
    rfl
  have force (big : 7599645119 ≤ F.card) : ∃ j ∈ C, F = star S (C.erase j) 10 := by
    apply rigidity (k := 9) (b := 1) (d := 9) (T := 136612040) u lim c cs
      (by omega) (by decide) (by rw [hn]; exact big)
    · exact fun _ a b => escapes_51 hn u lim a b big
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ few) (by decide)
  constructor
  · by_contra h
    obtain ⟨j,hj,eq⟩ := force (by omega)
    exact h (value j hj eq).le
  exact ⟨fun e => force e.ge,fun ⟨j,hj,e⟩ => value j hj e⟩


/-- The other extremizer. An edge e consumes a matching slot even when
it meets several centres. Count absent clique edges on a pool avoiding e. -/
theorem cliqueCharge {r : ℕ} {e W : Finset α} (hr : 0 < r) (hs : 1 ≤ s)
    (lim : MatchingBound F s) (he : e ∈ F) (ne : e.Nonempty) (off : Disjoint e W)
    (room : s*r ≤ W.card) :
    W.card.choose r ≤ s * (W.powersetCard r \ F).card := by
  let b := Function.Embedding.subtype (· ∈ W)
  let L := TwoSpares.layer ↥W r
  let G := L.filter fun X => X.map b ∈ F
  have bound : MatchingBound G (s-1) := by
    intro A sub pair
    let B := A.image (fun X => X.map b)
    have sep (f) (hf : f ∈ B) : Disjoint e f := by
      obtain ⟨X,_,rfl⟩ := mem_image.mp hf
      apply off.mono_right
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact y.property
    have out : e ∉ B := fun h => ne.ne_empty (disjoint_self.mp (sep e h))
    have a : (insert e B).card ≤ s := by
      apply lim
      · refine insert_subset he ?_
        intro f hf
        obtain ⟨X,hX,rfl⟩ := mem_image.mp hf
        exact (mem_filter.mp (sub hX)).2
      intro f hf g hg diff
      rcases mem_insert.mp hf with rfl|x <;> rcases mem_insert.mp hg with rfl|y
      · exact False.elim (diff rfl)
      · exact sep _ y
      · exact (sep _ x).symm
      obtain ⟨X,hX,rfl⟩ := mem_image.mp x
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp y
      exact (disjoint_map b).mpr (pair X hX Y hY (fun h => diff (h ▸ rfl)))
    rw [card_insert_of_notMem out,show B.card = A.card from
      card_image_of_injective _ (map_injective b)] at a
    omega
  have p := PartitionEMC.partition_bound hr hs (by rwa [Fintype.card_coe])
    (show G ⊆ L from filter_subset _ _) bound
  rw [Fintype.card_coe] at p
  apply p.trans
  apply Nat.mul_le_mul_left
  have z : L.card = W.card.choose r := by simp [L,TwoSpares.layer]
  rw [← z,← card_sdiff_of_subset (show G ⊆ L from filter_subset _ _)]
  apply card_le_card_of_injOn (fun X => X.map b)
  · intro X hX
    obtain ⟨a,d⟩ := mem_sdiff.mp hX
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,fun h => d (mem_filter.mpr ⟨a,h⟩)⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact y.property
    rw [card_map,(mem_powersetCard.mp a).2]
  exact (map_injective b).injOn

/-- Simultaneous clique-side cuts, with no restriction on how many centres
are in an edge. W i can be the entire part of the clique avoiding e i. -/
theorem cliquePressure {ι : Type*} [DecidableEq ι] {r : ℕ} (J : Finset ι)
    (e W : ι → Finset α) (hr : 0 < r) (hs : 1 ≤ s) (lim : MatchingBound F s)
    (hit : ∀ i ∈ J, e i ∈ F) (ne : ∀ i ∈ J, (e i).Nonempty)
    (sub : ∀ i ∈ J, W i ⊆ S) (off : ∀ i ∈ J, Disjoint (e i) (W i))
    (room : ∀ i ∈ J, s*r ≤ (W i).card) (q : ℕ) :
    2*q*(∑ i ∈ J, (W i).card.choose r) ≤
      s*(q*(q+1)*(S.powersetCard r \ F).card +
        ∑ i ∈ J, ∑ j ∈ J.erase i, (W i ∩ W j).card.choose r) := by
  let D := fun i => (W i).powersetCard r \ F
  have small (i) (hi : i ∈ J) : D i ⊆ S.powersetCard r \ F := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    obtain ⟨m,n⟩ := mem_powersetCard.mp a
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨m.trans (sub i hi),n⟩,b⟩
  have low := sum_le_sum (s := J) fun i hi =>
    cliqueCharge hr hs lim (hit i hi) (ne i hi) (off i hi) (room i hi)
  rw [← mul_sum] at low
  apply (Nat.mul_le_mul_left (2*q) low).trans
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  apply (incidence J _ D small q).trans
  refine Nat.add_le_add_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) _
  rw [← card_powersetCard]
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨m,n⟩ := mem_powersetCard.mp (mem_sdiff.mp a).1
  exact mem_powersetCard.mpr ⟨fun _ h => mem_inter.mpr
    ⟨m h,(mem_powersetCard.mp (mem_sdiff.mp b).1).1 h⟩,n⟩

/-- Exact barrier for fixed-centre tests inspecting only edges meeting at
most one centre. The enlarged family violates the matching hypothesis. -/
theorem blindSpot (hn : S.card = 33) (c : C ⊆ S) (cs : C.card = 3) :
    ∃ G F : Finset (Finset α), G ⊆ F ∧ F ⊆ S.powersetCard 8 ∧
      MatchingBound G 3 ∧ ¬ MatchingBound F 3 ∧
      (∀ e, (e ∩ C).card ≤ 1 → (e ∈ G ↔ e ∈ F)) ∧
      G.card = 7888725 ∧ F.card = 8625006 ∧
      max (Nat.choose 31 8) (S.card.choose 8 - (S.card-3).choose 8) < F.card := by
  obtain ⟨P,hp,cp⟩ := exists_subset_card_eq (s := C) (n := 2) (by omega)
  let V := S \ P
  have v : V.card = 31 := by unfold V; rw [card_sdiff_of_subset (hp.trans c),hn,cp]
  let G := V.powersetCard 8
  let add := fun T => P ∪ T
  let A := (V.powersetCard 6).image add
  let F := G ∪ A
  have off {T} (ht : T ⊆ V) : Disjoint P T :=
    disjoint_right.mpr fun _ h => (mem_sdiff.mp (ht h)).2
  have recover {T} (ht : T ⊆ V) : add T \ P = T := by
    ext x
    by_cases a : x ∈ P
    · simp [a,show x ∉ T from disjoint_left.mp (off ht) a]
    simp [add,a]
  have ca : A.card = 736281 := by
    unfold A
    rw [card_image_of_injOn,card_powersetCard,v]
    · rfl
    intro X hx Y hy eq
    rw [← recover (mem_powersetCard.mp hx).1,eq,recover (mem_powersetCard.mp hy).1]
  have cg : G.card = 7888725 := by unfold G; rw [card_powersetCard,v]; rfl
  have pa {e} (h : e ∈ A) : P ⊆ e := by
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    exact subset_union_left
  have dis : Disjoint G A := by
    apply disjoint_left.mpr
    intro e he ha
    have := (off (mem_powersetCard.mp he).1).mono_right (pa ha)
    have := disjoint_self.mp this
    simp [this] at cp
  have cf : F.card = 8625006 := by unfold F; rw [card_union_of_disjoint dis,cg,ca]
  refine ⟨G,F,subset_union_left,?_,?_,?_,?_,cg,cf,?_⟩
  · intro e h
    rcases mem_union.mp h with a|a
    · obtain ⟨m,n⟩ := mem_powersetCard.mp a
      exact mem_powersetCard.mpr ⟨m.trans sdiff_subset,n⟩
    obtain ⟨T,hT,rfl⟩ := mem_image.mp a
    obtain ⟨m,n⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨union_subset (hp.trans c) (m.trans sdiff_subset),by
      unfold add; rw [card_union_of_disjoint (off m),cp,n]⟩
  · intro B sub pair
    have d : (↑B : Set _).PairwiseDisjoint id := fun i hi j hj ne => pair i hi j hj ne
    have t : B.biUnion id ⊆ V := by
      intro x hx
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (sub he)).1 xe
    have l := card_le_card t
    rw [card_biUnion d,sum_congr rfl (show ∀ e ∈ B, (id e).card = 8 from
      fun _ a => (mem_powersetCard.mp (sub a)).2),sum_const,nsmul_eq_mul,Nat.cast_id,v] at l
    omega
  · intro lim
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq (s := V) (n := 6) (by omega)
    have he : add T ∈ F := mem_union_right _ (mem_image.mpr ⟨T,
      mem_powersetCard.mpr ⟨ht,ct⟩,rfl⟩)
    have pos : (add T).Nonempty := card_pos.mp (
      (show 0 < (add T).card from lt_of_lt_of_le (by omega : 0 < P.card)
        (card_le_card subset_union_left)))
    have sep : Disjoint (add T) (V \ T) := by
      apply disjoint_right.mpr
      intro x hx h
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      exact b ((mem_union.mp h).resolve_left (mem_sdiff.mp a).2)
    have w : (V \ T).card = 25 := by rw [card_sdiff_of_subset ht,v,ct]
    have z := cliqueCharge (r := 8) (by decide) (by decide) lim he pos sep (by omega)
    have empty : (V \ T).powersetCard 8 ⊆ F := by
      intro e hx
      obtain ⟨a,b⟩ := mem_powersetCard.mp hx
      exact mem_union_left _ (mem_powersetCard.mpr ⟨a.trans sdiff_subset,b⟩)
    rw [sdiff_eq_empty_iff_subset.mpr empty,card_empty,Nat.mul_zero] at z
    exact (Nat.not_le_of_lt (Nat.choose_pos (by omega))) z
  · intro e h
    refine ⟨fun a => mem_union_left _ a,fun a => (mem_union.mp a).resolve_right ?_⟩
    intro ha
    have := card_le_card (show P ⊆ e ∩ C from fun _ x => mem_inter.mpr ⟨pa ha x,hp x⟩)
    omega
  rw [hn,cf]
  decide

end OverlapEMC

#print axioms OverlapEMC.cliqueCharge
#print axioms OverlapEMC.cliquePressure
#print axioms OverlapEMC.blindSpot
#print axioms OverlapEMC.incidence
#print axioms OverlapEMC.simultaneous
#print axioms OverlapEMC.pressure
#print axioms OverlapEMC.amplify
#print axioms OverlapEMC.step
#print axioms OverlapEMC.escapes_25
#print axioms OverlapEMC.escapes_33
#print axioms OverlapEMC.escapes_51
#print axioms OverlapEMC.rigidity
#print axioms OverlapEMC.sharp_25
#print axioms OverlapEMC.sharp_33
#print axioms OverlapEMC.sharp_51
