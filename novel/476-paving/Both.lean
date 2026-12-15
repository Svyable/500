import Reverse
namespace Paving
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {S : Finset ι} {B : ι → Finset α} {G : ι → Finset α → Prop}
set_option maxHeartbeats 1500000

theorem partial_both (H : Instance S B G) {p : ι} (hp : p ∈ S)
    (ban : ι → Finset α) (budget : ∀ i ∈ S.erase p, (ban i).card + 2 ≤ S.card)
    (out : ι → Finset α)
    (order : ∀ W : Finset ι, W ⊆ S.erase p → W.Nonempty →
      ∃ i ∈ W, ((out i).card + W.card + 2 ≤ S.card) ∨
        ((out i).card + W.card + 1 ≤ S.card ∧ (ban i).card + 3 ≤ S.card))
    (T : Finset ι) (sub : T ⊆ S.erase p) :
    ∃ a b : ι → α, Set.InjOn a T ∧
      (∀ i ∈ T, a i ∈ B p ∧ b i ∈ B i ∧ G i (insert (a i) ((B i).erase (b i)))) ∧
      G p ((B p \ T.image a) ∪ T.image b) ∧ (∀ i ∈ T, b i ∉ ban i ∧ a i ∉ out i) := by
  induction T using Finset.strongInductionOn with
  | _ W recW =>
    by_cases empty : W = ∅
    · subst W
      obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B p).card by rw [H.size p hp]; exact card_pos.mpr ⟨p,hp⟩)
      exact ⟨fun _ => x,fun _ => x,by simp, by simp,by simpa using H.good p hp,by simp⟩
    obtain ⟨i,iw,choice⟩ := order W sub (nonempty_iff_ne_empty.mpr empty)
    let T := W.erase i
    have hnot : i ∉ T := notMem_erase _ _
    have hi := sub iw
    have st : T ⊆ S.erase p := (erase_subset _ _).trans sub
    have ih := recW T (erase_ssubset iw)
    rw [← show insert i T = W from insert_erase iw]
    obtain ⟨ip,his⟩ := mem_erase.mp hi
    obtain ⟨a,b,inj,ok,g,avoid⟩ := ih st
    let F := B p \ T.image a
    let U := F ∪ T.image b
    let L := F \ out i
    have room : S.card ≤ L.card + (out i).card + (W.card-1) := by
      have sz := le_card_sdiff (T.image a) (B p)
      rw [H.size p hp] at sz
      have bound : (T.image a).card ≤ T.card := card_image_le
      have ct : T.card = W.card - 1 := card_erase_of_mem iw
      have cut := le_card_sdiff (out i) F
      unfold L
      unfold F at cut ⊢
      omega
    have many : 2 ≤ L.card := by
      have pos := card_pos.mpr (show W.Nonempty from ⟨i,iw⟩)
      omega
    have inc : L ⊆ U := fun _ e => mem_union_left _ (mem_sdiff.mp e).1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (L.erase x).card by rw [card_erase_of_mem hx]; omega)
    obtain ⟨yx,hy'⟩ := mem_erase.mp hy
    have dj : Disjoint U (B i) := by
      apply disjoint_left.mpr
      intro u hu
      rcases mem_union.mp hu with h|h
      · exact disjoint_left.mp (H.apart p hp i his ip.symm) (mem_sdiff.mp h).1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have ji : j ≠ i := by intro e; subst j; exact hnot hj
      exact disjoint_left.mp (H.apart j (mem_erase.mp (st hj)).2 i his ji) (ok j hj).2.1
    have enough : 2 ≤ (B i \ ban i).card := by
      have h := le_card_sdiff (ban i) (B i)
      rw [H.size i his] at h
      have := budget i hi
      omega
    obtain ⟨v,vin,w,hw0,gu,gi⟩ : ∃ v ∈ L, ∃ w ∈ B i \ ban i,
        G p (insert w (U.erase v)) ∧ G i (insert v ((B i).erase w)) := by
      rcases choice.symm with ⟨_,low⟩|early
      · have three : 3 ≤ (B i \ ban i).card := by
          have h := le_card_sdiff (ban i) (B i)
          rw [H.size i his] at h
          omega
        obtain ⟨v,hv,w,hw0,gu,gi⟩ := trade_from (H.flex p hp) (H.flex i his) g (H.good i his) dj
          (inc hx) (inc hy') yx.symm (show B i \ ban i ⊆ B i from sdiff_subset) three
        refine ⟨v,?_,w,hw0,gu,gi⟩
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl <;> assumption
      have three : 3 ≤ L.card := by
        have pos := card_pos.mpr (show W.Nonempty from ⟨i,iw⟩)
        omega
      obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp enough
      obtain ⟨w,hw,v,hv,gi,gu⟩ := trade_from (H.flex i his) (H.flex p hp) (H.good i his) g dj.symm
        (mem_sdiff.mp hr).1 (mem_sdiff.mp hs).1 rs inc three
      refine ⟨v,hv,w,?_,gu,gi⟩
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl <;> assumption
    obtain ⟨hw,hwF⟩ := mem_sdiff.mp hw0
    obtain ⟨vin,hvF⟩ := mem_sdiff.mp vin
    obtain ⟨vp,free⟩ := mem_sdiff.mp vin
    have vb : v ∉ T.image b := by
      intro e
      obtain ⟨j,hj,ej⟩ := mem_image.mp e
      obtain ⟨jp,js⟩ := mem_erase.mp (st hj)
      exact disjoint_left.mp (H.apart j js p hp jp) (ok j hj).2.1 (ej.symm ▸ vp)
    have fresh (j : ι) (hj : j ∈ T) : j ≠ i := fun e => hnot (e ▸ hj)
    have img (f : ι → α) (z : α) :
        (insert i T).image (Function.update f i z) = insert z (T.image f) := by
      rw [image_insert,Function.update_self]
      exact congrArg (insert z) (image_congr (fun j hj => Function.update_of_ne (fresh j hj) _ _))
    refine ⟨Function.update a i v, Function.update b i w, ?_, ?_, ?_, ?_⟩
    · intro j hj k hk eq
      rcases mem_insert.mp hj with hje|hj' <;> rcases mem_insert.mp hk with hke|hk'
      · exact hje.trans hke.symm
      · rw [hje,Function.update_self,Function.update_of_ne (fresh k hk')] at eq
        exact (free (mem_image.mpr ⟨k,hk',eq.symm⟩)).elim
      · rw [hke,Function.update_self,Function.update_of_ne (fresh j hj')] at eq
        exact (free (mem_image.mpr ⟨j,hj',eq⟩)).elim
      · rw [Function.update_of_ne (fresh j hj'),Function.update_of_ne (fresh k hk')] at eq
        exact inj hj' hk' eq
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp only [Function.update_self]; exact ⟨vp,hw,gi⟩
      rw [Function.update_of_ne (fresh j hj),Function.update_of_ne (fresh j hj)]
      exact ok j hj
    · rw [img,img]
      have eq : (B p \ insert v (T.image a)) ∪ insert w (T.image b) = insert w (U.erase v) := by
        ext t
        simp only [U,F,mem_union,mem_insert,mem_sdiff,mem_erase]
        grind
      rw [eq]; exact gu

    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using And.intro hwF hvF
      rw [Function.update_of_ne (fresh j hj),Function.update_of_ne (fresh j hj)]
      exact avoid j hj

/-- Remove one completed column. Each other column reserves its element
of row p. The corresponding row loses exactly the element sent to p. -/
theorem step_both (H : Instance S B G) {p : ι} (hp : p ∈ S)
    (F : ι → ι → Finset α) (free : F p p = ∅)
    (budget : ∀ i ∈ S.erase p, (F i p).card + 2 ≤ S.card)
    (order : ∀ W : Finset ι, W ⊆ S.erase p → W.Nonempty →
      ∃ i ∈ W, ((F p i).card + W.card + 2 ≤ S.card) ∨
        ((F p i).card + W.card + 1 ≤ S.card ∧ (F i p).card + 3 ≤ S.card))
    (ih : ∀ (B' : ι → Finset α) (G' : ι → Finset α → Prop), Instance (S.erase p) B' G' → Avoid (S.erase p) B' G' F) :
    Avoid S B G F := by
  let T := S.erase p
  obtain ⟨a,b,inj,ok,g,avoid⟩ := partial_both H hp (fun i => F i p) budget (F p) order T (by exact subset_rfl)
  have sub : T.image a ⊆ B p := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (ok j hj).1
  have left : (B p \ T.image a).card = 1 := by
    rw [card_sdiff_of_subset sub,H.size p hp,card_image_of_injOn inj]
    unfold T
    rw [card_erase_of_mem hp]
    have positive : 0 < S.card := card_pos.mpr ⟨p,hp⟩
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp left
  have hx' : x ∈ B p \ T.image a := by simp [hx]
  obtain ⟨xp,xf⟩ := mem_sdiff.mp hx'
  let B' := fun i => (B i).erase (b i)
  let G' := fun i => reserve (G i) (a i)
  have prev : Instance T B' G' := by
    constructor
    · intro i hi
      unfold B'
      rw [card_erase_of_mem (ok i hi).2.1,H.size i (mem_erase.mp hi).2]
      exact (card_erase_of_mem hp).symm
    · intro i hi j hj e
      exact (H.apart i (mem_erase.mp hi).2 j (mem_erase.mp hj).2 e).mono
        (erase_subset _ _) (erase_subset _ _)
    · intro i hi
      exact (H.flex i (mem_erase.mp hi).2).reserve_at _
    · intro i hi
      exact Or.inr (ok i hi).2.2
  obtain ⟨L,mem,unique,good,rest⟩ := ih B' G' prev
  let A := fun i j => if i = p then (if j = p then x else a j) else
    (if j = p then b i else L i j)
  have inT {i} (hi : i ∈ S) (e : i ≠ p) : i ∈ T := mem_erase.mpr ⟨e,hi⟩
  have used {i j} (hi : i ∈ T) (hj : j ∈ T) : L i j ≠ b i ∧ L i j ∈ B i :=
    mem_erase.mp (mem i hi j hj)
  refine ⟨A,?_,?_,?_,?_⟩
  · intro i hi j hj
    by_cases ip : i=p
    · subst i
      by_cases jp : j=p
      · simpa [A,jp] using xp
      simpa [A,jp] using (ok j (inT hj jp)).1
    by_cases jp : j=p
    · simpa [A,ip,jp] using (ok i (inT hi ip)).2.1
    simpa [A,ip,jp] using (used (inT hi ip) (inT hj jp)).2
  · intro i hi j hj k hk eq
    have fresh {z} (hz : z ∈ T) : a z ≠ x := fun e => xf (mem_image.mpr ⟨z,hz,e⟩)
    by_cases ip : i=p
    · simp only [A,ip,↓reduceIte] at eq
      by_cases jp : j=p <;> by_cases kp : k=p <;> simp only [jp,kp,↓reduceIte] at eq
      · exact jp.trans kp.symm
      · exact (fresh (inT hk kp) eq.symm).elim
      · exact (fresh (inT hj jp) eq).elim
      · exact inj (inT hj jp) (inT hk kp) eq
    simp only [A,ip,↓reduceIte] at eq
    by_cases jp : j=p <;> by_cases kp : k=p <;> simp only [jp,kp,↓reduceIte] at eq
    · exact jp.trans kp.symm
    · exact ((used (inT hi ip) (inT hk kp)).1 eq.symm).elim
    · exact ((used (inT hi ip) (inT hj jp)).1 eq).elim
    · exact unique i (inT hi ip) (inT hj jp) (inT hk kp) eq
  · intro j hj
    have peel : S.image (fun i => A i j) = insert (A p j) (T.image fun i => A i j) := by
      conv => lhs; rw [← insert_erase hp, image_insert]
    rw [peel]
    by_cases jp : j=p
    · subst j
      have eq : T.image (fun i => A i p) = T.image b := by
        apply image_congr
        intro i hi
        simp [A,(mem_erase.mp hi).1]
      rw [eq,show A p p = x by simp [A]]
      rw [hx,singleton_union] at g
      exact g
    have jt := inT hj jp
    have eq : T.image (fun i => A i j) = T.image (fun i => L i j) := by
      apply image_congr
      intro i hi
      simp [A,(mem_erase.mp hi).1,jp]
    rw [eq,show A p j = a j by simp [A,jp]]
    apply (good j jt).resolve_left
    intro bad
    obtain ⟨i,hi,eq'⟩ := mem_image.mp bad
    obtain ⟨ip,is'⟩ := mem_erase.mp hi
    exact disjoint_left.mp (H.apart i is' p hp ip) (used hi jt).2
      (eq'.symm ▸ (ok j jt).1)

  · intro i hi j hj
    by_cases ip : i = p
    · subst i
      by_cases jp : j = p
      · subst j; simp [free]
      simpa [A,jp] using (avoid j (inT hj jp)).2
    by_cases jp : j = p
    · subst j; simpa [A,ip] using (avoid i (inT hi ip)).1
    simpa [A,ip,jp] using rest i (inT hi ip) j (inT hj jp)

end Paving

namespace Paving
open Finset
variable {α : Type*} {n : ℕ}

def BothBudget (F : Fin n → Fin n → Finset α) : Prop :=
  ∀ i j, F i j = ∅ ∨ (j.val < i.val ∧ j.val + 4 ≤ n ∧
    (F i j).card + j.val + 2 ≤ n ∧ (i.val+1 = n → (F i j).card + j.val + 3 ≤ n)) ∨
    (i.val < j.val ∧ (F i j).card + j.val + 2 ≤ n)

theorem scheduled_both [DecidableEq α] {S : Finset (Fin n)} {B : Fin n → Finset α}
    {G : Fin n → Finset α → Prop} {F : Fin n → Fin n → Finset α}
    (h : BothBudget F) (H : Instance S B G) (big : 3 ≤ S.card)
    (tail : ∀ i ∈ S, n ≤ i.val + S.card) : Avoid S B G F := by
  induction S using Finset.strongInductionOn generalizing B G with
  | _ S ih =>
    by_cases eq : S.card = 3
    · obtain ⟨A,m,u,g⟩ := layouts H big
      refine ⟨A,m,u,g,?_⟩
      intro i hi j hj
      have ti := tail i hi
      have tj := tail j hj
      have z : F i j = ∅ := by
        rcases h i j with e|⟨_,_,_,_⟩|⟨_,_⟩
        · exact e
        · omega
        exact card_eq_zero.mp (by omega)
      simp [z]
    obtain ⟨p,hp,least⟩ := exists_min_image S Fin.val (card_pos.mp (by omega))
    have tp := tail p hp
    apply step_both H hp F
    · rcases h p p with e|⟨lt,_⟩|⟨lt,_⟩ <;> first | exact e | omega
    · intro i hi
      have := least i (mem_erase.mp hi).2
      rcases h i p with e|⟨_,_,le,_⟩|⟨_,_⟩
      · rw [e,card_empty]; omega
      · omega
      omega
    · intro W sub ne
      obtain ⟨i,iw,top⟩ := exists_max_image W Fin.val ne
      have above (j) (hj : j ∈ W) : p.val < j.val := by
        obtain ⟨jp,js⟩ := mem_erase.mp (sub hj)
        exact lt_of_le_of_ne (least j js) (fun e => jp (Fin.ext e.symm))
      have pi := above i iw
      let f := fun j : Fin n => j.val - (p.val+1)
      have inj : Set.InjOn f W := by
        intro j hj k hk e
        have aj := above j hj
        have ak := above k hk
        unfold f at e
        exact Fin.ext (by omega)
      have subr : W.image f ⊆ range (i.val-p.val) := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        have := top j hj
        have := above j hj
        apply mem_range.mpr
        unfold f
        omega
      have ct := card_le_card subr
      rw [card_image_of_injOn inj,card_range] at ct
      refine ⟨i,iw,?_⟩
      by_cases last : i.val+1 = n
      · right
        constructor
        · rcases h p i with e|⟨_,_⟩|⟨_,_⟩
          · rw [e,card_empty]; omega
          · omega
          omega
        rcases h i p with e|⟨_,_,_,le⟩|⟨_,_⟩
        · rw [e,card_empty]; omega
        · have := le last
          omega
        omega
      left
      rcases h p i with e|⟨_,_⟩|⟨_,_⟩
      · rw [e,card_empty]; omega
      · omega
      omega
    · intro B' G' prev
      apply ih (S.erase p) (erase_ssubset hp) prev (by rw [card_erase_of_mem hp]; omega)
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have lt : p.val < i.val := lt_of_le_of_ne (least i mem) (fun e => ne (Fin.ext e.symm))
      have t := tail p hp
      rw [card_erase_of_mem hp]
      omega

theorem both_list_rota (hn : 3 ≤ n)
    (M : Fin n → Matroid α) (B : Fin n → Finset α)
    (size : ∀ i, (B i).card = n)
    (apart : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ground : ∀ i j, (↑(B i) : Set α) ⊆ (M j).E)
    (bases : ∀ i, (M i).IsBase ↑(B i))
    (paving : ∀ i (X : Finset α), (↑X : Set α) ⊆ (M i).E →
      X.card < n → (M i).Indep ↑X) :
    ∀ F : Fin n → Fin n → Finset α, BothBudget F →
    ∃ A : ∀ i, Fin n ≃ ↥(B i), (∀ i j, (A i j).val ∉ F i j) ∧
      ∀ j, (M j).IsBase (Set.range fun i => (A i j).val) := by
  classical
  intro F h
  have H : Instance univ B (fun i => accepts (M i)) := by
    constructor
    · intro i _; simp [size]
    · exact fun i _ j _ => apart i j
    · exact fun i _ => paving_flex _ n (paving i) (bases i) (size i)
    · exact fun i _ _ => bases i
  obtain ⟨A,mem,inj,good,avoid⟩ := scheduled_both h H (by simpa using hn)
    (by intro i _; simp)
  let f (i : Fin n) (j : Fin n) : ↥(B i) := ⟨A i j,mem i (mem_univ _) j (mem_univ _)⟩
  have bij (i : Fin n) : Function.Bijective (f i) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ e => inj i (mem_univ _) (mem_univ _) (mem_univ _) (congrArg Subtype.val e),?_⟩
    simp [size]
  refine ⟨fun i => Equiv.ofBijective (f i) (bij i), fun i j => avoid i (mem_univ _) j (mem_univ _), ?_⟩
  intro j
  change (M j).IsBase (Set.range fun i => A i j)
  have eq : (↑(univ.image fun i => A i j) : Set α) = Set.range (fun i => A i j) := by
    ext x; simp
  rw [← eq]
  apply good j (mem_univ _)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ground i j (mem i (mem_univ _) j (mem_univ _))

end Paving
#print axioms Paving.both_list_rota
