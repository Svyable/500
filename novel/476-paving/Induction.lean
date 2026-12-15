import Exchange

namespace Paving
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {S : Finset ι} {B : ι → Finset α} {G : ι → Finset α → Prop}

set_option maxHeartbeats 1000000

/-- Visit the rows in T. Each first-row element sent out is recorded by a,
each replacement by b. The unused first-row elements stay available. -/
theorem partial_star_avoiding (H : Instance S B G) {p : ι} (hp : p ∈ S)
    (ban : ι → Finset α) (budget : ∀ i ∈ S.erase p, (ban i).card + 3 ≤ S.card)
    (T : Finset ι) (sub : T ⊆ S.erase p) :
    ∃ a b : ι → α, Set.InjOn a T ∧
      (∀ i ∈ T, a i ∈ B p ∧ b i ∈ B i ∧ G i (insert (a i) ((B i).erase (b i)))) ∧
      G p ((B p \ T.image a) ∪ T.image b) ∧ (∀ i ∈ T, b i ∉ ban i) := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B p).card by rw [H.size p hp]; exact card_pos.mpr ⟨p,hp⟩)
    exact ⟨fun _ => x,fun _ => x,by simp, by simp,by simpa using H.good p hp,by simp⟩
  | @insert i T hnot ih =>
    obtain ⟨hi,st⟩ := insert_subset_iff.mp sub
    obtain ⟨ip,his⟩ := mem_erase.mp hi
    obtain ⟨a,b,inj,ok,g,avoid⟩ := ih st
    let F := B p \ T.image a
    let U := F ∪ T.image b
    have many : 2 ≤ F.card := by
      have ss : T ⊂ S.erase p := ⟨st,fun h => hnot (h hi)⟩
      have lt := card_lt_card ss
      rw [card_erase_of_mem hp] at lt
      have sz := le_card_sdiff (T.image a) (B p)
      rw [H.size p hp] at sz
      have bound : (T.image a).card ≤ T.card := card_image_le
      unfold F
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (F.erase x).card by rw [card_erase_of_mem hx]; omega)
    obtain ⟨yx,hy'⟩ := mem_erase.mp hy
    have dj : Disjoint U (B i) := by
      apply disjoint_left.mpr
      intro u hu
      rcases mem_union.mp hu with h|h
      · exact disjoint_left.mp (H.apart p hp i his ip.symm) (mem_sdiff.mp h).1
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have ji : j ≠ i := by intro e; subst j; exact hnot hj
      exact disjoint_left.mp (H.apart j (mem_erase.mp (st hj)).2 i his ji) (ok j hj).2.1
    have enough : 3 ≤ (B i \ ban i).card := by
      have h := le_card_sdiff (ban i) (B i)
      rw [H.size i his] at h
      have := budget i hi
      omega
    obtain ⟨v,hv,w,hw0,gu,gi⟩ := trade_from (H.flex p hp) (H.flex i his) g (H.good i his) dj
      (mem_union_left _ hx) (mem_union_left _ hy') yx.symm (show B i \ ban i ⊆ B i from sdiff_subset) enough
    obtain ⟨hw,hwF⟩ := mem_sdiff.mp hw0
    have vin : v ∈ F := by
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> assumption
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
      · simpa using hwF
      rw [Function.update_of_ne (fresh j hj)]
      exact avoid j hj

def Avoid (S : Finset ι) (B : ι → Finset α) (G : ι → Finset α → Prop)
    (F : ι → ι → Finset α) :=
  ∃ A : ι → ι → α,
    (∀ i ∈ S, ∀ j ∈ S, A i j ∈ B i) ∧
    (∀ i ∈ S, Set.InjOn (A i) S) ∧
    (∀ j ∈ S, G j (S.image fun i => A i j)) ∧
    ∀ i ∈ S, ∀ j ∈ S, A i j ∉ F i j

/-- Remove one completed column. Each other column reserves its element
of row p. The corresponding row loses exactly the element sent to p. -/
theorem step_avoiding (H : Instance S B G) {p : ι} (hp : p ∈ S)
    (F : ι → ι → Finset α) (free : ∀ j ∈ S, F p j = ∅)
    (budget : ∀ i ∈ S.erase p, (F i p).card + 3 ≤ S.card)
    (ih : ∀ (B' : ι → Finset α) (G' : ι → Finset α → Prop), Instance (S.erase p) B' G' → Avoid (S.erase p) B' G' F) :
    Avoid S B G F := by
  let T := S.erase p
  obtain ⟨a,b,inj,ok,g,avoid⟩ := partial_star_avoiding H hp (fun i => F i p) budget T (by exact subset_rfl)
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
    · subst i; simp [free j hj]
    by_cases jp : j = p
    · subst j; simpa [A,ip] using avoid i (inT hi ip)
    simpa [A,ip,jp] using rest i (inT hi ip) j (inT hj jp)

theorem step (H : Instance S B G) (big : 4 ≤ S.card) {p : ι} (hp : p ∈ S)
    (ih : ∀ (B' : ι → Finset α) (G' : ι → Finset α → Prop), Instance (S.erase p) B' G' → Solved (S.erase p) B' G') :
    Solved S B G := by
  have h : Avoid S B G (fun _ _ => ∅) := by
    apply step_avoiding H hp (fun _ _ => ∅) (by simp) (by intro i _; simp only [card_empty]; omega)
    intro B' G' prev
    obtain ⟨A,m,i,g⟩ := ih B' G' prev
    exact ⟨A,m,i,g,by simp⟩
  obtain ⟨A,m,i,g,_⟩ := h
  exact ⟨A,m,i,g⟩

end Paving
