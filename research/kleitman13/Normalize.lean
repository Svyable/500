import Lower
import Compression
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false
set_option warningAsError true

namespace Kleitman13

def exchange (i j : Ground) (A : Finset Ground) : Finset Ground :=
  A.map (Equiv.swap i j).toEmbedding

lemma exchange_mem {i j x : Ground} {A : Finset Ground} :
    x ∈ exchange i j A ↔ Equiv.swap i j x ∈ A := by
  change x ∈ A.map (Equiv.swap i j).toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨Equiv.swap i j x, h, by simp⟩

lemma exchange_exchange (i j : Ground) (A : Finset Ground) :
    exchange i j (exchange i j A) = A := by
  ext x; simp [exchange_mem]

lemma exchange_injective (i j : Ground) : Function.Injective (exchange i j) :=
  Finset.map_injective _

lemma exchange_of_single {i j : Ground} {A : Finset Ground} (hi : i ∉ A) (hj : j ∈ A) :
    exchange i j A = insert i (A.erase j) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  ext x
  rw [exchange_mem, Finset.mem_insert, Finset.mem_erase]
  by_cases hxi : x = i
  · subst x; simp [hj]
  by_cases hxj : x = j
  · subst x; simp [hi,hxi]
  simp [Equiv.swap_apply_of_ne_of_ne hxi hxj,hxi,hxj]

def move (F : Family) (i j : Ground) (S : Finset Ground) : Finset Ground :=
  if j ∈ S ∧ i ∉ S ∧ exchange i j S ∉ F then exchange i j S else S

def shifted (F : Family) (i j : Ground) : Family := F.image (move F i j)

lemma move_injOn (F : Family) (i j : Ground) :
    Set.InjOn (move F i j) (↑F : Set (Finset Ground)) := by
  intro A ha B hb he
  unfold move at he
  split at he <;> split at he
  · exact exchange_injective _ _ he
  · rename_i hm _
    exact False.elim (hm.2.2 (he.symm ▸ hb))
  · rename_i _ hm
    exact False.elim (hm.2.2 (he ▸ ha))
  · exact he

theorem shifted_card (F : Family) (i j : Ground) : (shifted F i j).card = F.card :=
  Finset.card_image_of_injOn (move_injOn F i j)

lemma new_member {F : Family} {i j : Ground} {S : Finset Ground}
    (h : S ∈ shifted F i j) (hn : S ∉ F) :
    i ∈ S ∧ j ∉ S ∧ exchange i j S ∈ F := by
  obtain ⟨A,ha,he⟩ := Finset.mem_image.mp h
  unfold move at he
  split at he
  · rename_i hm
    subst S
    exact ⟨by simpa [exchange_mem] using hm.1,
      by simpa [exchange_mem] using hm.2.1,
      by simpa [exchange_exchange] using ha⟩
  · exact False.elim (hn (he ▸ ha))

lemma retained_right {F : Family} {i j : Ground} {S : Finset Ground}
    (h : S ∈ shifted F i j) (hi : i ∉ S) (hj : j ∈ S) :
    exchange i j S ∈ F := by
  obtain ⟨A,ha,he⟩ := Finset.mem_image.mp h
  unfold move at he
  split at he
  · rename_i hm
    exact False.elim (hi (he ▸ (exchange_mem.mpr (by simpa using hm.1))))
  · rename_i hm
    subst A
    by_contra! hx
    exact hm ⟨hj,hi,hx⟩

theorem shifted_noFour {F : Family} (i j : Ground) (hF : ¬ HasFour F) :
    ¬ HasFour (shifted F i j) := by
  rintro ⟨A, hinj, hA, hdis⟩
  by_cases hAll : ∀ k, A k ∈ F
  · exact hF ⟨A, hinj, hAll, hdis⟩
  push Not at hAll
  obtain ⟨r,hr⟩ := hAll
  have hnew := new_member (hA r) hr
  apply hF
  refine ⟨fun k => exchange i j (A k), fun _ _ he => hinj (exchange_injective i j he), ?_, ?_⟩
  · intro k
    by_cases he : k=r
    · subst k; exact hnew.2.2
    have hnoI : i ∉ A k := Finset.disjoint_left.mp (hdis (Ne.symm he)) hnew.1
    by_cases hj : j ∈ A k
    · exact retained_right (hA k) hnoI hj
    have hOld : A k ∈ F := by
      by_contra! hnot
      exact hnoI (new_member (hA k) hnot).1
    have hex : exchange i j (A k) = A k := by
      ext x
      rw [exchange_mem]
      by_cases hxi : x=i
      · subst x; simp [hnoI,hj]
      by_cases hxj : x=j
      · subst x; simp [hnoI,hj]
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    change exchange i j (A k) ∈ F
    rwa [hex]
  · intro x y hxy
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp (hdis hxy) (exchange_mem.mp hz) (exchange_mem.mp hz')


theorem replace_empty (F : Family) (hF : ¬ HasFour F) :
    ∃ G : Family, G.card = F.card ∧ ∅ ∉ G ∧ ¬ HasFour G := by
  by_cases hem : ∅ ∈ F
  · have hx : ∃ x : Ground, ({x} : Finset Ground) ∉ F := by
      by_contra! hall
      apply hF
      let X : Fin 4 → Ground := fun k => ⟨k.val, by omega⟩
      have hX : Function.Injective X := fun a b he =>
        Fin.ext (congrArg (fun q : Ground => q.val) he)
      refine ⟨fun k => {X k}, ?_, fun k => hall (X k), ?_⟩
      · intro a b he
        exact hX (Finset.singleton_injective he)
      · intro a b hab
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        have ha : z = X a := Finset.mem_singleton.mp hz
        have hb : z = X b := Finset.mem_singleton.mp hz'
        exact hab (hX (ha.symm.trans hb))
    obtain ⟨x,hx⟩ := hx
    let T : Finset Ground := {x}
    let G := insert T (F.erase ∅)
    have hT : T ∉ F.erase ∅ := fun h => hx (Finset.mem_erase.mp h).2
    refine ⟨G, ?_, ?_, ?_⟩
    · dsimp only [G]
      rw [Finset.card_insert_of_notMem hT, Finset.card_erase_of_mem hem]
      have hp : 0 < F.card := Finset.card_pos.mpr ⟨_,hem⟩
      omega
    · simp [G,T]
    rintro ⟨A,ha,hmem,hdis⟩
    have hOld : ∀ k, A k ≠ T → A k ≠ ∅ ∧ A k ∈ F := fun k hk =>
      Finset.mem_erase.mp ((Finset.mem_insert.mp (hmem k)).resolve_left hk)
    by_cases ht : ∃ k, A k = T
    · obtain ⟨r,hr⟩ := ht
      let B : Fin 4 → Finset Ground := fun k => if k=r then ∅ else A k
      apply hF
      have hnot : ∀ k, k ≠ r → A k ≠ T ∧ A k ≠ ∅ ∧ A k ∈ F := by
        intro k hk
        have hh : A k ≠ T := fun he => hk (ha (he.trans hr.symm))
        exact ⟨hh,hOld k hh⟩
      refine ⟨B, ?_, ?_, ?_⟩
      · intro a b he
        by_cases har : a=r
        · subst a
          by_cases hbr : b=r
          · exact hbr.symm
          · simp [B,hbr] at he
            exact False.elim ((hnot b hbr).2.1 he.symm)
        · by_cases hbr : b=r
          · subst b
            simp [B,har] at he
            exact False.elim ((hnot a har).2.1 he)
          · exact ha (by simpa [B,har,hbr] using he)
      · intro k
        by_cases hk : k=r
        · simpa [B,hk] using hem
        · simpa [B,hk] using (hnot k hk).2.2
      · intro a b hne
        by_cases ha' : a=r
        · simp [B,ha']
        by_cases hb' : b=r
        · simp [B,hb']
        simpa [B,ha',hb'] using hdis hne
    · exact hF ⟨A,ha,fun k => (hOld k (fun he => ht ⟨k,he⟩)).2,hdis⟩
  · exact ⟨F,rfl,hem,hF⟩

def setCost (A : Finset Ground) : ℕ := ∑ x ∈ A, x.val

def familyCost (F : Family) : ℕ := ∑ A ∈ F, setCost A

theorem move_nonincrease (F : Family) {i j : Ground} (hij : i < j) (A : Finset Ground) :
    setCost (move F i j A) ≤ setCost A := by
  unfold move
  split
  · rename_i hm
    rw [exchange_of_single hm.2.1 hm.1]
    unfold setCost
    rw [Finset.sum_insert (fun h => hm.2.1 (Finset.mem_erase.mp h).2),
      ← Finset.sum_erase_add A (fun x => x.val) hm.1]
    simpa [Nat.add_comm] using Nat.add_le_add_right hij.le (∑ x ∈ A.erase j, x.val)
  · exact le_rfl

theorem shifts_lower_cost (F : Family) {i j : Ground} {A : Finset Ground}
    (hij : i < j) (hA : A ∈ F) (hi : i ∉ A) (hj : j ∈ A) (hex : exchange i j A ∉ F) :
    familyCost (shifted F i j) < familyCost F := by
  unfold familyCost shifted
  rw [Finset.sum_image (move_injOn F i j)]
  apply Finset.sum_lt_sum (fun T _ => move_nonincrease F hij T)
  refine ⟨A,hA,?_⟩
  rw [move,if_pos ⟨hj,hi,hex⟩,exchange_of_single hi hj]
  unfold setCost
  rw [Finset.sum_insert (fun h => hi (Finset.mem_erase.mp h).2),
    ← Finset.sum_erase_add A (fun x => x.val) hj]
  simpa [Nat.add_comm] using Nat.add_lt_add_right hij (∑ x ∈ A.erase j, x.val)


def up (F : Family) : Family :=
  ((Finset.univ : Finset Ground).powerset).filter fun T => ∃ S ∈ F, S ⊆ T

lemma up_mem {F : Family} {T : Finset Ground} : T ∈ up F ↔ ∃ S ∈ F, S ⊆ T := by
  simp [up]

lemma subset_up (F : Family) : F ⊆ up F := fun T h => up_mem.mpr ⟨T,h,Finset.Subset.refl _⟩

lemma up_noEmpty {F : Family} (h : ∅ ∉ F) : ∅ ∉ up F := by
  rintro hh
  obtain ⟨S,hS,hsub⟩ := up_mem.mp hh
  exact h ((Finset.eq_empty_iff_forall_notMem.mpr
    (fun v hv => Finset.notMem_empty v (hsub hv))) ▸ hS)

lemma up_noFour {F : Family} (hem : ∅ ∉ F) (hF : ¬ HasFour F) : ¬ HasFour (up F) := by
  rintro ⟨A,_,hA,hdis⟩
  choose B hB hsub using fun k => up_mem.mp (hA k)
  have hBdis : Pairwise fun k l => Disjoint (B k) (B l) :=
    fun k l hkl => Disjoint.mono (hsub k) (hsub l) (hdis hkl)
  have hBi : Function.Injective B := by
    intro k l he
    by_contra! hne
    have hnot : (B k).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => hem (h ▸ hB k))
    obtain ⟨v,hv⟩ := hnot
    exact Finset.disjoint_left.mp (hBdis hne) hv (he ▸ hv)
  exact hF ⟨B,hBi,hB,hBdis⟩

lemma shifted_noEmpty {F : Family} (hem : ∅ ∉ F) (i j : Ground) :
    ∅ ∉ shifted F i j := by
  rintro h
  obtain ⟨A,hA,he⟩ := Finset.mem_image.mp h
  unfold move at he
  split at he
  · have h0 : exchange i j (∅ : Finset Ground) = ∅ := by simp [exchange]
    exact hem ((exchange_injective _ _ (he.trans h0.symm)) ▸ hA)
  · exact hem (he ▸ hA)

lemma family_bound (F : Family) : F.card ≤ 8192 := by
  have hs : F ⊆ (Finset.univ : Finset Ground).powerset :=
    fun A _ => Finset.mem_powerset.mpr (Finset.subset_univ A)
  have h := Finset.card_le_card hs
  simpa [Finset.card_powerset] using h

/-- The maximum is attained by a shifted, upward, empty-free family.
This composes shift preservation, maximality, and the decreasing weight. -/
theorem normalize (F : Family) (hF : ¬ HasFour F) :
    ∃ G : Family, F.card ≤ G.card ∧ ∅ ∉ G ∧ ¬ HasFour G ∧ ShiftUpset G := by
  classical
  obtain ⟨B,hcard,hEmpty,hNoFour⟩ := replace_empty F hF
  let good : ℕ → Prop := fun n => ∃ A : Family, A.card = n ∧ ∅ ∉ A ∧ ¬ HasFour A
  let m := Nat.findGreatest good 8192
  have hgood : good B.card := ⟨B,rfl,hEmpty,hNoFour⟩
  have hm : good m := Nat.findGreatest_spec (family_bound B) hgood
  have hBm : B.card ≤ m := Nat.le_findGreatest (family_bound B) hgood
  have hmax : ∀ A : Family, ∅ ∉ A → ¬ HasFour A → A.card ≤ m :=
    fun A he hn => Nat.le_findGreatest (family_bound A) ⟨A,rfl,he,hn⟩
  let obj : ℕ → Prop := fun t => ∃ A : Family,
      A.card = m ∧ ∅ ∉ A ∧ ¬ HasFour A ∧ familyCost A = t
  have hex : ∃ t, obj t := by
    obtain ⟨A,hn,he,hmf⟩ := hm
    exact ⟨familyCost A,A,hn,he,hmf,rfl⟩
  obtain ⟨G,hG,hGE,hGM,hGC⟩ := Nat.find_spec hex
  have hminimal : ∀ A : Family, A.card = m → ∅ ∉ A → ¬ HasFour A →
      familyCost G ≤ familyCost A := fun A hn he hf => by
    rw [hGC]
    exact Nat.find_min' hex ⟨A,hn,he,hf,rfl⟩
  refine ⟨G,by omega,hGE,hGM,⟨?_,?_⟩⟩
  · intro S T hS hST
    have hUG : up G = G := (Finset.eq_of_subset_of_card_le (subset_up G)
      (by rw [hG]; exact hmax (up G) (up_noEmpty hGE) (up_noFour hGE hGM))).symm
    rw [← hUG]
    exact up_mem.mpr ⟨S,hS,hST⟩
  · intro i j S hij hi hj hS
    rw [← exchange_of_single hi hj]
    by_contra! h
    have hcost := shifts_lower_cost G hij hS hi hj h
    have hmin := hminimal (shifted G i j) ((shifted_card G i j).trans hG)
      (shifted_noEmpty hGE i j) (shifted_noFour i j hGM)
    exact (not_lt_of_ge hmin) hcost

#print axioms shifted_card
#print axioms shifted_noFour
#print axioms replace_empty
#print axioms shifts_lower_cost
#print axioms normalize
end Kleitman13
