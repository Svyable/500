import Rainbow
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A book-proof slice of the two-layer matching inequality

An upper family containing the whole m-star, whose exterior family
is intersecting, satisfies the weighted two-layer inequality at
k=m+1≥4 and r=t+1≥2. A single-mark lower row disjoint from an exterior
upper row completes a forbidden matching. Two simultaneous exterior
tests give twice the usual normalized shadow charge. The total lower
star contains at most twice as many rows as its single-mark layer.

This is an independent hereditary case of the Hjulskov/López two-layer
inequality, not a proof of its unrestricted intermediate range.
-/

open Finset TwoSpares Rainbow
open scoped BigOperators

namespace BookEMC

/-- The lower-star count and its singleton-mark layer. -/
theorem lower_star_count (m t : ℕ) (hm : 1≤m) (ht : 1≤t) :
    ((m+(m+1)*t).choose t)-(((m+1)*t).choose t) ≤
      2*m*((m+1)*t).choose (t-1) := by
  let E := (m+1)*t
  let A (j : ℕ) := m.choose j * E.choose (t-j)
  have hstep (j : ℕ) (hj : 1≤j) (hjt : j<t) : 2*A (j+1)≤A j := by
    let D := E-(t-j-1)
    have hE : E=m*t+t := by dsimp [E]; ring
    have hD : m*t≤D := by dsimp [D]; omega
    have hDpos : 0<D := by
      have := Nat.mul_pos (by omega : 0<m) (by omega : 0<t)
      omega
    have h₁ := Nat.choose_succ_right_eq m j
    have h₂ := Nat.choose_succ_right_eq E (t-j-1)
    rw [show t-j-1+1=t-j by omega] at h₂
    have heq : (j+1)*A (j+1)*D=(m-j)*(t-j)*A j := by
      calc
        _ = (m.choose (j+1)*(j+1))*(E.choose (t-j-1)*D) := by
          simp only [A,show t-(j+1)=t-j-1 by omega]
          ring
        _ = _ := by
          dsimp [D] at *
          rw [h₁,←h₂]
          simp only [A]
          ring
    have hnum : (m-j)*(t-j)≤D :=
      (Nat.mul_le_mul (Nat.sub_le m j) (Nat.sub_le t j)).trans hD
    have hs : (2*A (j+1))*D≤A j*D := calc
      _ ≤ (j+1)*A (j+1)*D := Nat.mul_le_mul_right D
        (Nat.mul_le_mul_right (A (j+1)) (by omega))
      _ = _ := heq
      _ ≤ D*A j := Nat.mul_le_mul_right _ hnum
      _ = _ := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hs hDpos
  have hsum (s : ℕ) (hs : s<t) :
      (∑ j∈range s,A (j+1))+2*A (s+1)≤2*A 1 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ]
      have h := hstep (s+1) (by omega) (by omega)
      have hi := ih (by omega)
      omega
  have hsum' := hsum (t-1) (by omega)
  have hsum'' : (∑ j∈range t,A (j+1))≤2*A 1 := by
    have h : t=(t-1)+1 := by omega
    conv_lhs => rw [h]
    rw [sum_range_succ]
    omega
  have hcount : (m+E).choose t = ∑ j∈range (t+1), A j := by
    rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_range_succ'] at hcount
  have h0 : A 0=E.choose t := by simp [A]
  have h1 : A 1=m*E.choose (t-1) := by simp [A]
  change (m+E).choose t-E.choose t≤2*m*E.choose (t-1)
  rw [hcount,h0,Nat.add_sub_cancel]
  simpa only [h1,mul_assoc] using hsum''

section Exterior
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Lower tails disjoint from at least one retained exterior row. -/
noncomputable def badTails (A : Finset (Finset α)) (t : ℕ) : Finset (Finset α) := by
  classical
  exact (layer α (t-1)).filter fun T => ∃ a∈A, Disjoint a T

/-- Two disjoint upper tests and one lower tail. The intersecting
premise makes their accepted-row count at most one. -/
theorem double_neighborhood (A : Finset (Finset α)) (t : ℕ) (ht : 1≤t)
    (room : 2*(t+1)+(t-1)≤Fintype.card α)
    (hA : A⊆layer α (t+1))
    (hinter : ∀ a∈A,∀ b∈A,a≠b→¬Disjoint a b) :
    2*(Fintype.card α).choose (t-1)*A.card ≤
      (Fintype.card α).choose (t+1)*(badTails A t).card := by
  classical
  obtain ⟨X,hX,cX⟩ := exists_subset_card_eq (s:=(univ : Finset α)) (n:=t+1)
    (by rw [card_univ]; omega)
  obtain ⟨Y,hY,cY⟩ := exists_subset_card_eq (s:=(univ : Finset α)\X) (n:=t+1)
    (by rw [card_sdiff_of_subset hX,card_univ,cX]; omega)
  have hXY : Disjoint X Y := disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (hY hb)).2 ha
  obtain ⟨Z,hZ,cZ⟩ := exists_subset_card_eq (s:=(univ : Finset α)\(X∪Y)) (n:=t-1)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint hXY,cX,cY]; omega)
  have hXZ : Disjoint X Z := disjoint_left.mpr fun a ha hb =>
    (mem_sdiff.mp (hZ hb)).2 (mem_union_left _ ha)
  have hYZ : Disjoint Y Z := disjoint_left.mpr fun a ha hb =>
    (mem_sdiff.mp (hZ hb)).2 (mem_union_right _ ha)
  let a (T : Finset α) : ℕ := if T∈A then 1 else 0
  let b (T : Finset α) : ℕ := if T∈badTails A t then 1 else 0
  have hp (σ : Equiv.Perm α) :
      a (X.map σ.toEmbedding)+a (Y.map σ.toEmbedding)≤b (Z.map σ.toEmbedding) := by
    have hz : Z.map σ.toEmbedding ∈ layer α (t-1) :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,cZ]⟩
    have hdxy := (disjoint_map σ.toEmbedding).mpr hXY
    have hne : X.map σ.toEmbedding≠Y.map σ.toEmbedding := by
      intro he
      rw [←he] at hdxy
      have := disjoint_self.mp hdxy
      have hc := congrArg Finset.card this
      rw [card_map,cX] at hc
      change t+1=(∅ : Finset α).card at hc
      rw [card_empty] at hc
      omega
    by_cases hx : X.map σ.toEmbedding∈A
    · have hy : Y.map σ.toEmbedding∉A := fun hy => hinter _ hx _ hy hne hdxy
      have hz' : Z.map σ.toEmbedding∈badTails A t :=
        mem_filter.mpr ⟨hz,_,hx,(disjoint_map σ.toEmbedding).mpr hXZ⟩
      simp [a,b,hx,hy,hz']
    · by_cases hy : Y.map σ.toEmbedding∈A
      · have hz' : Z.map σ.toEmbedding∈badTails A t :=
          mem_filter.mpr ⟨hz,_,hy,(disjoint_map σ.toEmbedding).mpr hYZ⟩
        simp [a,b,hx,hy,hz']
      · simp [a,hx,hy]
  have h := sum_le_sum (s:=univ) (fun σ _ => hp σ)
  rw [sum_add_distrib] at h
  have ha : ∑ T∈layer α (t+1), a T=A.card := by
    simp [a,inter_eq_right.mpr hA]
  have hb : ∑ T∈layer α (t-1), b T=(badTails A t).card := by
    have hs : badTails A t⊆layer α (t-1) := filter_subset _ _
    simp [b,inter_eq_right.mpr hs]
  have hx := TwoSpares.average a cX
  have hy := TwoSpares.average a cY
  have hz := TwoSpares.average b cZ
  rw [ha] at hx hy
  rw [hb] at hz
  let p := Fintype.card (Equiv.Perm α)
  have hh : p*(2*(Fintype.card α).choose (t-1)*A.card)≤
      p*((Fintype.card α).choose (t+1)*(badTails A t).card) := by
    calc
      _ = (Fintype.card α).choose (t-1)*
          ((Fintype.card α).choose (t+1)*∑ σ : Equiv.Perm α,a (X.map σ.toEmbedding)+
           (Fintype.card α).choose (t+1)*∑ σ : Equiv.Perm α,a (Y.map σ.toEmbedding)) := by
        rw [hx,hy]; dsimp [p]; ring
      _ ≤ (Fintype.card α).choose (t+1)*
          ((Fintype.card α).choose (t-1)*∑ σ : Equiv.Perm α,b (Z.map σ.toEmbedding)) := by
        rw [←mul_add]
        calc
          _ = ((Fintype.card α).choose (t-1)*(Fintype.card α).choose (t+1))*
              ((∑ σ : Equiv.Perm α,a (X.map σ.toEmbedding))+
                (∑ σ : Equiv.Perm α,a (Y.map σ.toEmbedding))) := by ring
          _ ≤ _ := by
            rw [show (Fintype.card α).choose (t+1)*((Fintype.card α).choose (t-1)*∑ σ : Equiv.Perm α,b (Z.map σ.toEmbedding))=
              ((Fintype.card α).choose (t-1)*(Fintype.card α).choose (t+1))*∑ σ : Equiv.Perm α,b (Z.map σ.toEmbedding) by ring]
            exact Nat.mul_le_mul_left _ h
      _ = _ := by rw [hz]; dsimp [p]; ring
  exact Nat.le_of_mul_le_mul_left hh Fintype.card_pos

end Exterior


section Actual
variable {β : Type*} [DecidableEq β]

/-- Full single-centre rows in the residual pool convert a reserved
matching into a forbidden matching as soon as it overspends the
already-used centres. This is the existing rainbow reservation theorem,
not a new partition existence assumption. -/
theorem full_star_reserved (F G : Finset (Finset β)) (C P : Finset β) (d t : ℕ)
    (lim : MatchingBound F (C.card+d)) (hG : G⊆F)
    (hpair : ∀ e∈G,∀ f∈G,e≠f→Disjoint e f)
    (hout : ∀ e∈G,Disjoint e C) (hpool : Disjoint C P)
    (haway : ∀ e∈G,Disjoint e P)
    (hstar : ∀ c∈C,∀ T⊆P,T.card=t→insert c T∈F)
    (hroom : C.card*t≤P.card) (ht : t≤P.card) : G.card≤d := by
  classical
  let b : P ↪ β := Function.Embedding.subtype (·∈P)
  have h := Rainbow.forced_partial (b:=b) lim hG hpair hout
    (fun x hx => disjoint_left.mp hpool hx x.property)
    (fun e he x hx => disjoint_left.mp (haway e he) hx x.property) t
  have hh := Rainbow.lower h (by simpa using hroom)
  have hcost : Rainbow.cost C t (Rainbow.loss (Rainbow.missing F b t))=0 := by
    apply sum_eq_zero
    intro c hc
    apply sum_eq_zero
    intro X hX
    have ht' : (X.map b).card=t := by rw [card_map,(mem_powersetCard.mp hX).2]
    have hs : X.map b⊆P := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact y.property
    have he := hstar c hc _ hs ht'
    simp [Rainbow.loss,Rainbow.missing,he]
  rw [hcost] at hh
  have hc : 0<(Fintype.card P).choose t := Nat.choose_pos (by simpa using ht)
  have hm := Nat.eq_zero_of_le_zero hh
  rcases Nat.mul_eq_zero.mp hm with hzero|hzero
  · omega
  · omega

/-- Lift an exterior tuple to the actual host ground set. -/
def liftExt (W : Finset β) : Finset W ↪ Finset β :=
  ⟨fun X => X.map (Function.Embedding.subtype (·∈W)),
    map_injective _⟩

omit [DecidableEq β] in
theorem liftExt_inside (W : Finset β) (X : Finset W) : liftExt W X⊆W := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  exact y.property

omit [DecidableEq β] in
theorem liftExt_card (W : Finset β) (X : Finset W) : (liftExt W X).card=X.card :=
  card_map _

/-- All actual exterior rows, with no compression assumptions. -/
def exterior (F : Finset (Finset β)) (W : Finset β) (t : ℕ) : Finset (Finset W) :=
  (layer W (t+1)).filter fun X => liftExt W X∈F

/-- Lower links at the distinguished point, on the actual ordinary host. -/
def lowerLayer (F : Finset (Finset β)) (C W : Finset β) (z : β) (t : ℕ) :=
  ((C∪W).powersetCard t).filter fun Y => insert z Y∈F

/-- Upper deletion at the distinguished point. -/
def upperLayer (F : Finset (Finset β)) (C W : Finset β) (t : ℕ) :=
  ((C∪W).powersetCard (t+1)).filter fun Y => Y∈F

/-- If a lower row avoids all centres, its distinguished extension plus m
ordinary star rows make a forbidden matching. -/
theorem lower_hits_centres (F : Finset (Finset β)) (C W : Finset β) (z : β) (t : ℕ)
    (hm : 3≤C.card) (_ht : 1≤t) (hW : W.card=(C.card+1)*t)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (star : ∀ c∈C,∀ T⊆W,T.card=t→insert c T∈F)
    (Y : Finset β) (hY : Y∈lowerLayer F C W z t) : ¬Y⊆W := by
  intro hy
  let P := W\Y
  let e := insert z Y
  have hYc : Y.card=t := (mem_powersetCard.mp (mem_filter.mp hY).1).2
  have hc : P.card=C.card*t := by
    dsimp [P]
    rw [card_sdiff_of_subset hy,hW,hYc,Nat.add_mul,one_mul]
    omega
  have hp : P⊆W := sdiff_subset
  have hout : Disjoint e C := disjoint_insert_left.mpr
    ⟨hzC,hsep.symm.mono_left hy⟩
  have haway : Disjoint e P := disjoint_insert_left.mpr
    ⟨fun h => hzW (hp h),disjoint_left.mpr fun a ha hb => (mem_sdiff.mp hb).2 ha⟩
  have hres := full_star_reserved F {e} C P 0 t
    (by simpa using lim) (singleton_subset_iff.mpr (mem_filter.mp hY).2)
    (by simp) (by simpa using hout) (hsep.mono_right hp) (by simpa using haway)
    (fun c hc T hT hTc => star c hc T (hT.trans hp) hTc)
    (by omega) (by have := Nat.mul_le_mul_right t (show 1≤C.card by omega); omega)
  simp at hres

/-- Exact same-endpoint obstruction: a one-mark lower row cannot avoid
any retained exterior upper row. The two reserved rows use one centre. -/
theorem single_mark_tail_missing (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hW : W.card=(C.card+1)*t)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (star : ∀ c∈C,∀ T⊆W,T.card=t→insert c T∈F)
    (c : β) (hc : c∈C) (T : Finset W) (hT : T∈badTails (exterior F W t) t) :
    insert c (liftExt W T)∉lowerLayer F C W z t := by
  intro hlow
  obtain ⟨htail,A,hA,hd⟩ := mem_filter.mp hT
  let B := liftExt W A
  let U := liftExt W T
  let e := insert z (insert c U)
  let P := W\(B∪U)
  let C' := C.erase c
  have hB : B⊆W := liftExt_inside W A
  have hU : U⊆W := liftExt_inside W T
  have hBc : B.card=t+1 := by rw [liftExt_card,(mem_powersetCard.mp (mem_filter.mp hA).1).2]
  have hUc : U.card=t-1 := by rw [liftExt_card,(mem_powersetCard.mp htail).2]
  have hBU : Disjoint B U := (disjoint_map _).mpr hd
  have hP : P⊆W := sdiff_subset
  have hCc : C'.card+1=C.card := by dsimp [C']; rw [card_erase_of_mem hc]; omega
  have hPc : P.card=C'.card*t := by
    dsimp [P]
    rw [card_sdiff_of_subset (union_subset hB hU),card_union_of_disjoint hBU,hBc,hUc,hW]
    have hmul : (C.card+1)*t=C'.card*t+2*t := by
      rw [←hCc]; ring
    rw [hmul]
    omega
  have heB : Disjoint e B := disjoint_insert_left.mpr
    ⟨fun h => hzW (hB h),disjoint_insert_left.mpr
      ⟨fun h => disjoint_left.mp hsep hc (hB h),hBU.symm⟩⟩
  have hne : e≠B := fun he => hzW (hB (he ▸ mem_insert_self _ _))
  have houtB : Disjoint B C' := hsep.symm.mono hB (erase_subset _ _)
  have houte : Disjoint e C' := disjoint_insert_left.mpr
    ⟨fun h => hzC (mem_of_mem_erase h),disjoint_insert_left.mpr
      ⟨by simp [C'],hsep.symm.mono hU (erase_subset _ _)⟩⟩
  have hawayB : Disjoint B P := disjoint_left.mpr fun a ha hb =>
    (mem_sdiff.mp hb).2 (mem_union_left _ ha)
  have hawayU : Disjoint U P := disjoint_left.mpr fun a ha hb =>
    (mem_sdiff.mp hb).2 (mem_union_right _ ha)
  have hawaye : Disjoint e P := disjoint_insert_left.mpr
    ⟨fun h => hzW (hP h),disjoint_insert_left.mpr
      ⟨fun h => disjoint_left.mp hsep hc (hP h),hawayU⟩⟩
  have hsub : ({e,B} : Finset (Finset β))⊆F := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact (mem_filter.mp hlow).2
    · rw [mem_singleton.mp ha]
      exact (mem_filter.mp hA).2
  have hpair : ∀ a∈({e,B} : Finset (Finset β)),∀ b∈({e,B} : Finset (Finset β)),a≠b→Disjoint a b := by
    intro a ha b hb hab
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (hab rfl).elim
    · exact heB
    · exact heB.symm
    · exact (hab rfl).elim
  have hres := full_star_reserved F {e,B} C' P 1 t
    (by simpa [hCc] using lim) hsub hpair
    (by intro a ha; simp only [mem_insert,mem_singleton] at ha; rcases ha with rfl|rfl; exact houte; exact houtB)
    (hsep.mono (erase_subset _ _) hP)
    (by intro a ha; simp only [mem_insert,mem_singleton] at ha; rcases ha with rfl|rfl; exact hawaye; exact hawayB)
    (fun a ha T hT hTc => star a (mem_of_mem_erase ha) T (hT.trans hP) hTc)
    (by omega) (by have := Nat.mul_le_mul_right t (show 1≤C'.card by omega); omega)
  simp [hne] at hres

/-- All retained lower rows are within the lower star, and the bad tails
create disjoint missing singleton-mark rows, one per centre. -/
theorem lower_deficit (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hW : W.card=(C.card+1)*t)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (star : ∀ c∈C,∀ T⊆W,T.card=t→insert c T∈F) :
    C.card*(badTails (exterior F W t) t).card+(lowerLayer F C W z t).card≤
      (C.card+W.card).choose t-W.card.choose t := by
  classical
  let L := (C∪W).powersetCard t\W.powersetCard t
  let H := lowerLayer F C W z t
  let A := badTails (exterior F W t) t
  have hH : H⊆L := by
    intro Y hy
    refine mem_sdiff.mpr ⟨(mem_filter.mp hy).1,?_⟩
    intro hY
    exact lower_hits_centres F C W z t hm ht hW hsep hzC hzW lim star Y hy
      (mem_powersetCard.mp hY).1
  let f (x : β × Finset W) := insert x.1 (liftExt W x.2)
  have hcount : C.card*A.card≤(L\H).card := by
    rw [←card_product]
    apply card_le_card_of_injOn f
    · rintro ⟨c,T⟩ h
      obtain ⟨hc,hT⟩ := mem_product.mp h
      have hU := liftExt_inside W T
      have hUc : (liftExt W T).card=t-1 := by
        rw [liftExt_card,(mem_powersetCard.mp (mem_filter.mp hT).1).2]
      have hnot : c∉liftExt W T := fun ha => disjoint_left.mp hsep hc (hU ha)
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset (mem_union_left _ hc) (hU.trans subset_union_right),?_⟩,?_⟩,?_⟩
      · rw [card_insert_of_notMem hnot,hUc]; omega
      · intro he
        exact disjoint_left.mp hsep hc ((mem_powersetCard.mp he).1 (mem_insert_self _ _))
      · exact single_mark_tail_missing F C W z t hm ht hW hsep hzC hzW lim star c hc T hT
    · rintro ⟨c,T⟩ h₁ ⟨d,U⟩ h₂ he
      obtain ⟨hc,_⟩ := mem_product.mp h₁
      obtain ⟨hd,_⟩ := mem_product.mp h₂
      have hct : c∉liftExt W U := fun ha => disjoint_left.mp hsep hc (liftExt_inside W U ha)
      change insert c (liftExt W T)=insert d (liftExt W U) at he
      have hcd : c=d := (mem_insert.mp (he ▸ (mem_insert_self c (liftExt W T)))).resolve_right hct
      subst d
      have ht₂ : c∉liftExt W T := fun ha => disjoint_left.mp hsep hc (liftExt_inside W T ha)
      have htu : liftExt W T=liftExt W U := by
        have h' := congrArg (fun X : Finset β => X.erase c) he
        simpa [f,ht₂,hct] using h'
      exact Prod.ext rfl ((liftExt W).injective htu)
  have hL : L.card=(C.card+W.card).choose t-W.card.choose t := by
    dsimp [L]
    rw [card_sdiff_of_subset (powersetCard_mono subset_union_right),card_powersetCard,
      card_powersetCard,card_union_of_disjoint hsep]
  rw [card_sdiff_of_subset hH,hL] at hcount
  have hh := card_le_card hH
  rw [hL] at hh
  change C.card*A.card+H.card≤_
  omega


/-- Exact lifted exterior layer count. -/
theorem exterior_card (F : Finset (Finset β)) (W : Finset β) (t : ℕ) :
    (exterior F W t).card=((W.powersetCard (t+1)).filter fun X=>X∈F).card := by
  classical
  have hf : (layer W (t+1)).map (liftExt W)=W.powersetCard (t+1) := by
    apply eq_of_subset_of_card_le
    · intro X hx
      obtain ⟨Y,hy,rfl⟩ := mem_map.mp hx
      exact mem_powersetCard.mpr ⟨liftExt_inside W Y,by rw [liftExt_card,(mem_powersetCard.mp hy).2]⟩
    · rw [card_map,card_powersetCard,card_powersetCard,card_univ,Fintype.card_coe]
  have hm : (exterior F W t).map (liftExt W)=
      (W.powersetCard (t+1)).filter fun X=>X∈F := by
    ext X
    constructor
    · intro hx
      obtain ⟨Y,hy,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨liftExt_inside W Y,by rw [liftExt_card,(mem_powersetCard.mp (mem_filter.mp hy).1).2]⟩,
        (mem_filter.mp hy).2⟩
    · intro hx
      obtain ⟨hX,hF⟩ := mem_filter.mp hx
      rw [←hf] at hX
      obtain ⟨Y,hy,rfl⟩ := mem_map.mp hX
      exact mem_map.mpr ⟨Y,mem_filter.mpr ⟨hy,hF⟩,rfl⟩
  rw [←hm,card_map]

/-- Actual ordinary missing upper rows include every missing exterior row. -/
theorem upper_deficit (F : Finset (Finset β)) (C W : Finset β) (t : ℕ)
    (hsep : Disjoint C W) :
    W.card.choose (t+1)-(exterior F W t).card ≤
      (C.card+W.card).choose (t+1)-(upperLayer F C W t).card := by
  classical
  let X := W.powersetCard (t+1)
  let Y := (C∪W).powersetCard (t+1)
  let A := X.filter fun x=>x∈F
  let B := upperLayer F C W t
  have hA : A⊆X := filter_subset _ _
  have hB : B⊆Y := filter_subset _ _
  have hs : X\A⊆Y\B := by
    intro x hx
    obtain ⟨hX,hnA⟩ := mem_sdiff.mp hx
    have hY : x∈Y := powersetCard_mono subset_union_right hX
    exact mem_sdiff.mpr ⟨hY,fun hb => hnA (mem_filter.mpr ⟨hX,(mem_filter.mp hb).2⟩)⟩
  have h := card_le_card hs
  rw [card_sdiff_of_subset hA,card_sdiff_of_subset hB] at h
  have hX : X.card=W.card.choose (t+1) := card_powersetCard _ _
  have hY : Y.card=(C.card+W.card).choose (t+1) := by
    dsimp [Y]; rw [card_powersetCard,card_union_of_disjoint hsep]
  rw [hX,hY,←exterior_card F W t] at h
  exact h

/-- Hjulskov's exact integer two-layer inequality in the hereditary
full-star/intersecting-exterior case, with k=C.card+1 and r=t+1.
In fact only the full singleton-mark upper rows are required. The
ambient family is forbidden to contain k disjoint rows; the actual
lower and upper layers come from the same distinguished point. -/
theorem two_layer_book (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hW : W.card=(C.card+1)*t)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (star : ∀ c∈C,∀ T⊆W,T.card=t→insert c T∈F)
    (hinter : ∀ a∈exterior F W t,∀ b∈exterior F W t,a≠b→¬Disjoint a b) :
    ((C.card+W.card).choose t-W.card.choose t)*
      ((C.card+W.card).choose (t+1)-(upperLayer F C W t).card) ≥
        W.card.choose (t+1)*(lowerLayer F C W z t).card := by
  let S := (C.card+W.card).choose t-W.card.choose t
  let A := (exterior F W t).card
  let B := (badTails (exterior F W t) t).card
  let H := (lowerLayer F C W z t).card
  let D := W.card.choose (t+1)
  have hw : 2*(t+1)+(t-1)≤Fintype.card W := by
    rw [Fintype.card_coe,hW]
    have h := Nat.mul_le_mul_right t (show 4≤C.card+1 by omega)
    omega
  have hdouble := double_neighborhood (exterior F W t) t ht hw (filter_subset _ _) hinter
  rw [Fintype.card_coe] at hdouble
  have hs : S≤2*C.card*W.card.choose (t-1) := by
    dsimp [S]; rw [hW]
    exact lower_star_count C.card t (by omega) ht
  have hl : C.card*B+H≤S := lower_deficit F C W z t hm ht hW hsep hzC hzW lim star
  have hu : D-A≤(C.card+W.card).choose (t+1)-(upperLayer F C W t).card :=
    upper_deficit F C W t hsep
  have hpay : S*A≤D*(S-H) := calc
    _ ≤ (2*C.card*W.card.choose (t-1))*A := Nat.mul_le_mul_right _ hs
    _ = C.card*(2*W.card.choose (t-1)*A) := by ring
    _ ≤ C.card*(D*B) := Nat.mul_le_mul_left _ hdouble
    _ = D*(C.card*B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hAc : A≤D := by
    dsimp [A,D]
    have h := card_le_card (show exterior F W t⊆layer W (t+1) from filter_subset _ _)
    rw [card_powersetCard,card_univ,Fintype.card_coe] at h
    exact h
  have hp : D*H≤S*(D-A) := by
    rw [Nat.mul_sub_left_distrib] at hpay ⊢
    have hH : H≤S := by omega
    have hDH := Nat.mul_le_mul_left D hH
    have hSA := Nat.mul_le_mul_left S hAc
    have hdS : D*S=S*D := Nat.mul_comm _ _
    omega
  exact hp.trans (Nat.mul_le_mul_left S hu)

/-- Precisely one exterior point is missing from the sampling room
when k=3: the proof does not silently extend to that boundary. -/
theorem three_row_room_failure (t : ℕ) (ht : 1≤t) :
    ¬2*(t+1)+(t-1)≤3*t := by omega

end Actual


/-- Exact translation of the integer count to Hjulskov's density chord.
The two denominators are the full upper and full lower layer sizes. -/
theorem normalized_count_chord (u l ue le g h : ℕ) (hu : 0<u) (hl : 0<l)
    (hgle : g≤u) (hle : le≤l)
    (hc : (l-le)*(u-g)≥ue*h) :
    (1-(le:ℝ)/l)*((g:ℝ)/u)+((ue:ℝ)/u)*((h:ℝ)/l)≤1-(le:ℝ)/l := by
  have hu' : 0<(u:ℝ) := by exact_mod_cast hu
  have hl' : 0<(l:ℝ) := by exact_mod_cast hl
  have hc' : ((ue:ℝ)*h)≤((l:ℝ)-le)*((u:ℝ)-g) := by
    have hc₀ : ((ue*h:ℕ):ℝ)≤(((l-le)*(u-g):ℕ):ℝ) := by exact_mod_cast hc
    simpa only [Nat.cast_mul,Nat.cast_sub hle,Nat.cast_sub hgle] using hc₀
  apply (mul_le_mul_iff_left₀ (mul_pos hu' hl')).mp
  have hleft : ((1-(le:ℝ)/l)*((g:ℝ)/u)+((ue:ℝ)/u)*((h:ℝ)/l))*((u:ℝ)*l)=
      ((l:ℝ)-le)*g+ue*h := by
    field_simp <;> ring
  have hright : (1-(le:ℝ)/l)*((u:ℝ)*l)=((l:ℝ)-le)*u := by
    field_simp <;> ring
  rw [hleft,hright]
  nlinarith only [hc']

/-- With positive common denominator, the original two weights a,b
give exactly the same chord as the count normalization. -/
theorem weighted_chord_iff (D E g h : ℝ) (hp : 0<1-E+D) :
    ((1-E)/(1-E+D))*g+(D/(1-E+D))*h≤(1-E)/(1-E+D) ↔
      (1-E)*g+D*h≤1-E := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_le_div_iff_of_pos_right hp]

/-- If the exterior family is allowed two disjoint rows, the doubled
neighborhood tariff need not hold, already at r=2 and four exterior
points. The full exterior layer has six rows and only one empty tail. -/
theorem dropped_intersecting_control :
    2*(Fintype.card (Fin 4)).choose 0*(layer (Fin 4) 2).card >
      (Fintype.card (Fin 4)).choose 2*(badTails (layer (Fin 4) 2) 1).card := by
  classical
  have h : badTails (layer (Fin 4) 2) 1 = {∅} := by
    ext T
    constructor
    · intro hT
      have hc := (mem_powersetCard.mp (mem_filter.mp hT).1).2
      exact mem_singleton.mpr (card_eq_zero.mp (by omega))
    · intro hT
      obtain rfl := mem_singleton.mp hT
      refine mem_filter.mpr ⟨by simp,({0,1} : Finset (Fin 4)),?_,by simp⟩
      exact mem_powersetCard.mpr ⟨subset_univ _,by decide⟩
  rw [h,card_singleton,card_powersetCard,card_univ]
  decide

end BookEMC

#print axioms BookEMC.lower_star_count
#print axioms BookEMC.double_neighborhood

#print axioms BookEMC.full_star_reserved
#print axioms BookEMC.liftExt_inside
#print axioms BookEMC.lower_hits_centres
#print axioms BookEMC.single_mark_tail_missing
#print axioms BookEMC.lower_deficit

#print axioms BookEMC.exterior_card
#print axioms BookEMC.upper_deficit
#print axioms BookEMC.two_layer_book
#print axioms BookEMC.three_row_room_failure

#print axioms BookEMC.normalized_count_chord
#print axioms BookEMC.weighted_chord_iff
#print axioms BookEMC.dropped_intersecting_control
