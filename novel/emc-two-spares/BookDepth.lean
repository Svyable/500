import BookHereditary
import Partition

/-!
# Bounded-exterior-matching book proof

The hereditary book argument extends from intersecting exterior rows to
an exterior matching bound q. A common (q+1)-row sample works for every
mark depth simultaneously; only the tail length changes. All completions
are actual finite host matchings, and no density independence is assumed.
-/

open Finset TwoSpares Rainbow
open scoped BigOperators

namespace BookDepth

/-- Number of lower rows with exactly i+1 marks, with the rank boundary
included rather than treating natural subtraction as an extra layer. -/
def weight (m E t i : ℕ) : ℕ :=
  if i<t then m.choose (i+1)*E.choose (t-(i+1)) else 0

def prefixCost (w : ℕ→ℕ) (q : ℕ) : ℕ := ∑ i∈range q,w i

/-- Adjacent binomial tariff: every deeper layer costs at most half
the preceding layer, including the finite rank cutoff. -/
theorem weight_half (m t i : ℕ) (hm : 1≤m) (ht : 1≤t) :
    2*weight m ((m+1)*t) t (i+1)≤weight m ((m+1)*t) t i := by
  by_cases hi : i+1<t
  · let E := (m+1)*t
    let j := i+1
    let A (k : ℕ) := m.choose k * E.choose (t-k)
    let D := E-(t-j-1)
    have hj : 1≤j := by dsimp [j]; omega
    have hjt : j<t := hi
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
    have hr := Nat.le_of_mul_le_mul_right hs hDpos
    simpa only [weight,ite_eq_left hi,ite_eq_left (show i<t by omega)] using hr
  · simp [weight,hi]

/-- Monotonicity follows from the half-step tariff. -/
theorem antitone_of_half (w : ℕ→ℕ) (hw : ∀ i,2*w (i+1)≤w i) : Antitone w := by
  apply antitone_nat_of_succ_le
  intro i
  have := hw i
  omega

/-- A larger prefixCost has weakly smaller mean. This exact integer
inequality keeps the shared accepted-count distribution. -/
theorem prefix_average (w : ℕ→ℕ) (hw : Antitone w) {d q : ℕ} (hd : d≤q) :
    d*prefixCost w q≤q*prefixCost w d := by
  let R := ∑ j∈range (q-d),w (d+j)
  have hp : prefixCost w q=prefixCost w d+R := by
    unfold prefixCost
    rw [show q=d+(q-d) by omega,sum_range_add]
  have hc : d*R≤(q-d)*prefixCost w d := by
    calc
      _ = ∑ i∈range d,∑ j∈range (q-d),w (d+j) := by simp [R]
      _ ≤ ∑ i∈range d,∑ _j∈range (q-d),w i :=
        sum_le_sum fun i hi => sum_le_sum fun j _ => hw (by have := mem_range.mp hi; omega)
      _ = _ := by simp [prefixCost,←mul_sum]
  rw [hp,Nat.mul_add]
  have hq : q*prefixCost w d=d*prefixCost w d+(q-d)*prefixCost w d := by
    rw [←add_mul, Nat.add_sub_of_le hd]
  omega

/-- The tail from i has total cost at most twice the first tariff,
uniformly in its length. -/
theorem geometric_tail (w : ℕ→ℕ) (hw : ∀ i,2*w (i+1)≤w i) (i n : ℕ) :
    (∑ j∈range n,w (i+j))≤2*w i := by
  have h (n : ℕ) : (∑ j∈range n,w (i+j))+2*w (i+n)≤2*w i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have hstep := hw (i+n)
      have hidx : i+(n+1)=i+n+1 := by omega
      rw [hidx]
      omega
  have := h n
  omega

/-- The first q layers pay the entire lower-star count when multiplied
by q+1 rather than q. No lower-bound assumption on q versus rank. -/
theorem prefix_covers (w : ℕ→ℕ) (hw : ∀ i,2*w (i+1)≤w i)
    {q t : ℕ} (hq : 1≤q) (hzero : ∀ i,t≤i→w i=0) :
    q*prefixCost w t≤(q+1)*prefixCost w q := by
  have hant := antitone_of_half w hw
  by_cases hqt : q≤t
  · let R := ∑ j∈range (t-q),w (q+j)
    have hp : prefixCost w t=prefixCost w q+R := by
      unfold prefixCost
      rw [show t=q+(t-q) by omega,sum_range_add]
    have hR : R≤w (q-1) := by
      have h := geometric_tail w hw q (t-q)
      have h' := hw (q-1)
      rw [show q-1+1=q by omega] at h'
      exact h.trans h'
    have hc : q*w (q-1)≤prefixCost w q := by
      calc
        _ = ∑ i∈range q,w (q-1) := by simp
        _ ≤ _ := sum_le_sum fun i hi => hant (by have := mem_range.mp hi; omega)
    have hR' := (Nat.mul_le_mul_left q hR).trans hc
    rw [hp,Nat.mul_add,Nat.add_mul,one_mul]
    omega
  · have hqt' : t≤q := by omega
    have hp : prefixCost w q=prefixCost w t := by
      unfold prefixCost
      rw [show q=t+(q-t) by omega,sum_range_add]
      have hz : (∑ j∈range (q-t),w (t+j))=0 :=
        sum_eq_zero fun j _ => hzero _ (by omega)
      rw [hz,add_zero]
    rw [hp,Nat.add_mul,one_mul]
    omega

/-- Actual ordinary lower-star mass, decomposed by positive marked depth. -/
theorem weight_prefix_eq (m E t : ℕ) :
    prefixCost (weight m E t) t=(m+E).choose t-E.choose t := by
  let A (j : ℕ) := m.choose j*E.choose (t-j)
  have hcount : (m+E).choose t=∑ j∈range (t+1),A j := by
    rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [sum_range_succ'] at hcount
  have h0 : A 0=E.choose t := by simp [A]
  rw [h0] at hcount
  rw [hcount,Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  simp [weight,mem_range.mp hi,A]

section Sample
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A tail is missing at marked depth j when j disjoint retained
exterior upper rows avoid it. At j>t there is no lower layer. -/
noncomputable def badDepth (A : Finset (Finset α)) (t j : ℕ) : Finset (Finset α) := by
  classical
  exact (layer α (t-j)).filter fun T => j≤t ∧ ∃ M⊆A, M.card=j ∧
      (∀ a∈M,∀ b∈M,a≠b→Disjoint a b) ∧ ∀ a∈M,Disjoint a T

/-- Common-frame depth count. The two-sided score is the true number
of accepted exterior rows, not independently sampled depth events. -/
theorem sampled_depth_tariff (A : Finset (Finset α)) (m t q : ℕ)
    (hm : 1≤m) (ht : 1≤t) (hq : 1≤q)
    (hE : Fintype.card α=(m+1)*t) (room : (q+1)*(t+1)+(t-1)≤Fintype.card α)
    (hA : A⊆layer α (t+1)) (hcap : MatchingBound A q) :
    ((m+Fintype.card α).choose t-(Fintype.card α).choose t)*A.card ≤
      (Fintype.card α).choose (t+1)*
        (∑ i∈range q,m.choose (i+1)*(badDepth A t (i+1)).card) := by
  classical
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq (s:=(univ : Finset α)) (n:=t-1)
    (by rw [card_univ]; omega)
  obtain ⟨B,hB,cB,sB,_,_⟩ := PartitionEMC.extend (r:=t+1) (by omega)
    (A:=∅) (by simp [PartitionEMC.Block]) ((univ : Finset α)\T)
    (by simp) (q+1) (by rw [card_sdiff_of_subset hT,card_univ,cT]; omega)
  let p := Fintype.card (Equiv.Perm α)
  let E := Fintype.card α
  let D := E.choose (t+1)
  let w := weight m E t
  let a (X : Finset α) : ℕ := if X∈A then 1 else 0
  let accepted (σ : Equiv.Perm α) := (B.map
    ⟨fun X => X.map σ.toEmbedding,map_injective _⟩).filter fun X=>X∈A
  let d (σ : Equiv.Perm α) : ℕ := (accepted σ).card
  have hSub (σ : Equiv.Perm α) : accepted σ⊆A := by
    intro X hx
    exact (mem_filter.mp hx).2
  have hPair (σ : Equiv.Perm α) : ∀ X∈accepted σ,∀ Y∈accepted σ,X≠Y→Disjoint X Y := by
    intro X hx Y hy hne
    obtain ⟨U,hu,rfl⟩ := mem_map.mp (mem_filter.mp hx).1
    obtain ⟨V,hv,rfl⟩ := mem_map.mp (mem_filter.mp hy).1
    exact (disjoint_map _).mpr (hB.2 _ hu _ hv (fun h=>hne (congrArg (fun X=>X.map σ.toEmbedding) h)))
  have hd (σ : Equiv.Perm α) : d σ≤q := hcap _ (hSub σ) (hPair σ)
  have hscore (σ : Equiv.Perm α) : d σ=∑ X∈B,a (X.map σ.toEmbedding) := by
    dsimp [d,accepted]
    rw [card_filter]
    rw [sum_map]
    rfl
  have hmean : D*(∑ σ : Equiv.Perm α,d σ)=p*(q+1)*A.card := by
    simp_rw [hscore]
    rw [sum_comm,mul_sum]
    have hrow (X : Finset α) (hX : X∈B) :
        D*(∑ σ : Equiv.Perm α,a (X.map σ.toEmbedding))=p*A.card := by
      have h := TwoSpares.average a (hB.1 X hX)
      have ha : (∑ Y∈layer α (t+1),a Y)=A.card := by simp [a,inter_eq_right.mpr hA]
      rw [ha] at h
      exact h
    rw [sum_congr rfl hrow,sum_const,nsmul_eq_mul,cB]
    simp only [Nat.cast_id]
    ring
  have hcharge (i : ℕ) :
      w i*(∑ σ : Equiv.Perm α, if i<d σ then 1 else 0)≤
        p*(m.choose (i+1)*(badDepth A t (i+1)).card) := by
    by_cases hi : i<t
    · obtain ⟨U,hU,cU⟩ := exists_subset_card_eq (s:=T) (n:=t-(i+1)) (by omega)
      let b (X : Finset α) : ℕ := if X∈badDepth A t (i+1) then 1 else 0
      have hpoint (σ : Equiv.Perm α) : (if i<d σ then 1 else 0)≤b (U.map σ.toEmbedding) := by
        by_cases hdi : i<d σ
        · obtain ⟨M,hM,cM⟩ := exists_subset_card_eq (s:=accepted σ) (n:=i+1) (by exact hdi)
          have hbad : U.map σ.toEmbedding∈badDepth A t (i+1) := by
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,cU]⟩,
              by omega,M,hM.trans (hSub σ),cM,?_,?_⟩
            · intro X hx Y hy ne
              exact hPair σ _ (hM hx) _ (hM hy) ne
            · intro X hx
              obtain ⟨Y,hy,rfl⟩ := mem_map.mp (mem_filter.mp (hM hx)).1
              apply (disjoint_map _).mpr
              exact disjoint_left.mpr fun x hx' hu =>
                (mem_sdiff.mp (sB Y hy hx')).2 (hU hu)
          simp [hdi,b,hbad]
        · simp [hdi]
      have hh := sum_le_sum (s:=univ) fun σ _ => hpoint σ
      have hB' : badDepth A t (i+1)⊆layer α (t-(i+1)) := filter_subset _ _
      have hmass : ∑ X∈layer α (t-(i+1)),b X=(badDepth A t (i+1)).card := by
        simp [b,inter_eq_right.mpr hB']
      have hav := TwoSpares.average b cU
      rw [hmass] at hav
      have hb := (Nat.mul_le_mul_left (E.choose (t-(i+1))) hh).trans hav.le
      calc
        _ = m.choose (i+1)*(E.choose (t-(i+1))*
            (∑ σ : Equiv.Perm α,if i<d σ then 1 else 0)) := by
          simp [w,weight,hi,mul_assoc]
        _ ≤ m.choose (i+1)*(p*(badDepth A t (i+1)).card) :=
          Nat.mul_le_mul_left _ hb
        _ = _ := by ring
    · simp [w,weight,hi]
  have hsumcharge :
      (∑ σ : Equiv.Perm α,prefixCost w (d σ))≤
        p*(∑ i∈range q,m.choose (i+1)*(badDepth A t (i+1)).card) := by
    calc
      _ = ∑ σ : Equiv.Perm α,∑ i∈range q, w i*(if i<d σ then 1 else 0) := by
        apply sum_congr rfl
        intro σ _
        have hf : (range q).filter (fun i=>i<d σ)=range (d σ) := by
          ext i
          simp only [mem_filter,mem_range]
          exact ⟨fun h=>h.2,fun h=>⟨h.trans_le (hd σ),h⟩⟩
        unfold prefixCost
        rw [←hf,sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : i<d σ <;> simp [hi]
      _ = ∑ i∈range q,w i*(∑ σ : Equiv.Perm α, if i<d σ then 1 else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i∈range q,p*(m.choose (i+1)*(badDepth A t (i+1)).card) :=
        sum_le_sum fun i _=>hcharge i
      _ = _ := by rw [mul_sum]
  have hw : ∀ i,2*w (i+1)≤w i := by
    intro i
    dsimp [w,E]
    rw [hE]
    exact weight_half m t i hm ht
  have hmarg : prefixCost w q*(∑ σ : Equiv.Perm α,d σ)≤
      q*(∑ σ : Equiv.Perm α,prefixCost w (d σ)) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro σ _
    rw [Nat.mul_comm (prefixCost w q)]
    exact prefix_average w (antitone_of_half w hw) (hd σ)
  have hcover : q*((m+E).choose t-E.choose t)≤(q+1)*prefixCost w q := by
    rw [←weight_prefix_eq]
    exact prefix_covers w hw hq (fun i hi=>by simp [w,weight,show ¬i<t by omega])
  let M := ∑ i∈range q,m.choose (i+1)*(badDepth A t (i+1)).card
  have hfinal : (p*q)*(((m+E).choose t-E.choose t)*A.card)≤(p*q)*(D*M) := by
    calc
      _ = p*A.card*(q*((m+E).choose t-E.choose t)) := by ring
      _ ≤ p*A.card*((q+1)*prefixCost w q) := Nat.mul_le_mul_left _ hcover
      _ = prefixCost w q*(p*(q+1)*A.card) := by ring
      _ = prefixCost w q*(D*(∑ σ : Equiv.Perm α,d σ)) := by rw [hmean]
      _ = D*(prefixCost w q*(∑ σ : Equiv.Perm α,d σ)) := by ring
      _ ≤ D*(q*(∑ σ : Equiv.Perm α,prefixCost w (d σ))) := Nat.mul_le_mul_left _ hmarg
      _ ≤ D*(q*(p*M)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left q hsumcharge)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.mul_pos Fintype.card_pos (by omega))

end Sample

section Actual
open BookEMC
variable {β : Type*} [DecidableEq β]

/-- All-depth completion: a lower row carrying j marks cannot avoid
j disjoint exterior upper rows. Those rows and its distinguished
extension overspend the used-centre budget by exactly one. -/
theorem depth_missing (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t j : ℕ) (_hm : 3≤C.card) (_ht : 1≤t) (_hj : 1≤j)
    (hW : W.card=(C.card+1)*t) (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (star : ∀ c∈C,∀ T⊆W,T.card=t→insert c T∈F)
    (J : Finset β) (hJ : J∈C.powersetCard j)
    (T : Finset W) (hT : T∈badDepth (exterior F W t) t j) :
    J∪liftExt W T∉lowerLayer F C W z t := by
  classical
  intro hlow
  obtain ⟨hJs,hJc⟩ := mem_powersetCard.mp hJ
  obtain ⟨hT',hjt,M,hM,hMc,hPair,hAway⟩ := mem_filter.mp hT
  let U := liftExt W T
  let G := M.map (liftExt W)
  let Q := G.biUnion id
  let e := insert z (J∪U)
  let P := W\(Q∪U)
  let C' := C\J
  have hU : U⊆W := liftExt_inside W T
  have hUc : U.card=t-j := by rw [liftExt_card,(mem_powersetCard.mp hT').2]
  have hGc : G.card=j := by rw [card_map,hMc]
  have hGs (X : Finset β) (hx : X∈G) : X⊆W ∧ X∈F ∧ X.card=t+1 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    have ha' := hM ha
    exact ⟨liftExt_inside W a,(mem_filter.mp ha').2,
      by rw [liftExt_card,(mem_powersetCard.mp (mem_filter.mp ha').1).2]⟩
  have hGpair : ∀ a∈G,∀ b∈G,a≠b→Disjoint a b := by
    intro a ha b hb hne
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_map.mp hb
    exact (disjoint_map _).mpr (hPair _ ha' _ hb' (fun h=>hne (congrArg _ h)))
  have hGU (a : Finset β) (ha : a∈G) : Disjoint a U := by
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    exact (disjoint_map _).mpr (hAway a' ha')
  have hQ : Q⊆W := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp hx
    exact (hGs a ha).1 hxa
  have hQc : Q.card≤j*(t+1) := by
    rw [←hGc]
    exact card_biUnion_le_card_mul G id _ (fun a ha => (hGs a ha).2.2.le)
  have hP : P⊆W := sdiff_subset
  have hCc : C'.card+j=C.card := by
    dsimp [C']
    rw [card_sdiff_of_subset hJs,hJc]
    have hh := card_le_card hJs
    omega
  have hroom : C'.card*t≤P.card := by
    dsimp [P]
    rw [card_sdiff_of_subset (union_subset hQ hU),hW]
    have hcap := card_union_le Q U
    have hbound : (C.card+1)*t=C'.card*t+j*t+t := by rw [←hCc]; ring
    have hmul : j*(t+1)=j*t+j := by ring
    omega
  have heG (a : Finset β) (ha : a∈G) : Disjoint e a := by
    refine disjoint_insert_left.mpr ⟨fun h=>hzW ((hGs a ha).1 h),disjoint_union_left.mpr ⟨?_,(hGU a ha).symm⟩⟩
    exact hsep.mono hJs (hGs a ha).1
  have hne : e∉G := fun he=>hzW ((hGs e he).1 (mem_insert_self _ _))
  have hresSub : insert e G⊆F := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact (mem_filter.mp hlow).2
    · exact (hGs _ ha).2.1
  have hresPair : ∀ a∈insert e G,∀ b∈insert e G,a≠b→Disjoint a b := by
    intro a ha b hb hne'
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · exact (hne' rfl).elim
    · exact heG b hb
    · exact (heG a ha).symm
    · exact hGpair a ha b hb hne'
  have hresCard : (insert e G).card=j+1 := by rw [card_insert_of_notMem hne,hGc]
  have hout : ∀ a∈insert e G,Disjoint a C' := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · refine disjoint_insert_left.mpr ⟨fun h=>hzC (mem_sdiff.mp h).1,
        disjoint_union_left.mpr ⟨?_,hsep.symm.mono hU sdiff_subset⟩⟩
      exact disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp hy).2 hx
    · exact hsep.symm.mono (hGs a ha).1 sdiff_subset
  have hawayG (a : Finset β) (ha : a∈G) : Disjoint a P :=
    disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp hy).2 (mem_union_left _ (mem_biUnion.mpr ⟨a,ha,hx⟩))
  have haway : ∀ a∈insert e G,Disjoint a P := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · refine disjoint_insert_left.mpr ⟨fun h=>hzW (hP h),disjoint_union_left.mpr
        ⟨hsep.mono hJs hP,disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp hy).2 (mem_union_right _ hx)⟩⟩
    · exact hawayG a ha
  by_cases hc0 : C'.card=0
  · have h := lim _ hresSub hresPair
    omega
  · have hPt : t≤P.card := (by
      have h := Nat.mul_le_mul_right t (show 1≤C'.card by omega)
      omega)
    have hl : MatchingBound F (C'.card+j) := hCc.symm ▸ lim
    have hh := full_star_reserved F (insert e G) C' P j t hl hresSub hresPair
      hout (hsep.mono sdiff_subset hP) haway
      (fun a ha X hx hcard=>star a (mem_sdiff.mp ha).1 X (hx.trans hP) hcard) hroom hPt
    omega

/-- Actual missing rows at marked depth j. -/
noncomputable def badRows (F : Finset (Finset β)) (C W : Finset β) (t j : ℕ) :
    Finset (Finset β) := by
  classical
  exact (C.powersetCard j ×ˢ badDepth (exterior F W t) t j).image
    (fun p => p.1∪liftExt W p.2)

theorem row_marks {C W J : Finset β} (hsep : Disjoint C W) (hJs : J⊆C)
    (T : Finset W) : (J∪liftExt W T)∩C=J := by
  ext x
  constructor
  · intro hx
    obtain ⟨hu,hC⟩ := mem_inter.mp hx
    exact (mem_union.mp hu).resolve_right
      (fun h=>disjoint_left.mp hsep hC (liftExt_inside W T h))
  · intro hx
    exact mem_inter.mpr ⟨mem_union_left _ hx,hJs hx⟩

theorem row_tail {C W J : Finset β} (hsep : Disjoint C W) (hJs : J⊆C)
    (T : Finset W) : (J∪liftExt W T)\C=liftExt W T := by
  ext x
  constructor
  · intro hx
    obtain ⟨hu,hC⟩ := mem_sdiff.mp hx
    exact (mem_union.mp hu).resolve_left (fun h=>hC (hJs h))
  · intro hx
    exact mem_sdiff.mpr ⟨mem_union_right _ hx,fun h=>disjoint_left.mp hsep h (liftExt_inside W T hx)⟩

theorem badRows_card (F : Finset (Finset β)) (C W : Finset β) (t j : ℕ)
    (hsep : Disjoint C W) :
    (badRows F C W t j).card=C.card.choose j*(badDepth (exterior F W t) t j).card := by
  classical
  unfold badRows
  rw [card_image_of_injOn,card_product,card_powersetCard]
  rintro ⟨J,T⟩ h₁ ⟨J',T'⟩ h₂ he
  obtain ⟨hJ,_⟩ := mem_product.mp h₁
  obtain ⟨hJ',_⟩ := mem_product.mp h₂
  change J∪liftExt W T=J'∪liftExt W T' at he
  have hJJ := congrArg (fun X : Finset β => X∩C) he
  rw [row_marks hsep (mem_powersetCard.mp hJ).1,row_marks hsep (mem_powersetCard.mp hJ').1] at hJJ
  have hTT := congrArg (fun X : Finset β => X\C) he
  rw [row_tail hsep (mem_powersetCard.mp hJ).1,row_tail hsep (mem_powersetCard.mp hJ').1] at hTT
  exact Prod.ext hJJ ((liftExt W).injective hTT)

theorem badRows_marks (F : Finset (Finset β)) (C W : Finset β) (t j : ℕ)
    (hsep : Disjoint C W) (Y : Finset β) (hY : Y∈badRows F C W t j) :
    (Y∩C).card=j := by
  obtain ⟨⟨J,T⟩,h,rfl⟩ := mem_image.mp hY
  have hJ := (mem_product.mp h).1
  rw [row_marks hsep (mem_powersetCard.mp hJ).1,(mem_powersetCard.mp hJ).2]

/-- Depths do not double-charge lower holes: the number of marked
vertices identifies the unique charged class. -/
theorem all_depth_deficit (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t q : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hW : W.card=(C.card+1)*t)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W) (lim : MatchingBound F C.card)
    (star : ∀ c∈C,∀ T⊆W,T.card=t→insert c T∈F) :
    (∑ i∈range q,C.card.choose (i+1)*(badDepth (exterior F W t) t (i+1)).card)+
      (lowerLayer F C W z t).card≤(C.card+W.card).choose t-W.card.choose t := by
  classical
  let L := (C∪W).powersetCard t\W.powersetCard t
  let H := lowerLayer F C W z t
  let f (i : ℕ) := badRows F C W t (i+1)
  have hH : H⊆L := by
    intro Y hy
    refine mem_sdiff.mpr ⟨(mem_filter.mp hy).1,?_⟩
    intro hY
    exact lower_hits_centres F C W z t hm ht hW hsep hzC hzW lim star Y hy
      (mem_powersetCard.mp hY).1
  have hs : (range q).biUnion f⊆L\H := by
    intro Y hY
    obtain ⟨i,_,hy⟩ := mem_biUnion.mp hY
    obtain ⟨⟨J,T⟩,hJT,rfl⟩ := mem_image.mp hy
    obtain ⟨hJ,hT⟩ := mem_product.mp hJT
    obtain ⟨hJs,hJc⟩ := mem_powersetCard.mp hJ
    have htj := (mem_filter.mp hT).2.1
    have hU := liftExt_inside W T
    have hdis := hsep.mono hJs hU
    have hUc : (liftExt W T).card=t-(i+1) := by rw [liftExt_card,(mem_powersetCard.mp (mem_filter.mp hT).1).2]
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (hJs.trans subset_union_left) (hU.trans subset_union_right),?_⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint hdis,hJc,hUc]; omega
    · intro hY
      have hJW : J⊆W := subset_union_left.trans (mem_powersetCard.mp hY).1
      have hJE : J=∅ := disjoint_self.mp (hsep.mono hJs hJW)
      rw [hJE,card_empty] at hJc
      omega
    · exact depth_missing F C W z t (i+1) hm ht (by omega) hW hsep hzC hzW lim star J hJ T hT
  have hd : (↑(range q) : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro Y hi hj
    have h₁ := badRows_marks F C W t (i+1) hsep Y hi
    have h₂ := badRows_marks F C W t (j+1) hsep Y hj
    omega
  have h := card_le_card hs
  rw [card_biUnion hd,card_sdiff_of_subset hH] at h
  have hcount : (∑ i∈range q,(f i).card)=
      ∑ i∈range q,C.card.choose (i+1)*(badDepth (exterior F W t) t (i+1)).card :=
    sum_congr rfl fun i _=>badRows_card F C W t (i+1) hsep
  rw [hcount] at h
  have hL : L.card=(C.card+W.card).choose t-W.card.choose t := by
    dsimp [L]
    rw [card_sdiff_of_subset (powersetCard_mono subset_union_right),card_powersetCard,
      card_powersetCard,card_union_of_disjoint hsep]
  rw [hL] at h
  have hh := card_le_card hH
  rw [hL] at hh
  change _+H.card≤_
  omega

/-- Exact Hjulskov/López two-layer count in the bounded-exterior-matching
hereditary range. q+1 exterior rows must fit beside a longest lower tail. -/
theorem two_layer_depth_book (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t q : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hq : 1≤q) (_hqm : q≤C.card)
    (hW : W.card=(C.card+1)*t) (room : (q+1)*(t+1)+(t-1)≤W.card)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (star : ∀ c∈C,∀ T⊆W,T.card=t→insert c T∈F)
    (hcap : MatchingBound (exterior F W t) q) :
    ((C.card+W.card).choose t-W.card.choose t)*
      ((C.card+W.card).choose (t+1)-(upperLayer F C W t).card) ≥
        W.card.choose (t+1)*(lowerLayer F C W z t).card := by
  let S := (C.card+W.card).choose t-W.card.choose t
  let A := (exterior F W t).card
  let M := ∑ i∈range q,C.card.choose (i+1)*(badDepth (exterior F W t) t (i+1)).card
  let H := (lowerLayer F C W z t).card
  let D := W.card.choose (t+1)
  have hd := sampled_depth_tariff (exterior F W t) C.card t q (by omega) ht hq
    (by simpa using hW) (by simpa using room) (filter_subset _ _) hcap
  rw [Fintype.card_coe] at hd
  have hmss : M+H≤S := all_depth_deficit F C W z t q hm ht hW hsep hzC hzW lim star
  have hu : D-A≤(C.card+W.card).choose (t+1)-(upperLayer F C W t).card :=
    upper_deficit F C W t hsep
  have hpay : S*A≤D*(S-H) := hd.trans (Nat.mul_le_mul_left _ (by omega))
  have hAc : A≤D := by
    dsimp [A,D]
    have h := card_le_card (show exterior F W t⊆layer W (t+1) from filter_subset _ _)
    rw [card_powersetCard,card_univ,Fintype.card_coe] at h
    exact h
  have hp : D*H≤S*(D-A) := by
    rw [Nat.mul_sub_left_distrib] at hpay ⊢
    have hDH := Nat.mul_le_mul_left D (show H≤S by omega)
    have hSA := Nat.mul_le_mul_left S hAc
    have hdS : D*S=S*D := Nat.mul_comm _ _
    omega
  exact hp.trans (Nat.mul_le_mul_left S hu)

/-- Sampling allows q=2 at k=5,r=3, while q=3 does not fit. -/
theorem depth_room_control :
    (2+1)*(2+1)+(2-1)≤(4+1)*2 ∧ ¬(3+1)*(2+1)+(2-1)≤(4+1)*2 := by decide


/-- Genuine q=2 exterior, not covered by the intersecting q=1 theorem.
Ten exterior points allow two disjoint rank-three rows and the common
three-row plus one-tail sample. -/
theorem two_matching_control :
    let A : Finset (Finset (Fin 10)) := {{0,1,2},{3,4,5}}
    A⊆layer (Fin 10) 3 ∧ MatchingBound A 2 ∧ ¬MatchingBound A 1 := by
  let A : Finset (Finset (Fin 10)) := {{0,1,2},{3,4,5}}
  have hc : A.card=2 := by decide
  have hp : ∀ a∈A,∀ b∈A,a≠b→Disjoint a b := by
    intro a ha b hb hne
    simp only [A,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hne rfl).elim
  refine ⟨by decide,?_,?_⟩
  · intro H hH _
    exact (card_le_card hH).trans hc.le
  · intro h
    have hh := h A (Subset.refl _) hp
    omega

end Actual

end BookDepth

#print axioms BookDepth.weight_half
#print axioms BookDepth.antitone_of_half
#print axioms BookDepth.prefix_average
#print axioms BookDepth.geometric_tail
#print axioms BookDepth.prefix_covers
#print axioms BookDepth.weight_prefix_eq
#print axioms BookDepth.sampled_depth_tariff

#print axioms BookDepth.depth_missing
#print axioms BookDepth.row_marks
#print axioms BookDepth.row_tail
#print axioms BookDepth.badRows_card
#print axioms BookDepth.badRows_marks
#print axioms BookDepth.all_depth_deficit
#print axioms BookDepth.two_layer_depth_book
#print axioms BookDepth.depth_room_control

#print axioms BookDepth.two_matching_control
