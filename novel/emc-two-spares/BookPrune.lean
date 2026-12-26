import BookDeficit

/-! # Factorial depth pruning of the hereditary matching charge

The exact prefix condition permits charging only early marked depths
while the exterior matching cap and common frame stay unchanged.
A factorial ratio bound gives a uniform sufficient early cutoff.
-/

open Finset TwoSpares Rainbow BookEMC BookDepth BookDeficit
open scoped BigOperators

namespace BookPrune

/-- Exact adjacent binomial count gives factorial rather than merely
geometric decay. -/
theorem weight_factorial (m t i : ℕ) (hm : 1≤m) (ht : 1≤t) :
    (i+2)*weight m ((m+1)*t) t (i+1)≤weight m ((m+1)*t) t i := by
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
    have hs : ((j+1)*A (j+1))*D≤A j*D := calc
      _ = _ := heq
      _ ≤ D*A j := Nat.mul_le_mul_right _ hnum
      _ = _ := Nat.mul_comm _ _
    have hr := Nat.le_of_mul_le_mul_right hs hDpos
    simpa only [weight,ite_eq_left hi,ite_eq_left (show i<t by omega)] using hr
  · simp [weight,hi]


/-- The first marked layer dominates every later layer with its
factorial multiplier. -/
theorem factorial_head (w : ℕ→ℕ) (hw : ∀ i,(i+2)*w (i+1)≤w i) (i : ℕ) :
    (i+1).factorial*w i≤w 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+1=(i+1).succ by rfl,Nat.factorial_succ]
    calc
      _ = (i+1).factorial*((i+2)*w (i+1)) := by ring
      _ ≤ (i+1).factorial*w i := Nat.mul_le_mul_left _ (hw i)
      _ ≤ _ := ih

/-- All depth charges after p cost at most A_p/p, in exact
multiplicative form with no division by zero. -/
theorem factorial_tail (w : ℕ→ℕ) (hw : ∀ i,(i+2)*w (i+1)≤w i)
    (p n : ℕ) (hp : 1≤p) : p*(∑ j∈range n,w (p+j))≤w (p-1) := by
  have h (n : ℕ) : p*(∑ j∈range n,w (p+j))+w (p-1+n)≤w (p-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.mul_add]
      have hidx : p-1+n+1=p+n := by omega
      have hidx' : p-1+(n+1)=p+n := by omega
      have hstep := hw (p-1+n)
      rw [hidx] at hstep
      have hh : (p+1)*w (p+n)≤w (p-1+n) :=
        (Nat.mul_le_mul_right _ (by omega : p+1≤p-1+n+2)).trans hstep
      rw [hidx']
      rw [Nat.add_mul,one_mul] at hh
      omega
  have := h n
  omega

/-- Uniform sufficient early-depth cutoff: q≤p·p! pays the entire
lower star even when q is much larger than p. -/
theorem factorial_prefix_cover (w : ℕ→ℕ) (hw : ∀ i,(i+2)*w (i+1)≤w i)
    {p q t : ℕ} (hp : 1≤p) (hq : q≤p*p.factorial)
    (hzero : ∀ i,t≤i→w i=0) :
    q*prefixCost w t≤(q+1)*prefixCost w p := by
  by_cases hpt : p≤t
  · let R := ∑ j∈range (t-p),w (p+j)
    have hsplit : prefixCost w t=prefixCost w p+R := by
      unfold prefixCost
      rw [show t=p+(t-p) by omega,sum_range_add]
    have htail : p*R≤w (p-1) := factorial_tail w hw p (t-p) hp
    have hhead := factorial_head w hw (p-1)
    rw [show p-1+1=p by omega] at hhead
    have hfirst : w 0≤prefixCost w p :=
      single_le_sum (f:=w) (fun _ _=>Nat.zero_le _) (mem_range.mpr (by omega))
    have hbill : q*R≤prefixCost w p := calc
      _ ≤ (p*p.factorial)*R := Nat.mul_le_mul_right _ hq
      _ = p.factorial*(p*R) := by ring
      _ ≤ p.factorial*w (p-1) := Nat.mul_le_mul_left _ htail
      _ ≤ _ := hhead.trans hfirst
    rw [hsplit,Nat.mul_add,Nat.add_mul,one_mul]
    omega
  · have htp : t≤p := by omega
    have he : prefixCost w p=prefixCost w t := by
      unfold prefixCost
      rw [show p=t+(p-t) by omega,sum_range_add]
      have hz : (∑ j∈range (p-t),w (t+j))=0 :=
        sum_eq_zero fun j _=>hzero _ (by omega)
      rw [hz,add_zero]
    rw [he,Nat.add_mul,one_mul]
    omega

/-- Every q up to p·p! is supported by the actual finite binomial
prefix, not only an abstract decaying sequence. -/
theorem binomial_prefix_cover (m t p q : ℕ) (hm : 1≤m) (ht : 1≤t)
    (hp : 1≤p) (hq : q≤p*p.factorial) :
    q*((m+(m+1)*t).choose t-((m+1)*t).choose t) ≤
      (q+1)*prefixCost (weight m ((m+1)*t) t) p := by
  rw [←weight_prefix_eq]
  exact factorial_prefix_cover _ (fun i=>weight_factorial m t i hm ht) hp hq
    (fun i hi=>by simp [weight,show ¬i<t by omega])

section Sample
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Pruned common-frame tariff: enough early depth mass, rather than
all depths up to q, pays the actual lower-star score. -/
theorem sampled_prefix_tariff (A : Finset (Finset α)) (m t q ℓ : ℕ)
    (hm : 1≤m) (ht : 1≤t) (hq : 1≤q) (hℓ : ℓ≤q)
    (hE : Fintype.card α=(m+1)*t) (room : (q+1)*(t+1)+(t-1)≤Fintype.card α)
    (hA : A⊆layer α (t+1)) (hcap : MatchingBound A q)
    (hprefix : q*((m+Fintype.card α).choose t-(Fintype.card α).choose t)≤
      (q+1)*prefixCost (weight m (Fintype.card α) t) ℓ) :
    ((m+Fintype.card α).choose t-(Fintype.card α).choose t)*A.card ≤
      (Fintype.card α).choose (t+1)*
        (∑ i∈range ℓ,m.choose (i+1)*(badDepth A t (i+1)).card) := by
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
      (∑ σ : Equiv.Perm α,prefixCost w (min ℓ (d σ)))≤
        p*(∑ i∈range ℓ,m.choose (i+1)*(badDepth A t (i+1)).card) := by
    calc
      _ = ∑ σ : Equiv.Perm α,∑ i∈range ℓ, w i*(if i<d σ then 1 else 0) := by
        apply sum_congr rfl
        intro σ _
        have hf : (range ℓ).filter (fun i=>i<d σ)=range (min ℓ (d σ)) := by
          ext i
          simp [lt_min_iff]
        unfold prefixCost
        rw [←hf,sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : i<d σ <;> simp [hi]
      _ = ∑ i∈range ℓ,w i*(∑ σ : Equiv.Perm α, if i<d σ then 1 else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i∈range ℓ,p*(m.choose (i+1)*(badDepth A t (i+1)).card) :=
        sum_le_sum fun i _=>hcharge i
      _ = _ := by rw [mul_sum]
  have hw : ∀ i,2*w (i+1)≤w i := by
    intro i
    dsimp [w,E]
    rw [hE]
    exact weight_half m t i hm ht
  have hmarg : prefixCost w ℓ*(∑ σ : Equiv.Perm α,d σ)≤
      q*(∑ σ : Equiv.Perm α,prefixCost w (min ℓ (d σ))) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro σ _
    rw [Nat.mul_comm (prefixCost w ℓ)]
    by_cases hdl : d σ≤ℓ
    · rw [min_eq_right hdl]
      exact (prefix_average w (antitone_of_half w hw) hdl).trans
        (Nat.mul_le_mul_right _ hℓ)
    · rw [min_eq_left (by omega)]
      exact Nat.mul_le_mul_right _ (hd σ)
  have hcover : q*((m+E).choose t-E.choose t)≤(q+1)*prefixCost w ℓ := hprefix
  let M := ∑ i∈range ℓ,m.choose (i+1)*(badDepth A t (i+1)).card
  have hfinal : (p*q)*(((m+E).choose t-E.choose t)*A.card)≤(p*q)*(D*M) := by
    calc
      _ = p*A.card*(q*((m+E).choose t-E.choose t)) := by ring
      _ ≤ p*A.card*((q+1)*prefixCost w ℓ) := Nat.mul_le_mul_left _ hcover
      _ = prefixCost w ℓ*(p*(q+1)*A.card) := by ring
      _ = prefixCost w ℓ*(D*(∑ σ : Equiv.Perm α,d σ)) := by rw [hmean]
      _ = D*(prefixCost w ℓ*(∑ σ : Equiv.Perm α,d σ)) := by ring
      _ ≤ D*(q*(∑ σ : Equiv.Perm α,prefixCost w (min ℓ (d σ)))) := Nat.mul_le_mul_left _ hmarg
      _ ≤ D*(q*(p*M)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left q hsumcharge)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.mul_pos Fintype.card_pos (by omega))

end Sample

section Actual
variable {β : Type*} [DecidableEq β]

/-- Actual robust two-layer chord using only the charged prefix p.
The exterior matching cap q and frame room do not change when p is
pruned. Singleton holes still pay an additional strict score margin. -/
theorem two_layer_pruned_book (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t q p : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hq : 1≤q) (hpq : p≤q) (_hqm : q<C.card)
    (hW : W.card=(C.card+1)*t) (room : (q+1)*(t+1)+(t-1)≤W.card)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (hbudget : holes F C W t<((C.card-p)*t).choose t)
    (hcap : MatchingBound (exterior F W t) q)
    (hprefix : q*((C.card+W.card).choose t-W.card.choose t)≤
      (q+1)*prefixCost (weight C.card W.card t) p) :
    W.card.choose (t+1)*(lowerLayer F C W z t).card+
      ((C.card+W.card).choose t-W.card.choose t)*holes F C W t ≤
    ((C.card+W.card).choose t-W.card.choose t)*
      ((C.card+W.card).choose (t+1)-(upperLayer F C W t).card) := by
  let S := (C.card+W.card).choose t-W.card.choose t
  let A := (exterior F W t).card
  let M := ∑ i∈range p,C.card.choose (i+1)*(badDepth (exterior F W t) t (i+1)).card
  let H := (lowerLayer F C W z t).card
  let D := W.card.choose (t+1)
  have hd := sampled_prefix_tariff (exterior F W t) C.card t q p (by omega) ht hq hpq
    (by simpa using hW) (by simpa using room) (filter_subset _ _) hcap
    (by simpa using hprefix)
  rw [Fintype.card_coe] at hd
  have hmss : M+H≤S := all_depth_deficit_small F C W z t p hW hsep hzC hzW lim hbudget
  have hu : D-A+holes F C W t≤(C.card+W.card).choose (t+1)-(upperLayer F C W t).card :=
    upper_deficit_add_holes F C W t hsep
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
  change D*H+S*holes F C W t≤_
  calc
    _ ≤ S*(D-A)+S*holes F C W t := Nat.add_le_add_right hp _
    _ = S*(D-A+holes F C W t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left S hu



/-- Uniform factorial choice of the pruned depth cutoff. The exact
prefix criterion above can be stronger than this convenient test. -/
theorem two_layer_factorial_book (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t q p : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hq : 1≤q) (hp : 1≤p)
    (hpq : p≤q) (hqm : q<C.card) (hfact : q≤p*p.factorial)
    (hW : W.card=(C.card+1)*t) (room : (q+1)*(t+1)+(t-1)≤W.card)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W) (lim : MatchingBound F C.card)
    (hbudget : holes F C W t<((C.card-p)*t).choose t)
    (hcap : MatchingBound (exterior F W t) q) :
    W.card.choose (t+1)*(lowerLayer F C W z t).card+
      ((C.card+W.card).choose t-W.card.choose t)*holes F C W t ≤
    ((C.card+W.card).choose t-W.card.choose t)*
      ((C.card+W.card).choose (t+1)-(upperLayer F C W t).card) := by
  apply two_layer_pruned_book F C W z t q p hm ht hq hpq hqm hW room hsep hzC hzW lim hbudget hcap
  rw [hW]
  exact binomial_prefix_cover C.card t p q (by omega) ht hp hfact

end Actual

/-- A genuinely smaller cutoff: q=18 requires only p=3, with the same
frame room at m=20,t=18. The residual population grows from 36 to 306. -/
theorem factorial_room_control :
    18≤3*Nat.factorial 3 ∧ (18+1)*(18+1)+(18-1)≤(20+1)*18 ∧
    (20-18)*18=36 ∧ (20-3)*18=306 := by decide

/-- The exact prefix criterion is not automatic merely from frame
room. At m=7,t=3,q=4,p=1 the weighted first layer is too small.
This is a failure of the prefix route, not of the two-layer chord. -/
theorem prefix_failure_control :
    (4+1)*(3+1)+(3-1)≤(7+1)*3 ∧
    (7+(7+1)*3).choose 3-((7+1)*3).choose 3=2471 ∧
    prefixCost (weight 7 ((7+1)*3) 3) 1=1932 ∧
    ¬4*((7+(7+1)*3).choose 3-((7+1)*3).choose 3)≤
      (4+1)*prefixCost (weight 7 ((7+1)*3) 3) 1 := by
  decide

end BookPrune

#print axioms BookPrune.weight_factorial
#print axioms BookPrune.factorial_head
#print axioms BookPrune.factorial_tail
#print axioms BookPrune.factorial_prefix_cover
#print axioms BookPrune.binomial_prefix_cover
#print axioms BookPrune.sampled_prefix_tariff
#print axioms BookPrune.two_layer_pruned_book
#print axioms BookPrune.two_layer_factorial_book
#print axioms BookPrune.factorial_room_control
#print axioms BookPrune.prefix_failure_control
