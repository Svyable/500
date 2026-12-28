import HistogramGlobalEnergy
import HistogramNormalization
import GreenLemma16

open Finset
open scoped BigOperators

namespace B3Histogram

/-- A fibre count of a map on an arbitrary finite type. -/
def fibreCount {ι : Type*} [Fintype ι] (f : ι → ℤ) (x : ℤ) : ℕ :=
  ((univ : Finset ι).filter (fun p => f p = x)).card

theorem knot_one_eq_fibreCount {ι : Type*} [Fintype ι] (f : ι → ℤ) (x : ℤ) :
    knot f (fun _ => 1) x = (fibreCount f x:ℝ) := by
  classical
  rw [knot, ← Finset.sum_filter, fibreCount]
  simp

/-- Finite fibre-square identity, with an arbitrary covering set of
locations. Unlike the earlier integer-pair version, allows repeated
grid locations via a finite index type. -/
theorem fibre_square_over_cover {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (R : Finset ℤ) (hcover : ∀ i, f i ∈ R) :
    (∑ x ∈ R, (fibreCount f x)^2) =
      (((univ : Finset ι) ×ˢ univ).filter (fun pq => f pq.1 = f pq.2)).card := by
  classical
  unfold fibreCount
  have hmaps : Set.MapsTo (fun pq : ι×ι => f pq.1)
      ↑(((univ : Finset ι) ×ˢ univ).filter (fun pq => f pq.1 = f pq.2)) ↑R :=
    fun pq _ => hcover pq.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro x _
  have hs : (((univ : Finset ι) ×ˢ univ).filter
      (fun pq => f pq.1 = f pq.2)).filter (fun pq => f pq.1 = x) =
      ((univ : Finset ι).filter (fun i => f i = x)) ×ˢ
      ((univ : Finset ι).filter (fun i => f i = x)) := by
    ext pq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    omega
  rw [hs, Finset.card_product]
  ring

/-- Pair location for a finite smoothing index (original mark × interval
mark). The four-index regrouping below does not assume distinct summed
locations. -/
def smoothLoc {α β : Type*} (a : α → ℤ) (b : β → ℤ) (p : α×β) : ℤ :=
  a p.1 + b p.2

abbrev Quad (α : Type*) := α×α×α×α

def quadDifference {α : Type*} (a : α → ℤ) (p : Quad α) : ℤ :=
  a p.1+a p.2.1-a p.2.2.1-a p.2.2.2

def unswapQuad {α β : Type*} (p : ((α×β)×(α×β))×((α×β)×(α×β))) :
    Quad α × Quad β :=
  ((p.1.1.1,p.1.2.1,p.2.1.1,p.2.2.1),
   (p.1.1.2,p.1.2.2,p.2.1.2,p.2.2.2))

def swapQuad {α β : Type*} (p : Quad α × Quad β) :
    ((α×β)×(α×β))×((α×β)×(α×β)) :=
  (((p.1.1,p.2.1),(p.1.2.1,p.2.2.1)),
   ((p.1.2.2.1,p.2.2.2.1),(p.1.2.2.2,p.2.2.2.2)))

set_option maxHeartbeats 2000000 in
/-- Exact eight-index regrouping of smoothed histogram energy into
four-index differences on the original set and smoothing interval. -/
theorem smoothed_fibre_energy {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℤ) (b : β → ℤ) (R S : Finset ℤ)
    (hR : ∀ p, pairLoc (smoothLoc a b) p ∈ R)
    (hS : ∀ p, quadDifference a p ∈ S) :
    (∑ x ∈ R, (fibreCount (pairLoc (smoothLoc a b)) x)^2) =
      ∑ h ∈ S, fibreCount (quadDifference a) h * fibreCount (quadDifference b) (-h) := by
  classical
  rw [fibre_square_over_cover _ R hR]
  let Q : Finset (Quad α × Quad β) :=
    (univ : Finset (Quad α × Quad β)).filter
      (fun p => quadDifference a p.1 + quadDifference b p.2 = 0)
  have hregroup : (((univ : Finset ((α×β)×(α×β))) ×ˢ univ).filter
      (fun pq => pairLoc (smoothLoc a b) pq.1 = pairLoc (smoothLoc a b) pq.2)).card =
      Q.card := by
    refine Finset.card_nbij' unswapQuad swapQuad ?_ ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp (show p ∈
        (((univ : Finset ((α×β)×(α×β))) ×ˢ univ).filter
          (fun pq => pairLoc (smoothLoc a b) pq.1 = pairLoc (smoothLoc a b) pq.2)) from hp)).2
      change unswapQuad p ∈ Q
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      dsimp only [pairLoc, smoothLoc, unswapQuad, quadDifference] at h ⊢
      omega
    · intro p hp
      have h := (Finset.mem_filter.mp (show p ∈ Q from hp)).2
      change swapQuad p ∈ (((univ : Finset ((α×β)×(α×β))) ×ˢ univ).filter
        (fun pq => pairLoc (smoothLoc a b) pq.1 = pairLoc (smoothLoc a b) pq.2))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,?_⟩
      dsimp only [pairLoc, smoothLoc, swapQuad, quadDifference] at h ⊢
      omega
    · intro p _
      obtain ⟨⟨⟨a₁,b₁⟩,⟨a₂,b₂⟩⟩,⟨⟨a₃,b₃⟩,⟨a₄,b₄⟩⟩⟩ := p
      rfl
    · intro p _
      obtain ⟨⟨a₁,a₂,a₃,a₄⟩,⟨b₁,b₂,b₃,b₄⟩⟩ := p
      rfl
  rw [hregroup]
  have hmaps : Set.MapsTo (fun p : Quad α × Quad β => quadDifference a p.1) ↑Q ↑S :=
    fun p _ => hS p.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro h _
  have he : Q.filter (fun p => quadDifference a p.1=h) =
      ((univ : Finset (Quad α)).filter (fun p => quadDifference a p=h)) ×ˢ
      ((univ : Finset (Quad β)).filter (fun p => quadDifference b p= -h)) := by
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    omega
  simp only [he, Finset.card_product, fibreCount]

end B3Histogram

#print axioms B3Histogram.knot_one_eq_fibreCount
#print axioms B3Histogram.fibre_square_over_cover
#print axioms B3Histogram.smoothed_fibre_energy

namespace B3Histogram

/-- The repeated-location fibre count, specialized to marks in a finite
integer set, is exactly Green's ordered quadruple count. -/
theorem fibre_quadCount_eq (A : Finset ℤ) (h : ℤ) :
    fibreCount (quadDifference (fun a : {x // x ∈ A} => a.val)) h =
      GreenB3.quadCount A h := by
  classical
  unfold fibreCount GreenB3.quadCount
  refine Finset.card_bij
    (fun p _ => (p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val)) ?_ ?_ ?_
  · intro p hp
    have he := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr
      ⟨by simp [p.1.property,p.2.1.property,p.2.2.1.property,p.2.2.2.property], he⟩
  · intro p _ q _ he
    obtain ⟨a,b,c,d⟩ := p
    obtain ⟨a',b',c',d'⟩ := q
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (Subtype.ext he.1)
      (Prod.ext (Subtype.ext he.2.1)
        (Prod.ext (Subtype.ext he.2.2.1) (Subtype.ext he.2.2.2)))
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_product] at hp
    refine ⟨(⟨p.1,hp.1⟩,⟨p.2.1,hp.2.1⟩,⟨p.2.2.1,hp.2.2.1⟩,
      ⟨p.2.2.2,hp.2.2.2⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

/-- Fixing three of the four ordered entries determines the last one. -/
theorem quadCount_le_cube (A : Finset ℤ) (h : ℤ) :
    GreenB3.quadCount A h ≤ A.card^3 := by
  classical
  unfold GreenB3.quadCount
  have he : ((A ×ˢ A ×ˢ A ×ˢ A).filter
      (fun p => p.1+p.2.1-p.2.2.1-p.2.2.2=h)).card ≤
      (A ×ˢ A ×ˢ A).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (p.1,p.2.1,p.2.2.1)) ?_ ?_
    · intro p hp
      have hm := (Finset.mem_filter.mp hp).1
      simp only [Finset.mem_product] at hm
      change (p.1,p.2.1,p.2.2.1) ∈ A ×ˢ A ×ˢ A
      exact Finset.mem_product.mpr ⟨hm.1,Finset.mem_product.mpr ⟨hm.2.1,hm.2.2.1⟩⟩
    · intro p hp q hq hEq
      obtain ⟨a,b,c,d⟩ := p
      obtain ⟨a',b',c',d'⟩ := q
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      change a+b-c-d=h at h1
      change a'+b'-c'-d'=h at h2
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl,rfl,rfl⟩ := hEq
      have hd : d=d' := by omega
      subst d'
      rfl
  simpa [Finset.card_product,pow_succ,mul_assoc] using he

/-- The actual finite correlation of a B3 set and a smoothing set is
bounded by Green's Lemma 16, not by a hypothesis about an unspecified
histogram. -/
theorem b3_smoothed_correlation_le {A I : Finset ℤ} (hA : GreenB3.IsB3 A)
    (S : Finset ℤ) :
    (∑ h ∈ S, GreenB3.quadCount A h * GreenB3.quadCount I (-h)) ≤
      2*A.card*(∑ h ∈ S, (1+GreenB3.diffCount A h)*GreenB3.quadCount I (-h)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  calc
    GreenB3.quadCount A h * GreenB3.quadCount I (-h) ≤
        (2*A.card*(1+GreenB3.diffCount A h))*GreenB3.quadCount I (-h) :=
      Nat.mul_le_mul_right _ (GreenB3.green_lemma16 hA h)
    _ = _ := by ring

end B3Histogram

#print axioms B3Histogram.fibre_quadCount_eq
#print axioms B3Histogram.quadCount_le_cube
#print axioms B3Histogram.b3_smoothed_correlation_le

namespace B3Histogram

/-- The mass of any subcollection of distinct quadruple fibres is bounded
by the fourth power of the smoothing set cardinality. -/
theorem sum_quadCount_neg_le (I S : Finset ℤ) :
    (∑ h∈S,GreenB3.quadCount I (-h))≤I.card^4 := by
  classical
  let P := I ×ˢ I ×ˢ I ×ˢ I
  let f (p : Quad ℤ) := -(p.1+p.2.1-p.2.2.1-p.2.2.2)
  let T := P.filter (fun p => f p∈S)
  have hmap : Set.MapsTo f ↑T ↑S := fun p hp => (Finset.mem_filter.mp hp).2
  have he : T.card=(∑ h∈S,GreenB3.quadCount I (-h)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro h hh
    unfold GreenB3.quadCount
    congr 1
    ext p
    simp only [T,P,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm,_⟩,hf⟩
      exact ⟨hm,by dsimp [f] at hf; omega⟩
    · rintro ⟨hm,hf⟩
      have h' : f p=h := by dsimp [f]; omega
      exact ⟨⟨hm,h'.symm ▸ hh⟩,h'⟩
  rw [←he]
  have hc := Finset.card_le_card (Finset.filter_subset (fun p => f p∈S) P)
  simpa [T,P,Finset.card_product,pow_succ,mul_assoc] using hc

/-- A four-index difference outside twice the interval length has no
representations; no assumptions about the original B3 set are used. -/
theorem quadCount_neg_zero_outside {I : Finset ℤ} {u h : ℤ}
    (hI : ∀ a∈I, 0≤a ∧ a≤u) (hh : ¬ |h|≤2*u) :
    GreenB3.quadCount I (-h)=0 := by
  classical
  by_contra hn
  have hp : 0<GreenB3.quadCount I (-h) := Nat.pos_of_ne_zero hn
  unfold GreenB3.quadCount at hp
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hp
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
  simp only [Finset.mem_product] at hm
  have ha := hI _ hm.1
  have hb := hI _ hm.2.1
  have hc := hI _ hm.2.2.1
  have hd := hI _ hm.2.2.2
  exact hh (abs_le.mpr ⟨by omega,by omega⟩)

/-- The full discrete B3 correlation is bounded by a local difference
ledger.  The next estimate on that ledger uses Sidon spacing. -/
theorem b3_correlation_local_budget {A I : Finset ℤ} (hA : GreenB3.IsB3 A)
    (u : ℤ) (hI : ∀ a∈I, 0≤a ∧ a≤u) (S : Finset ℤ) :
    (∑ h∈S,GreenB3.quadCount A h*GreenB3.quadCount I (-h))≤
      2*A.card*(I.card^4+I.card^3*
        (∑ h∈S.filter (fun h => |h|≤2*u),GreenB3.diffCount A h)) := by
  classical
  have hw : (∑ h∈S,GreenB3.diffCount A h*GreenB3.quadCount I (-h))≤
      I.card^3*(∑ h∈S.filter (fun h => |h|≤2*u),GreenB3.diffCount A h) := by
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    by_cases hh : |h|≤2*u
    · rw [ite_eq_left hh]
      rw [mul_comm (I.card^3) (GreenB3.diffCount A h)]
      exact Nat.mul_le_mul_left _ (quadCount_le_cube I (-h))
    · rw [ite_eq_right hh,quadCount_neg_zero_outside hI hh]
      simp
  calc
    _ ≤ 2*A.card*(∑ h∈S,(1+GreenB3.diffCount A h)*GreenB3.quadCount I (-h)) :=
      b3_smoothed_correlation_le hA S
    _ = 2*A.card*((∑ h∈S,GreenB3.quadCount I (-h))+
        ∑ h∈S,GreenB3.diffCount A h*GreenB3.quadCount I (-h)) := by
      simp only [add_mul,one_mul,Finset.sum_add_distrib]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (sum_quadCount_neg_le I S) hw)

end B3Histogram

#print axioms B3Histogram.sum_quadCount_neg_le
#print axioms B3Histogram.quadCount_neg_zero_outside
#print axioms B3Histogram.b3_correlation_local_budget

namespace B3Histogram

/-- Equal positive differences in a B3 set have identical endpoints.
Padding the two-term sum equality by an old mark is sufficient. -/
theorem b3_pos_diff_inj {A : Finset ℤ} (hA : GreenB3.IsB3 A)
    {a b c d : ℤ} (ha : a∈A) (hb : b∈A) (hc : c∈A) (hd : d∈A)
    (hab : a<b) (_hcd : c<d) (he : b-a=d-c) : a=c ∧ b=d := by
  have h := GreenB3.multiset_triple_eq_iff_perm.mp
    (hA b hb c hc a ha d hd a ha a ha (by omega))
  rcases h with h | h | h | h | h | h <;> omega

/-- Ordered increasingly oriented pairs account for exactly half the
off-diagonal pairs. -/
theorem positive_pair_count (B : Finset ℤ) :
    2*((B×ˢB).filter (fun p => p.1<p.2)).card+B.card=B.card^2 := by
  classical
  let P := (B×ˢB).filter (fun p => p.1<p.2)
  let Q := (B×ˢB).filter (fun p => p.2<p.1)
  let D := (B×ˢB).filter (fun p => p.1=p.2)
  have hPQ : P.card=Q.card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      change p∈P at hp
      change p.swap∈Q
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hl⟩
    · intro p hp
      change p∈Q at hp
      change p.swap∈P
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hl⟩
    · intro p _; cases p; rfl
    · intro p _; cases p; rfl
  have hD : D.card=B.card := by
    refine Finset.card_nbij' Prod.fst (fun a => (a,a)) ?_ ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,ha⟩,rfl⟩
    · intro p hp
      exact Prod.ext rfl (Finset.mem_filter.mp hp).2
    · intro a _; rfl
  have hdPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    omega
  have hdD : Disjoint (P∪Q) D := by
    apply Finset.disjoint_left.mpr
    intro p hp hd
    have h := (Finset.mem_filter.mp hd).2
    rcases Finset.mem_union.mp hp with hp | hq
    · have h1 := (Finset.mem_filter.mp hp).2
      omega
    · have h1 := (Finset.mem_filter.mp hq).2
      omega
  have hu : P∪Q∪D=B×ˢB := by
    ext p
    simp only [P,Q,D,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp,h⟩)
      · exact Or.inr ⟨hp,h⟩
      · exact Or.inl (Or.inr ⟨hp,h⟩)
  have hcard := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hdD,Finset.card_union_of_disjoint hdPQ,
    Finset.card_product,hD,←hPQ] at hcard
  change 2*P.card+B.card=B.card^2
  nlinarith

/-- Sidon spacing in an interval of width 4u: the number of ordered
positive differences is at most 4u. -/
theorem local_positive_pair_cap {A B : Finset ℤ} (hA : GreenB3.IsB3 A)
    (hB : B⊆A) (a : ℤ) (u : ℕ)
    (hwin : ∀ b∈B, a-2*(u:ℤ)≤b ∧ b≤a+2*(u:ℤ)) :
    ((B×ˢB).filter (fun p => p.1<p.2)).card≤4*u := by
  classical
  let P := (B×ˢB).filter (fun p => p.1<p.2)
  have hc : P.card≤(Finset.range (4*u)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (p.2-p.1-1).toNat) ?_ ?_
    · intro p hp
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
      have h1 := hwin _ ha
      have h2 := hwin _ hb
      change (p.2-p.1-1).toNat ∈ Finset.range (4*u)
      exact Finset.mem_range.mpr (by omega)
    · intro p hp q hq he
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hn,hk⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
      obtain ⟨hc,hd⟩ := Finset.mem_product.mp hn
      change (p.2-p.1-1).toNat=(q.2-q.1-1).toNat at he
      have he' : p.2-p.1=q.2-q.1 := by omega
      have h := b3_pos_diff_inj hA (hB ha) (hB hb) (hB hc) (hB hd) hl hk he'
      exact Prod.ext h.1 h.2
  simpa [P] using hc

/-- A local Sidon neighborhood has a quadratic cardinality budget.
This is the load-bearing improvement over a trivial interval count. -/
theorem local_card_quadratic {A B : Finset ℤ} (hA : GreenB3.IsB3 A)
    (hB : B⊆A) (a : ℤ) (u : ℕ)
    (hwin : ∀ b∈B, a-2*(u:ℤ)≤b ∧ b≤a+2*(u:ℤ)) :
    B.card^2≤8*u+B.card := by
  have h1 := positive_pair_count B
  have h2 := local_positive_pair_cap hA hB a u hwin
  omega

end B3Histogram

#print axioms B3Histogram.b3_pos_diff_inj
#print axioms B3Histogram.positive_pair_count
#print axioms B3Histogram.local_positive_pair_cap
#print axioms B3Histogram.local_card_quadratic

namespace B3Histogram

/-- Local difference mass over any subset of a width-4u band is bounded
by the sum of the local neighborhood cardinalities. -/
theorem local_diff_sum_le (A S : Finset ℤ) (u : ℕ) :
    (∑ h∈S.filter (fun h=> |h|≤2*(u:ℤ)),GreenB3.diffCount A h) ≤
    ∑ a∈A, (A.filter (fun b=> |b-a|≤2*(u:ℤ))).card := by
  classical
  let R := S.filter (fun h=> |h|≤2*(u:ℤ))
  let T := (A×ˢA).filter (fun p=>p.1-p.2∈R)
  let U := (A×ˢA).filter (fun p=>|p.1-p.2|≤2*(u:ℤ))
  have hm : Set.MapsTo (fun p : ℤ×ℤ => p.1-p.2) ↑T ↑R :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hT : T.card=(∑ h∈R,GreenB3.diffCount A h) := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    apply Finset.sum_congr rfl
    intro h hh
    unfold GreenB3.diffCount
    congr 1
    ext p
    simp only [T,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp,_⟩,he⟩
      exact ⟨hp,he⟩
    · rintro ⟨hp,he⟩
      exact ⟨⟨hp,he.symm ▸ hh⟩,he⟩
  have hTU : T⊆U := by
    intro p hp
    obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,(Finset.mem_filter.mp hr).2⟩
  have hmU : Set.MapsTo (fun p : ℤ×ℤ=>p.2) ↑U ↑A :=
    fun _ hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hU : U.card=(∑ a∈A, (A.filter (fun b=> |b-a|≤2*(u:ℤ))).card) := by
    rw [Finset.card_eq_sum_card_fiberwise hmU]
    apply Finset.sum_congr rfl
    intro a ha
    refine Finset.card_nbij' Prod.fst (fun b => (b,a)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hu
      have h1 := (Finset.mem_product.mp hm).1
      change p.2=a at he
      exact Finset.mem_filter.mpr ⟨h1,by rwa [he] at hl⟩
    · intro b hb
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hm,ha⟩,hl⟩,rfl⟩
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      exact Prod.ext rfl he.symm
    · intro b _; rfl
  change (∑ h∈R,GreenB3.diffCount A h) ≤ _
  rw [←hT,←hU]
  exact Finset.card_le_card hTU

/-- The local quadratic budget implies the desired square-root bound
for total B3 difference mass. -/
theorem b3_local_diff_sqrt {A : Finset ℤ} (hA : GreenB3.IsB3 A)
    (S : Finset ℤ) (u : ℕ) :
    ((∑ h∈S.filter (fun h=> |h|≤2*(u:ℤ)),GreenB3.diffCount A h):ℝ)≤
      A.card*(1+Real.sqrt (8*(u:ℝ))) := by
  classical
  have hneigh (a : ℤ) :
      ((A.filter (fun b=> |b-a|≤2*(u:ℤ))).card:ℝ)≤
        1+Real.sqrt (8*(u:ℝ)) := by
    let B := A.filter (fun b=> |b-a|≤2*(u:ℤ))
    have hB : B⊆A := Finset.filter_subset _ _
    have hwin : ∀ b∈B, a-2*(u:ℤ)≤b ∧ b≤a+2*(u:ℤ) := by
      intro b hb
      have he := abs_le.mp (Finset.mem_filter.mp hb).2
      exact ⟨by omega,by omega⟩
    have hn := local_card_quadratic hA hB a u hwin
    have hq : (B.card:ℝ)^2≤8*(u:ℝ)+B.card := by exact_mod_cast hn
    have hs := Real.sq_sqrt (show 0≤8*(u:ℝ) by positivity)
    have hs0 := Real.sqrt_nonneg (8*(u:ℝ))
    change (B.card:ℝ)≤1+Real.sqrt (8*(u:ℝ))
    by_contra h
    have hh : 1+Real.sqrt (8*(u:ℝ))<(B.card:ℝ) := lt_of_not_ge h
    have hm := mul_pos
      (show 0<(B.card:ℝ)-1-Real.sqrt (8*(u:ℝ)) by linarith)
      (show 0<(B.card:ℝ)-1+Real.sqrt (8*(u:ℝ)) by linarith)
    nlinarith
  calc
    _ ≤ ((∑ a∈A,(A.filter (fun b=> |b-a|≤2*(u:ℤ))).card):ℝ) := by
      exact_mod_cast local_diff_sum_le A S u
    _ = ∑ a∈A,((A.filter (fun b=> |b-a|≤2*(u:ℤ))).card:ℝ) := by norm_cast
    _ ≤ ∑ a∈A,(1+Real.sqrt (8*(u:ℝ))) := Finset.sum_le_sum (fun a _=>hneigh a)
    _ = _ := by simp [mul_add]

/-- Actual discrete correlation upper bound, specialized to a smoothing
set of cardinality u contained in [0,u]. -/
theorem b3_smoothed_sharp_upper {A I : Finset ℤ} (hA : GreenB3.IsB3 A)
    (u : ℕ) (hcard : I.card=u) (hI : ∀ a∈I,0≤a ∧ a≤(u:ℤ)) (S : Finset ℤ) :
    ((∑ h∈S,GreenB3.quadCount A h*GreenB3.quadCount I (-h)):ℝ) ≤
      2*(A.card:ℝ)*(u:ℝ)^4+2*(A.card:ℝ)^2*(1+Real.sqrt (8*(u:ℝ)))*(u:ℝ)^3 := by
  have h := b3_correlation_local_budget hA (u:ℤ) hI S
  rw [hcard] at h
  have h' : ((∑ h∈S,GreenB3.quadCount A h*GreenB3.quadCount I (-h)):ℝ)≤
      2*(A.card:ℝ)*((u:ℝ)^4+(u:ℝ)^3*
        ((∑ h∈S.filter (fun h=> |h|≤2*(u:ℤ)),GreenB3.diffCount A h):ℝ)) := by
    exact_mod_cast h
  calc
    _ ≤ _ := h'
    _ ≤ 2*A.card*((u:ℝ)^4+(u:ℝ)^3*((A.card:ℝ)*(1+Real.sqrt (8*(u:ℝ))))) := by
      gcongr
      exact b3_local_diff_sqrt hA S u
    _ = _ := by ring

end B3Histogram

#print axioms B3Histogram.local_diff_sum_le
#print axioms B3Histogram.b3_local_diff_sqrt
#print axioms B3Histogram.b3_smoothed_sharp_upper


namespace B3Histogram

open MeasureTheory

/-- Every occupied positive knot contributes once to the grid mass. -/
theorem knot_mass_grid {ι : Type*} [Fintype ι] (loc : ι → ℤ) (n : ℕ)
    (hloc : ∀ i, 0 < loc i ∧ loc i < (n:ℤ)) :
    (∑ i ∈ Finset.range n, knot loc (fun _ => 1) ((i+1:ℕ):ℤ)) =
      (Fintype.card ι:ℝ) := by
  classical
  unfold knot
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : ι, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      let j := (loc i).toNat-1
      have hp := hloc i
      have hj : ((j+1:ℕ):ℤ)=loc i := by dsimp [j]; omega
      have hjr : j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        apply ite_eq_right
        intro he
        apply hk
        omega
      · intro h
        exact (h hjr).elim
    _ = _ := by simp

/-- The actual smoothed grid's discrete energy obeys the local Sidon
budget. Its covering sets of knots and differences are constructed,
rather than assumed. -/
theorem b3_actual_knot_budget {A I : Finset ℤ} (hA : GreenB3.IsB3 A)
    (u n : ℕ) (hcard : I.card=u) (hI : ∀ a∈I, 0≤a ∧ a≤(u:ℤ))
    (hloc : ∀ p : ({x // x ∈ A} × {x // x ∈ I}) ×
        ({x // x ∈ A} × {x // x ∈ I}),
      0 < pairLoc (smoothLoc (fun x : {x // x ∈ A} => x.val)
        (fun x : {x // x ∈ I} => x.val)) p ∧
      pairLoc (smoothLoc (fun x : {x // x ∈ A} => x.val)
        (fun x : {x // x ∈ I} => x.val)) p < (n:ℤ)) :
    (∑ i ∈ Finset.range (n-1), (knot
      (pairLoc (smoothLoc (fun x : {x // x ∈ A} => x.val)
        (fun x : {x // x ∈ I} => x.val))) (fun _ => 1) ((i+1:ℕ):ℤ))^2) ≤
      2*(A.card:ℝ)*(u:ℝ)^4+2*(A.card:ℝ)^2*(1+Real.sqrt (8*(u:ℝ)))*(u:ℝ)^3 := by
  classical
  let a : {x // x ∈ A} → ℤ := fun x => x.val
  let b : {x // x ∈ I} → ℤ := fun x => x.val
  let loc := pairLoc (smoothLoc a b)
  let R : Finset ℤ := (Finset.range (n-1)).image (fun i => ((i+1:ℕ):ℤ))
  let S : Finset ℤ := Finset.univ.image (quadDifference a)
  have hR : ∀ p, loc p ∈ R := by
    intro p
    have hp := hloc p
    change 0<loc p ∧ loc p < (n:ℤ) at hp
    refine Finset.mem_image.mpr ⟨(loc p).toNat-1,Finset.mem_range.mpr (by omega),?_⟩
    omega
  have hS : ∀ p, quadDifference a p ∈ S :=
    fun p => Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  have heq := smoothed_fibre_energy a b R S hR hS
  have hf : (∑ x∈R,(fibreCount loc x:ℝ)^2) =
      ((∑ h∈S,GreenB3.quadCount A h*GreenB3.quadCount I (-h)):ℝ) := by
    have heq' : (∑ x∈R,(fibreCount loc x)^2) =
        ∑ h∈S,GreenB3.quadCount A h*GreenB3.quadCount I (-h) := by
      calc
        _ = _ := heq
        _ = _ := by
          apply Finset.sum_congr rfl
          intro h _
          rw [show fibreCount (quadDifference a) h=GreenB3.quadCount A h
            from fibre_quadCount_eq A h,
            show fibreCount (quadDifference b) (-h)=GreenB3.quadCount I (-h)
            from fibre_quadCount_eq I (-h)]
    exact_mod_cast heq'
  change (∑ i∈Finset.range (n-1),(knot loc (fun _=>1) ((i+1:ℕ):ℤ))^2)≤_
  calc
    _ = ∑ x∈R,(fibreCount loc x:ℝ)^2 := by
      change _ = ∑ x ∈ (Finset.range (n-1)).image (fun i => ((i+1:ℕ):ℤ)), (fibreCount loc x:ℝ)^2
      rw [Finset.sum_image]
      · simp only [knot_one_eq_fibreCount]
      · intro x _ y _ he
        change ((x+1:ℕ):ℤ)=((y+1:ℕ):ℤ) at he
        omega
    _ = _ := hf
    _ ≤ _ := b3_smoothed_sharp_upper hA u hcard hI S

end B3Histogram

#print axioms B3Histogram.knot_mass_grid
#print axioms B3Histogram.b3_actual_knot_budget


namespace B3Histogram

open MeasureTheory

noncomputable section

/-- End-to-end finite histogram transfer for actual finite integer B3 sets.
The only analytic input is the lower energy of this normalized histogram.
All knot locations, mass, local spacing, and derivative correction are
derived from the finite data. -/
theorem b3_finite_actual_histogram {A I : Finset ℤ} (hA : GreenB3.IsB3 A)
    (hAn : A.Nonempty) (N u L : ℕ) (hN : 0<N) (hu : 0<u)
    (hL : L+1=N+u) (hcard : I.card=u)
    (hAb : ∀ x∈A,0≤x ∧ x<(N:ℤ))
    (hIb : ∀ x∈I,0≤x ∧ x<(u:ℤ))
    (c : ℝ) (hc : 0<c) :
    let a := smoothLoc (fun x : {x // x∈A} => x.val) (fun x : {x // x∈I} => x.val)
    let M := (A.card:ℝ)*(u:ℝ)
    c ≤ (∫ t in (-1:ℝ)..1,
      (∫ y, normalizedHistogram a (fun _=>1) (L:ℝ) M y *
        normalizedHistogram a (fun _=>1) (L:ℝ) M (t-y))^2) →
    (A.card:ℝ)^3 ≤ (((N:ℝ)+u-1)*(2+2*(A.card:ℝ)*(1+Real.sqrt (8*(u:ℝ)))/u))/
      (c+1/(4*((N:ℝ)+u-1)^2-1)) := by
  classical
  dsimp only
  intro hlo
  let a := smoothLoc (fun x : {x // x∈A} => x.val) (fun x : {x // x∈I} => x.val)
  let M := (A.card:ℝ)*(u:ℝ)
  let loc := pairLoc a
  let b : ℕ → ℝ := fun i => knot loc (fun _=>1) (i:ℤ)
  let E := ∑ i∈Finset.range (2*L-1), (b (i+1))^2
  let D := ∑ i∈Finset.range (2*L), (b (i+1)-b i)^2
  have hLp : 0<L := by omega
  have hLR : (L:ℝ)=(N:ℝ)+u-1 := by
    have hh : (L:ℝ)+1=(N:ℝ)+u := by exact_mod_cast hL
    linarith
  have hk : 0<(A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hAn
  have huR : 0<(u:ℝ) := by exact_mod_cast hu
  have hL1 : 1≤(L:ℝ) := by exact_mod_cast (show 1≤L by omega)
  have hM : 0<M := mul_pos hk huR
  have hloc : ∀ p, 0<loc p ∧ loc p < ((2*L:ℕ):ℤ) := by
    intro p
    have h₁ := hAb p.1.1.val p.1.1.property
    have h₂ := hIb p.1.2.val p.1.2.property
    have h₃ := hAb p.2.1.val p.2.1.property
    have h₄ := hIb p.2.2.val p.2.2.property
    dsimp only [loc,a,pairLoc,smoothLoc]
    omega
  have h0 : b 0=0 := by
    unfold b knot
    apply Finset.sum_eq_zero
    intro p _
    simp [ne_of_gt (hloc p).1]
  have hn : b (2*L)=0 := by
    unfold b knot
    apply Finset.sum_eq_zero
    intro p _
    exact ite_eq_right (ne_of_lt (hloc p).2)
  have hmass : (∑ i∈Finset.range (2*L), b (i+1))=M^2 := by
    calc
      _ = (Fintype.card (({x // x∈A} × {x // x∈I}) ×
          ({x // x∈A} × {x // x∈I})):ℝ) := knot_mass_grid loc (2*L) hloc
      _ = _ := by simp [M,Fintype.card_prod,hcard,pow_two]
  have hseg := finite_segment_correction (2*L-1) b h0
    (by rw [show 2*L-1+1=2*L by omega]; exact hn)
  rw [show 2*L-1+1=2*L by omega] at hseg
  have henergy : (∫ t in (0:ℝ)..2*(L:ℝ),(hatSum loc (fun _=>1) t)^2)=E-D/6 := by
    calc
      _ = ∑ i∈Finset.range (2*L),(b i^2+b i*b (i+1)+b (i+1)^2)/3 := by
        simpa only [b, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hat_grid_energy loc (fun _=>1) (2*L)
      _ = _ := hseg
  change c≤(∫ t in (-1:ℝ)..1,(∫ y,normalizedHistogram a (fun _=>1) (L:ℝ) M y *
    normalizedHistogram a (fun _=>1) (L:ℝ) M (t-y))^2) at hlo
  have hnorm := normalized_histogram_energy a (fun _=>1) (by linarith : 0<(L:ℝ)) hM
  have hw : pairWeight (fun _ => (1:ℝ) : {x // x∈A} × {x // x∈I} → ℝ) =
      fun _=>1 := by funext p; simp [pairWeight]
  rw [hw] at hnorm
  change _ = (L:ℝ)/M^4*(∫ t in (0:ℝ)..2*(L:ℝ),(hatSum loc (fun _=>1) t)^2) at hnorm
  rw [henergy] at hnorm
  rw [hnorm] at hlo
  have hlo' : c*M^4≤(L:ℝ)*(E-D/6) := by
    apply (le_div_iff₀ (pow_pos hM 4)).mp
    simpa only [div_mul_eq_mul_div] using hlo
  have hd := sharp_mesh_derivative (2*L) b h0 hn
  rw [hmass] at hd
  change 12*(M^2)^2≤(((2*L:ℕ):ℝ)^3-((2*L:ℕ):ℝ))*D at hd
  push_cast at hd
  have hd' : 12*M^4≤(2*(L:ℝ)*(4*(L:ℝ)^2-1))*D := by nlinarith only [hd]
  have hhi : E≤2*(A.card:ℝ)*(u:ℝ)^4+
      2*(A.card:ℝ)^2*(1+Real.sqrt (8*(u:ℝ)))*(u:ℝ)^3 :=
    b3_actual_knot_budget hA u (2*L) hcard
      (fun x hx => ⟨(hIb x hx).1,(hIb x hx).2.le⟩) hloc
  apply finite_histogram_corrected_bound hc hk huR (by rw [←hLR]; exact hL1)
  · rw [←hLR]
    exact hlo'
  · rw [←hLR]
    exact hd'
  · exact hhi

end
end B3Histogram

#print axioms B3Histogram.b3_finite_actual_histogram
