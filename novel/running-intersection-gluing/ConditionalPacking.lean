import ProbabilityGluing
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Conditional atom packing

Finite weighted packing of retained interior assignments with fixed roots
and boundary. Inspired by Liu--Dai, arXiv:2612.34985v1 Lemma 2.6, and
Quintero, "One root neighbour suffices for powers of balanced trees",
Section 2 (prediction and packing), source pin 02f5492a2a.
This is an independently written finite bridge, not a formalization
of the full Turán exponent arguments. -/

open Finset
open scoped BigOperators ENNReal

namespace ConditionalPacking

noncomputable section

variable {O I V R : Type*} [Fintype I]

/-- Two interior assignments have no common host vertex. -/
def Separate (f : O → I → V) (a b : O) : Prop :=
  ∀ i j, f a i ≠ f b j

/-- The selected assignments use disjoint interiors. -/
def IsPack (f : O → I → V) (S : Finset O) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a≠b → Separate f a b

/-- Maximal-cardinality packing covers every retained assignment by a
collision with a selected assignment, even when its weight is zero. -/
theorem exists_covering_pack [Nonempty I] (f : O → I → V) (A : Finset O) :
    ∃ S : Finset O, S⊆A ∧ IsPack f S ∧
      ∀ a∈A, ∃ b∈S, ∃ i j, f a i=f b j := by
  classical
  let candidates := A.powerset.filter (IsPack f)
  have hnon : candidates.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset A),?_⟩⟩
    simp [IsPack]
  obtain ⟨S,hS,hmax⟩ := exists_max_image candidates Finset.card hnon
  have hsub : S⊆A := mem_powerset.mp (mem_filter.mp hS).1
  have hpack : IsPack f S := (mem_filter.mp hS).2
  refine ⟨S,hsub,hpack,?_⟩
  intro a ha
  by_cases hm : a∈S
  · exact ⟨a,hm,Classical.choice ‹Nonempty I›,Classical.choice ‹Nonempty I›,rfl⟩
  · by_contra! h
    have hnew : IsPack f (insert a S) := by
      intro b hb c hc hbc i j he
      rcases mem_insert.mp hb with hba|hbS
      · subst b
        rcases mem_insert.mp hc with hca|hcS
        · exact hbc hca.symm
        · exact h c hcS i j he
      · rcases mem_insert.mp hc with hca|hcS
        · subst c
          exact h b hbS j i he.symm
        · exact hpack b hbS c hcS hbc i j he
    have hcand : insert a S∈candidates :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hsub),hnew⟩
    have hle := hmax (insert a S) hcand
    rw [card_insert_of_notMem hm] at hle
    omega

/-- Weight at one interior coordinate and host value. -/
def atom (A : Finset O) (w : O→ℝ) (f : O→I→V) (i : I) (v : V) : ℝ := by
  classical
  exact ∑ a∈A, if f a i=v then w a else 0

/-- Total retained weight hitting a host value at any interior coordinate,
counting each assignment only once. -/
def load (A : Finset O) (w : O→ℝ) (f : O→I→V) (v : V) : ℝ := by
  classical
  exact ∑ a∈A, if ∃ i, f a i=v then w a else 0

/-- Coordinate atoms always overestimate host load when added.
For injective interiors there is no within-assignment multiplicity. -/
theorem load_le_atoms (A : Finset O) (w : O→ℝ) (f : O→I→V) (v : V)
    (hw : ∀ a∈A, 0≤w a) :
    load A w f v≤∑ i : I, atom A w f i v := by
  classical
  unfold load atom
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  by_cases he : ∃ i, f a i=v
  · obtain ⟨i,hi⟩ := he
    rw [ite_eq_left ⟨i,hi⟩]
    have h := single_le_sum (s:=univ) (f:=fun j : I => if f a j=v then w a else 0)
      (fun j _ => by split <;> simp_all [hw a ha]) (mem_univ i)
    simpa [hi] using h
  · rw [ite_eq_right he]
    exact sum_nonneg fun j _ => by split <;> simp_all

/-- The exact host-load tariff of a covering packing. This is stronger
than replacing all host loads by a single worst coordinate atom. -/
theorem cover_load_tariff (A S : Finset O) (w : O→ℝ) (f : O→I→V)
    (hw : ∀ a∈A, 0≤w a)
    (hcover : ∀ a∈A, ∃ b∈S, ∃ i j, f a i=f b j) :
    (∑ a∈A,w a)≤∑ b∈S, ∑ j : I, load A w f (f b j) := by
  classical
  unfold load
  simp_rw [sum_comm (s:=univ) (t:=A)]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  obtain ⟨b,hb,i,j,hij⟩ := hcover a ha
  have hi : (if ∃ k, f a k=f b j then w a else 0)=w a := ite_eq_left ⟨i,hij⟩
  have h₁ := single_le_sum (s:=univ) (f:=fun k : I => if ∃ l, f a l=f b k then w a else 0)
    (fun k _ => by split <;> simp_all [hw a ha]) (mem_univ j)
  have h₂ := single_le_sum (s:=S)
    (f:=fun c => ∑ k : I, if ∃ l, f a l=f c k then w a else 0)
    (fun c _ => sum_nonneg fun k _ => by split <;> simp_all [hw a ha]) hb
  rw [hi] at h₁
  exact h₁.trans h₂

/-- Sharp tariff in terms of actual maximum host hit mass. -/
theorem pack_host_bound [Nonempty I] (A : Finset O) (w : O→ℝ) (f : O→I→V)
    (hw : ∀ a∈A, 0≤w a) (Δ : ℝ) (hΔ : ∀ v, load A w f v≤Δ) :
    ∃ S : Finset O, S⊆A ∧ IsPack f S ∧
      (∑ a∈A,w a)≤(S.card:ℝ)*(Fintype.card I:ℝ)*Δ := by
  obtain ⟨S,hS,hpack,hcover⟩ := exists_covering_pack f A
  refine ⟨S,hS,hpack,(cover_load_tariff A S w f hw hcover).trans ?_⟩
  calc
    _ ≤ ∑ b∈S, ∑ _j : I, Δ := sum_le_sum fun b _ => sum_le_sum fun j _ => hΔ (f b j)
    _ = _ := by simp [mul_assoc]

/-- Liu--Dai finite conditional atom tariff: if the mass is τ, some
retained disjoint family of r interiors satisfies τ≤r m²δ. -/
theorem pack_atom_bound [Nonempty I] (A : Finset O) (w : O→ℝ) (f : O→I→V)
    (hw : ∀ a∈A, 0≤w a) (δ : ℝ) (hδ : ∀ i v, atom A w f i v≤δ) :
    ∃ S : Finset O, S⊆A ∧ IsPack f S ∧
      (∑ a∈A,w a)≤(S.card:ℝ)*(Fintype.card I:ℝ)^2*δ := by
  have hD (v : V) : load A w f v≤(Fintype.card I:ℝ)*δ := by
    calc
      _ ≤ ∑ i : I, atom A w f i v := load_le_atoms A w f v hw
      _ ≤ ∑ _i : I, δ := sum_le_sum fun i _ => hδ i v
      _ = _ := by simp
  obtain ⟨S,hS,hpack,hbound⟩ := pack_host_bound A w f hw _ hD
  refine ⟨S,hS,hpack,?_⟩
  nlinarith only [hbound]

/-- The retained full assignment really embeds the source with both its
root and boundary coordinates fixed. No injectivity is inferred from
coordinate marginals. -/
def FixedEmbedding (T : SimpleGraph (I⊕R)) (G : SimpleGraph V)
    (e : O→I⊕R→V) (b : R→V) (a : O) : Prop :=
  Function.Injective (e a) ∧
  (∀ r, e a (Sum.inr r)=b r) ∧
  (∀ x y, T.Adj x y→G.Adj (e a x) (e a y))

/-- Actual common-root and common-boundary embeddings, not just
unlabelled sets or marginally consistent tuples. -/
theorem fixed_embedding_pack [Nonempty I] (A : Finset O) (w : O→ℝ)
    (T : SimpleGraph (I⊕R)) (G : SimpleGraph V) (e : O→I⊕R→V) (b : R→V)
    (hgood : ∀ a∈A, FixedEmbedding T G e b a) (hw : ∀ a∈A, 0≤w a)
    (δ : ℝ) (hδ : ∀ i v, atom A w (fun a i => e a (Sum.inl i)) i v≤δ) :
    ∃ S : Finset O, S⊆A ∧ (∀ a∈S,FixedEmbedding T G e b a) ∧
      IsPack (fun a i => e a (Sum.inl i)) S ∧
      (∑ a∈A,w a)≤(S.card:ℝ)*(Fintype.card I:ℝ)^2*δ := by
  obtain ⟨S,hS,hpack,hbound⟩ := pack_atom_bound A w _ hw δ hδ
  exact ⟨S,hS,fun a ha => hgood a (hS ha),hpack,hbound⟩

/-- Event-weighted conditional atom of an *unrestricted* PMF record.
In particular the denominator is the full record mass, not retained mass. -/
def conditionalWeight {W : Type*} (p : PMF O) (record : O→W)
    (o : W) (h : O→ℝ) (a : O) : ℝ := by
  classical
  exact if record a=o then (p a).toReal * h a / ((p.map record) o).toReal else 0

/-- Null record contributes no conditional submass. -/
theorem conditionalWeight_null {W : Type*} (p : PMF O) (record : O→W)
    (o : W) (h : O→ℝ) (hz : (p.map record) o=0) (a : O) :
    conditionalWeight p record o h a=0 := by
  simp [conditionalWeight,hz]

/-- Conditional weights remain nonnegative without renormalizing the
retention function. -/
theorem conditionalWeight_nonneg {W : Type*} (p : PMF O) (record : O→W)
    (o : W) (h : O→ℝ) {a : O} (hh : 0≤h a) :
    0≤conditionalWeight p record o h a := by
  classical
  unfold conditionalWeight
  split
  · positivity
  · exact le_rfl

/-- Native PMF record consumer, with fixed genuine embeddings supplied
by the retained event. The weighted marginal hypothesis is conditional
on this complete record. -/
theorem conditional_embedding_pack {W : Type*} [Nonempty I]
    (p : PMF O) (record : O→W) (o : W) (_hpos : (p.map record) o≠0)
    (h : O→ℝ) (A : Finset O) (T : SimpleGraph (I⊕R)) (G : SimpleGraph V)
    (e : O→I⊕R→V) (b : R→V)
    (hgood : ∀ a∈A, FixedEmbedding T G e b a) (hh : ∀ a∈A, 0≤h a)
    (δ : ℝ) (hδ : ∀ i v, atom A (conditionalWeight p record o h)
      (fun a i => e a (Sum.inl i)) i v≤δ) :
    ∃ S : Finset O, S⊆A ∧ (∀ a∈S, FixedEmbedding T G e b a) ∧
      IsPack (fun a i => e a (Sum.inl i)) S ∧
      (∑ a∈A,conditionalWeight p record o h a)≤
        (S.card:ℝ)*(Fintype.card I:ℝ)^2*δ :=
  fixed_embedding_pack A _ T G e b hgood
    (fun a ha => conditionalWeight_nonneg p record o h (hh a ha)) δ hδ

end

/-- Seven projective-plane lines: cyclic translates of {0,1,3}. -/
def fano (a : Fin 7) (i : Fin 3) : Fin 7 :=
  a + (if i=0 then 0 else if i=1 then 1 else 3)

/-- Every line is injective, every two intersect, and each coordinate
is a permutation. Thus balanced coordinate atoms do not imply a large
packing without their m² tariff. Exact finite kernel control. -/
theorem fano_control :
    (∀ a, Function.Injective (fano a)) ∧
    (∀ a b : Fin 7, ∃ i j : Fin 3, fano a i=fano b j) ∧
    (∀ i : Fin 3, ∀ v : Fin 7, (univ.filter fun a => fano a i=v).card=1) := by
  decide

end ConditionalPacking

#print axioms ConditionalPacking.exists_covering_pack
#print axioms ConditionalPacking.load_le_atoms
#print axioms ConditionalPacking.cover_load_tariff
#print axioms ConditionalPacking.pack_host_bound
#print axioms ConditionalPacking.pack_atom_bound
#print axioms ConditionalPacking.fixed_embedding_pack
#print axioms ConditionalPacking.conditionalWeight_null
#print axioms ConditionalPacking.conditionalWeight_nonneg
#print axioms ConditionalPacking.conditional_embedding_pack
#print axioms ConditionalPacking.fano_control
