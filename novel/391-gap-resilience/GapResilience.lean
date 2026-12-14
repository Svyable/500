import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

namespace GapResilience
open Finset

/-- The usual admissibility condition (the same predicate as PrimePatterns.Admissible). -/
def Admissible (U : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r < p, ∀ x ∈ U, x % p ≠ r

def starts (U : Finset ℕ) (g : ℕ) : Finset ℕ :=
  U.filter fun x => x+g ∈ U

def Hits (U : Finset ℕ) (g : ℕ) (D : Finset ℕ) : Prop :=
  ∀ x ∈ U, x+g ∈ U → x ∈ D ∨ x+g ∈ D

private abbrev unit30 (r : ℕ) : Prop := r%2 ≠ 0 ∧ r%3 ≠ 0 ∧ r%5 ≠ 0

private theorem normalizeTable :
    ∀ (a : Fin 2) (b : Fin 3) (c : Fin 5), ∃ t : Fin 30,
      ∀ z : Fin 30, z.val%2 ≠ a.val → z.val%3 ≠ b.val →
        z.val%5 ≠ c.val → unit30 ((z.val+t.val)%30) := by
  decide +kernel

private theorem normalized {U : Finset ℕ} (h : Admissible U) :
    ∃ t : ℕ, ∀ x ∈ U, unit30 ((x+t)%30) := by
  obtain ⟨a,ha,ha'⟩ := h 2 (by decide)
  obtain ⟨b,hb,hb'⟩ := h 3 (by decide)
  obtain ⟨c,hc,hc'⟩ := h 5 (by decide)
  obtain ⟨t,ht⟩ := normalizeTable ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  refine ⟨t.val,fun x hx => ?_⟩
  let z : Fin 30 := ⟨x%30,Nat.mod_lt _ (by decide)⟩
  have h2 := ha' x hx
  have h3 := hb' x hx
  have h5 := hc' x hx
  have hz2 : z.val%2 ≠ a := by dsimp [z]; omega
  have hz3 : z.val%3 ≠ b := by dsimp [z]; omega
  have hz5 : z.val%5 ≠ c := by dsimp [z]; omega
  have he : (z.val+t.val)%30=(x+t.val)%30 := by dsimp [z]; omega
  rw [← he]
  exact ht z hz2 hz3 hz5

private def gap (i : ℕ) : ℕ := if i<3 then 2 else 4

/-- Route each of the three twin charges and two cousin charges
to an endpoint and a capacity slot (0 or 1). -/
private def route (r i : ℕ) : ℕ × ℕ :=
  if i<3 then
    if r=11 then (if i<2 then (0,i) else (2,0))
    else if r=17 then (if i=0 then (0,1) else (2,i-1))
    else (if i=0 then (0,0) else (2,i-1))
  else
    if r=7 then (0,i-3)
    else if r=13 then (if i=3 then (0,1) else (4,0))
    else (4,i-3)

private abbrev valid (r i : ℕ) : Prop :=
  unit30 r ∧ unit30 ((r+gap i)%30)

private theorem routeTable :
    ∀ (r : Fin 30) (i : Fin 5), valid r.val i.val →
      ((route r.val i.val).1=0 ∨ (route r.val i.val).1=gap i.val) ∧
      (route r.val i.val).2<2 := by
  decide +kernel

/-- Every valid residue/tag pair uses a different residue/capacity slot. -/
private theorem injectTable :
    ∀ (r s : Fin 30) (i j : Fin 5),
      valid r.val i.val → valid s.val j.val →
      (r.val+(route r.val i.val).1)%30 =
        (s.val+(route s.val j.val).1)%30 →
      (route r.val i.val).2=(route s.val j.val).2 →
      r=s ∧ i=j := by
  decide +kernel

private def tagged (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (starts U 2 ×ˢ range 3) ∪
    (starts U 4 ×ˢ (range 5 \ range 3))

private theorem tagged_card (U : Finset ℕ) :
    (tagged U).card = 3*(starts U 2).card+2*(starts U 4).card := by
  have hd : Disjoint (starts U 2 ×ˢ range 3)
      (starts U 4 ×ˢ (range 5 \ range 3)) := by
    rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp (mem_product.mp hy).2).2 (mem_product.mp hx).2
  unfold tagged
  rw [card_union_of_disjoint hd,card_product,card_product,card_range]
  have he : (range 5 \ range 3).card=2 := by decide
  rw [he]
  omega

private theorem tag_mem {U : Finset ℕ} {e : ℕ × ℕ} (h : e∈tagged U) :
    e.2<5 ∧ e.1∈U ∧ e.1+gap e.2∈U := by
  rcases mem_union.mp h with h|h
  · obtain ⟨hx,hi⟩ := mem_product.mp h
    have hi' := mem_range.mp hi
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact ⟨by omega,hx,by simpa [gap,hi'] using hy⟩
  · obtain ⟨hx,hi⟩ := mem_product.mp h
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hi
    have hlt := mem_range.mp hl
    have hn : ¬ e.2<3 := fun h => hh (mem_range.mpr h)
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact ⟨hlt,hx,by simpa [gap,hn] using hy⟩

/-- A periodic capacity certificate: each vertex has just two slots.
No path decomposition, magnitude restriction or external solver is needed. -/
theorem weighted_bound (U : Finset ℕ) (ha : Admissible U) :
    3*(starts U 2).card+2*(starts U 4).card ≤ 2*U.card := by
  obtain ⟨t,ht⟩ := normalized ha
  let res := fun x : ℕ => (x+t)%30
  let f := fun e : ℕ × ℕ =>
    (e.1+(route (res e.1) e.2).1,(route (res e.1) e.2).2)
  have hv (e : ℕ × ℕ) (he : e∈tagged U) : valid (res e.1) e.2 := by
    obtain ⟨_,hx,hy⟩ := tag_mem he
    have h1 := ht e.1 hx
    have h2 := ht (e.1+gap e.2) hy
    have heq : (res e.1+gap e.2)%30=(e.1+gap e.2+t)%30 := by
      dsimp [res]
      omega
    exact ⟨h1,heq.symm ▸ h2⟩
  have hcard : (tagged U).card ≤ (U ×ˢ range 2).card := by
    apply Finset.card_le_card_of_injOn f
    · intro e he
      obtain ⟨hi,hx,hy⟩ := tag_mem he
      have hroute := routeTable ⟨res e.1,Nat.mod_lt _ (by decide)⟩ ⟨e.2,hi⟩ (hv e he)
      apply mem_product.mpr
      refine ⟨?_,mem_range.mpr hroute.2⟩
      change e.1+(route (res e.1) e.2).1∈U
      rcases hroute.1 with h|h
      · simpa [h] using hx
      · simpa [h] using hy
    · intro e he d hd h
      obtain ⟨hi,_,_⟩ := tag_mem he
      obtain ⟨hj,_,_⟩ := tag_mem hd
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change e.1+(route (res e.1) e.2).1=d.1+(route (res d.1) d.2).1 at h1
      change (route (res e.1) e.2).2=(route (res d.1) d.2).2 at h2
      have hr : (res e.1+(route (res e.1) e.2).1)%30 =
          (res d.1+(route (res d.1) d.2).1)%30 := by
        dsimp [res] at *
        omega
      obtain ⟨hrs,hij⟩ := injectTable
        ⟨res e.1,Nat.mod_lt _ (by decide)⟩ ⟨res d.1,Nat.mod_lt _ (by decide)⟩
        ⟨e.2,hi⟩ ⟨d.2,hj⟩ (hv e he) (hv d hd) hr h2
      have hr' : res e.1=res d.1 := congrArg Fin.val hrs
      have ht' : e.2=d.2 := congrArg Fin.val hij
      rw [hr',ht'] at h1
      exact Prod.ext (by omega) ht'
  rw [tagged_card,card_product,card_range] at hcard
  omega

/-- No two edges of either one gap can touch: three consecutive
points along that gap would cover every residue modulo three. -/
theorem no_chain {U : Finset ℕ} (ha : Admissible U) {g : ℕ}
    (hg : g=2 ∨ g=4) (x : ℕ) :
    ¬ (x∈U ∧ x+g∈U ∧ x+g+g∈U) := by
  rintro ⟨hx,hy,hz⟩
  obtain ⟨r,hr,hh⟩ := ha 3 (by decide)
  have h1 := hh x hx
  have h2 := hh (x+g) hy
  have h3 := hh (x+g+g) hz
  rcases hg with rfl|rfl <;> omega

/-- Exact deletion-budget equivalence, using a matching and its left endpoints. -/
theorem deletion_iff (U : Finset ℕ) (ha : Admissible U) {g : ℕ}
    (hg : g=2 ∨ g=4) (b : ℕ) :
    (∃ D ⊆ U, D.card≤b ∧ Hits U g D) ↔ (starts U g).card≤b := by
  constructor
  · rintro ⟨D,_,hD,hh⟩
    have hcard : (starts U g).card≤D.card := by
      apply Finset.card_le_card_of_injOn (fun x => if x∈D then x else x+g)
      · intro x hx
        obtain ⟨hx,hy⟩ := mem_filter.mp hx
        rcases hh x hx hy with h|h
        · simp [h]
        · by_cases hd : x ∈ D
          · simp [hd]
          · simpa [hd] using h
      · intro x hx y hy he
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        by_cases hxd : x∈D <;> by_cases hyd : y∈D <;> simp [hxd,hyd] at he
        · exact he
        · exfalso
          apply no_chain ha hg y
          exact ⟨hy,he ▸ hx,by rw [← he]; exact hx'⟩
        · exfalso
          apply no_chain ha hg x
          exact ⟨hx,he.symm ▸ hy,by rw [he]; exact hy'⟩
        · omega
    exact hcard.trans hD
  · intro h
    exact ⟨starts U g,filter_subset _ _,h,fun x hx hy => Or.inl (mem_filter.mpr ⟨hx,hy⟩)⟩

theorem upper (U : Finset ℕ) (ha : Admissible U) :
    min (starts U 2).card (starts U 4).card ≤ 2*U.card/5 := by
  have hw := weighted_bound U ha
  have h2 := Nat.min_le_left (starts U 2).card (starts U 4).card
  have h4 := Nat.min_le_right (starts U 2).card (starts U 4).card
  omega

private theorem large_prime {U : Finset ℕ} {p : ℕ} (h : U.card<p) :
    ∃ r<p,∀ x∈U,x%p≠r := by
  have hl : (U.image (·%p)).card<(range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨r,mem_range.mp hr,fun x hx he => hn (mem_image.mpr ⟨x,hx,he⟩)⟩

private def offset (i : ℕ) : ℕ :=
  if i=0 then 0 else if i=1 then 2 else if i=2 then 6 else if i=3 then 8 else 12

private def block : Finset ℕ := {0,2,6,8,12}

private theorem offset_mem (i : ℕ) (hi : i<5) : offset i∈block := by
  interval_cases i <;> decide

private theorem offset_le (i : ℕ) : offset i≤12 := by
  unfold offset
  repeat' first | omega | split

private theorem offset_inj {i j : ℕ} (hi : i<5) (hj : j<5) (h : offset i=offset j) :
    i=j := by
  interval_cases i <;> interval_cases j <;> simp_all [offset]

private theorem block_admissible : Admissible block := by
  intro p hp
  by_cases h : p≤5
  · have h2 := hp.two_le
    interval_cases p
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
    · exact ⟨4,by decide,by decide⟩
  · apply large_prime
    have hc : block.card=5 := by decide
    omega

private def loc (M i : ℕ) : ℕ := M*(i/5)+offset (i%5)

private theorem loc_inj {M : ℕ} (hM : 12<M) : Function.Injective (loc M) := by
  intro i j h
  have hi := offset_le (i%5)
  have hj := offset_le (j%5)
  unfold loc at h
  by_cases hq : i/5=j/5
  · rw [hq] at h
    have he : offset (i%5)=offset (j%5) := by omega
    have hr := offset_inj (Nat.mod_lt i (by decide)) (Nat.mod_lt j (by decide)) he
    omega
  · rcases lt_or_gt_of_ne hq with hlt|hlt
    · have hm := Nat.mul_le_mul_left M (show i/5+1≤j/5 by omega)
      rw [Nat.mul_add,Nat.mul_one] at hm
      omega
    · have hm := Nat.mul_le_mul_left M (show j / 5 + 1 ≤ i / 5 by omega)
      rw [Nat.mul_add,Nat.mul_one] at hm
      omega

private def idx (j c : ℕ) : ℕ := 5*(j/2)+2*(j%2)+c

private theorem idx_inj (c : ℕ) : Function.Injective (fun j => idx j c) := by
  intro i j h
  change idx i c = idx j c at h
  unfold idx at h
  omega

private theorem idx_bound {j k c : ℕ} (hj : j<2*k/5) (hc : c≤1) :
    idx j c+1<k := by
  unfold idx
  omega

private theorem loc_step (M j c : ℕ) (hc : c≤1) :
    loc M (idx j c)+ (2+2*c) = loc M (idx j c+1) := by
  have hq : idx j c/5=j/2 := by unfold idx; omega
  have hq' : (idx j c+1)/5=j/2 := by unfold idx; omega
  have hr : idx j c%5=2*(j%2)+c := by unfold idx; omega
  have hr' : (idx j c+1)%5=2*(j%2)+c+1 := by unfold idx; omega
  unfold loc
  rw [hq,hq',hr,hr']
  have hj : j%2=0 ∨ j%2=1 := by omega
  rcases hj with h|h <;> rw [h] <;> interval_cases c <;> simp [offset]

/-- A single prefix of repeated five-point blocks attains both gap counts.
The separation is a factorial multiple so all small prime residues are preserved. -/
theorem attained (k : ℕ) :
    ∃ U : Finset ℕ, U.card=k ∧ Admissible U ∧
      min (starts U 2).card (starts U 4).card=2*k/5 := by
  let M := 30*k.factorial
  have hM : 12<M := by
    have hf := Nat.factorial_pos k
    dsimp [M]
    omega
  let U := (range k).image (loc M)
  have hcard : U.card=k := by
    rw [show U=(range k).image (loc M) from rfl,
      card_image_of_injective _ (loc_inj hM),card_range]
  have had : Admissible U := by
    intro p hp
    by_cases hpk : p≤k
    · obtain ⟨r,hr,hh⟩ := block_admissible p hp
      have hdiv : p∣M := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpk) 30
      refine ⟨r,hr,?_⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have hi := offset_mem (i%5) (Nat.mod_lt i (by decide))
      have he : loc M i %p=offset (i%5)%p := by
        unfold loc
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hdiv]
        simp
      rw [he]
      exact hh _ hi
    · exact large_prime (by omega)
  have lower (c : ℕ) (hc : c≤1) : 2*k/5≤(starts U (2+2*c)).card := by
    have h : (range (2*k/5)).card≤(starts U (2+2*c)).card := by
      apply Finset.card_le_card_of_injOn (fun j => loc M (idx j c))
      · intro j hj
        have hb := idx_bound (mem_range.mp hj) hc
        apply mem_filter.mpr
        refine ⟨mem_image.mpr ⟨idx j c,mem_range.mpr (by omega),rfl⟩,?_⟩
        rw [loc_step M j c hc]
        exact mem_image.mpr ⟨idx j c+1,mem_range.mpr hb,rfl⟩
      · intro i _ j _ h
        exact idx_inj c (loc_inj hM h)
    simpa using h
  have h2 := lower 0 (by decide)
  have h4 := lower 1 (by decide)
  have hu := upper U had
  rw [hcard] at hu
  refine ⟨U,hcard,had,le_antisymm hu ?_⟩
  exact Nat.le_min.mpr ⟨by simpa using h2,by simpa using h4⟩

/-- Complete extremal result, including deletion budgets: at every cardinality
the universal optimal guarantee is exactly floor(2k/5). -/
theorem sharp_resilience (k : ℕ) :
    (∀ U : Finset ℕ, U.card=k → Admissible U →
      min (starts U 2).card (starts U 4).card≤2*k/5) ∧
    (∃ U : Finset ℕ, U.card=k ∧ Admissible U ∧
      ∀ g : ℕ, g=2 ∨ g=4 → ∀ D⊆U, Hits U g D → 2*k/5≤D.card) := by
  refine ⟨fun U hU ha => by simpa [hU] using upper U ha,?_⟩
  obtain ⟨U,hU,ha,he⟩ := attained k
  refine ⟨U,hU,ha,?_⟩
  intro g hg D hsub hh
  have hc := (deletion_iff U ha hg D.card).mp ⟨D,hsub,le_rfl,hh⟩
  rcases hg with rfl|rfl
  · exact he.symm.le.trans ((Nat.min_le_left _ _).trans hc)
  · exact he.symm.le.trans ((Nat.min_le_right _ _).trans hc)

end GapResilience

#print axioms GapResilience.weighted_bound
#print axioms GapResilience.no_chain
#print axioms GapResilience.deletion_iff
#print axioms GapResilience.upper
#print axioms GapResilience.attained
#print axioms GapResilience.sharp_resilience
