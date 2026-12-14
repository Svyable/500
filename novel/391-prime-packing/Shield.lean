import Threshold

namespace PrimePatterns.Selection
open Finset
open scoped Classical

def Contains (A H : Finset ℕ) : Prop := ∃ z : ℕ, ∀ a ∈ H, z+a ∈ A

/-- Every prescribed finite list of nonmembers can be excluded even
inside an arbitrary admissible superset of a translated completion. -/
theorem shield {H T : Finset ℕ} (ha : Admissible H) (hd : Disjoint H T) :
    ∃ J, H ⊆ J ∧ Admissible J ∧
      ∀ A, Admissible A → ∀ z : ℕ, (∀ a ∈ J, z+a ∈ A) → ∀ t ∈ T, z+t ∉ A := by
  obtain ⟨P,r,hv,hr⟩ := assign_primes ha hd
  let q := fun (_ _ : ℕ) => 1
  obtain ⟨J,hs,_,hj,hm,_⟩ := (completion_iff hv q (cost H P r q) 0).mpr le_rfl
  refine ⟨J,hs,hj.1,?_⟩
  intro A had z hit t ht hbad
  obtain ⟨p,hp,he⟩ := hr t ht
  obtain ⟨b,hb,hmiss⟩ := had p (hv.2 p hp).1
  let u := (b+p-z%p)%p
  have hpos := (hv.2 p hp).1.pos
  have hu : (z+u)%p = b := by
    have hz := Nat.mod_lt z hpos
    unfold u
    rw [Nat.add_mod_mod,← Nat.mod_add_mod,
      show z%p + (b+p-z%p) = b+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hb]
  have hne : u ≠ r p := by
    intro h
    rw [h,he] at hu
    exact hmiss _ hbad hu
  obtain ⟨a,ham⟩ := card_pos.mp (hm p hp u (Nat.mod_lt _ hpos) hne)
  obtain ⟨haJ,ha'⟩ := mem_filter.mp ham
  apply hmiss _ (hit a haJ)
  rwa [← Nat.add_mod_mod,ha']

def Isolated (A : Finset ℕ) (w y : ℕ) : Prop :=
  y ∈ A ∧ ∀ x ∈ A, x ≤ y+w → y ≤ x+w → x = y

theorem isolation_block (w : ℕ) :
    ∃ J, 0 ∈ J ∧ Admissible J ∧
      ∀ A, Admissible A → Contains A J → ∃ y, Isolated A w y := by
  let c := 2*(w+1)
  let H : Finset ℕ := {0,c}
  let T := range (c+w+1) \ H
  have hd : Disjoint H T := disjoint_left.mpr fun _ h ht => (mem_sdiff.mp ht).2 h
  obtain ⟨J,hs,hj,hex⟩ := shield (pair_admissible (show 2 ∣ c from ⟨w+1,rfl⟩)) hd
  refine ⟨J,hs (by simp),hj,?_⟩
  rintro A ha ⟨z,hz⟩
  refine ⟨z+c,hz c (hs (by simp)),?_⟩
  intro x hx h1 h2
  have hw : w < c := by unfold c; omega
  have h3 : z+(x-z) = x := by omega
  by_contra hn
  have ht : x-z ∈ T := by
    apply mem_sdiff.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    simp only [H,mem_insert,mem_singleton]
    omega
  exact hex A ha z hz (x-z) ht (h3.symm ▸ hx)

/-- If arbitrarily large tests avoid H, concatenate just those tests.
The resulting target passes every accuracy while avoiding H. -/
theorem eventually_contains {U : TestSeq} (hu : TestsAll U)
    {H : Finset ℕ} (h0 : 0 ∈ H) (ha : Admissible H) :
    ∃ K, ∀ k ≥ K, Contains (U k) H := by
  let B := fun k => if Contains (U k) H then (∅ : Finset ℕ) else U k
  let w := H.sup id
  by_contra! hno
  have along : Along U (mosaic w B) := by
    intro d L
    obtain ⟨k,hk,hmiss⟩ := hno (L+1)
    have he : B k = U k := ite_eq_right hmiss
    have zero (bad : ℕ → Prop) (hb : ∀ a ∈ U k, ¬ bad a) : toll (U k) bad = 0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun a h =>
        hb a (mem_filter.mp h).1 (mem_filter.mp h).2)
    refine ⟨k,by omega,baseAt w B k,?_⟩
    have hz := zero (fun a => ¬ mosaic w B (baseAt w B k+a))
      (fun a ham hn => hn ⟨k,a,by rwa [he],rfl⟩)
    rw [hz,Nat.mul_zero]
    omega
  obtain ⟨z,_,hit⟩ := (hu _).mp along H ha 0
  have hz : mosaic w B z := by simpa using hit 0 h0
  obtain ⟨i,a,ham,he⟩ := hz
  have hc : ¬ Contains (U i) H := by
    intro h
    have : B i = ∅ := ite_eq_left h
    rw [this] at ham
    exact notMem_empty _ ham
  apply hc
  refine ⟨a,?_⟩
  intro b hb
  have h := hit b hb
  rw [he] at h
  have hmem := localize (w := w) ham (Nat.lt_succ_of_le (le_sup (f := id) hb)) h
  rwa [show B i = U i from ite_eq_right hc] at hmem

end PrimePatterns.Selection
