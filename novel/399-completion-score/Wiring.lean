module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Image

@[expose] public section

/-! Exact shuffle multiplicities and independent slot relabellings.
All counts are finite. No assumption of independent copies of a variable. -/
namespace Trifference.Wiring
open Finset Equiv
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {I S : Type}
abbrev Fiber (u : I → S) (s : S) := {i // u i = s}
abbrev Compatible (u v : I → S) := {p : Perm I // ∀ i, v (p i) = u i}

def restrict (u v : I → S) (p : Compatible u v) (s : S) : Fiber u s ≃ Fiber v s where
  toFun i := ⟨p.val i.val,(p.property i.val).trans i.property⟩
  invFun j := ⟨p.val.symm j.val,by rw [← p.property, apply_symm_apply]; exact j.property⟩
  left_inv i := Subtype.ext (symm_apply_apply _ _)
  right_inv j := Subtype.ext (apply_symm_apply _ _)

def assemble (u v : I → S) (e : ∀ s, Fiber u s ≃ Fiber v s) : Compatible u v :=
  ⟨((sigmaFiberEquiv u).symm.trans (sigmaCongrRight e)).trans (sigmaFiberEquiv v),
    fun i => (e (u i) ⟨i,rfl⟩).property⟩

def split (u v : I → S) : Compatible u v ≃ (∀ s, Fiber u s ≃ Fiber v s) where
  toFun := restrict u v
  invFun := assemble u v
  left_inv p := by
    apply Subtype.ext
    ext i
    rfl
  right_inv e := by
    funext s
    ext ⟨i,hi⟩
    subst s
    rfl

variable [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

def hist (u : I → S) (s : S) : ℕ := Fintype.card (Fiber u s)

/-- Exactly the product of the factorials if the state counts match, zero otherwise. -/
theorem shuffle (u v : I → S) :
    (univ.filter (fun p : Perm I => ∀ i, v (p i) = u i)).card =
      if hist u = hist v then ∏ s, (hist u s).factorial else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (split u v)]
  split
  · rename_i eq
    rw [Fintype.card_pi]
    exact prod_congr rfl fun s _ => Fintype.card_equiv (Fintype.equivOfCardEq (congrFun eq s))
  · rename_i neq
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => neq (funext fun s => Fintype.card_congr (e s))⟩

variable {K A : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]

def block (u : K → A) (a : A) := univ.filter fun i => u i = a

/-- The equality class of every row, so labels themselves are forgotten. -/
def state (u : K → A) (i : K) := block u (u i)

omit [Fintype A] [DecidableEq K] in
theorem same_class (u : K → A) (i j : K) : j ∈ state u i ↔ u j = u i := by
  simp [state,block]

omit [Fintype A] [DecidableEq K] in
private theorem class_at (u : K → A) (a : A) (i : K) :
    i ∈ block u a ↔ u i = a := by simp [block]

private theorem at_nonempty (u : K → A) (t : Finset K) (i : K) (hi : i ∈ t) :
    hist (block u) t = if state u i = t then 1 else 0 := by
  have test (a : A) : block u a = t ↔ state u i = t ∧ a = u i := by
    constructor
    · intro e
      have ha := (class_at u a i).mp (e.symm ▸ hi)
      exact ⟨by simp [state,ha,e],ha.symm⟩
    · rintro ⟨e,rfl⟩
      exact e
  unfold hist
  rw [Fintype.card_subtype]
  by_cases e : state u i = t <;> simp [test,e,Finset.filter_eq']

theorem unused (u : K → A) :
    hist (block u) ∅ = Fintype.card A - (univ.image u).card := by
  have test (a : A) : block u a = ∅ ↔ a ∉ univ.image u := by
    simp [block,filter_eq_empty_iff]
  unfold hist
  rw [Fintype.card_subtype]
  simp only [test]
  rw [show (univ.filter fun a => a ∉ univ.image u) = univ \ univ.image u by ext; simp,
    card_sdiff_of_subset (subset_univ _),card_univ]

theorem profile (u v : K → A) : hist (block u) = hist (block v) ↔ state u = state v := by
  constructor
  · intro eq
    funext i
    have hi := (same_class u i i).mpr rfl
    have e := congrFun eq (state u i)
    rw [at_nonempty u _ i hi,at_nonempty v _ i hi,ite_eq_left rfl] at e
    split at e
    · exact (by assumption : state v i = state u i).symm
    · contradiction
  intro eq
  have rest (t : Finset K) (ht : t ≠ ∅) : hist (block u) t = hist (block v) t := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    rw [at_nonempty u t i hi,at_nonempty v t i hi,eq]
  funext t
  by_cases ht : t = ∅
  · subst t
    have total (w : K → A) : ∑ s, hist (block w) s = Fintype.card A := by
      simpa only [hist,Fiber,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] using
        Fintype.sum_fiberwise (block w) (fun _ => (1:ℕ))
    have e := (total u).trans (total v).symm
    rw [← add_sum_erase _ _ (mem_univ ∅),← add_sum_erase _ (hist (block v)) (mem_univ ∅)] at e
    exact Nat.add_right_cancel (e.trans (congrArg (_ + ·)
      (sum_congr rfl fun s hs => (rest s (mem_erase.mp hs).1).symm)))
  exact rest t ht

/-- A uniform permutation of the alphabet is shared by all rows at one slot. -/
theorem relabel (u v : K → A) :
    (univ.filter fun τ : Perm A => ∀ j, τ (u j) = v j).card =
      if state u = state v then (Fintype.card A - (univ.image v).card).factorial else 0 := by
  have test (τ : Perm A) : (∀ a, block v (τ a) = block u a) ↔ ∀ j, τ (u j) = v j := by
    constructor
    · intro e j
      have mem : j ∈ block v (τ (u j)) := by rw [e]; exact (class_at _ _ _).mpr rfl
      exact ((class_at _ _ _).mp mem).symm
    intro e a
    ext i
    rw [class_at,class_at,← e,τ.injective.eq_iff]
  have q := shuffle (block u) (block v)
  simp only [test,profile] at q
  rw [q]
  split
  · rename_i eq
    rw [(profile u v).mpr eq,prod_eq_single (∅ : Finset K),unused]
    · intro t _ ht
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
      rw [at_nonempty v t i hi]
      split <;> decide
    · simp
  rfl

abbrev states (w : I → K → A) := hist (fun i => state (w i))

/-- Count all shuffles and slot permutations leading to a prescribed table.
The input u may repeat any variable with any multiplicity. -/
theorem wiring (u v : I → K → A) :
    (univ.filter (fun r : Perm I × (I → Perm A) =>
      ∀ i j, r.2 i (u (r.1 i) j) = v i j)).card =
      if states v = states u then
        (∏ s, (states v s).factorial) *
          (∏ i, (Fintype.card A - (univ.image (v i)).card).factorial)
      else 0 := by
  let d := fun i => (Fintype.card A - (univ.image (v i)).card).factorial
  have fixed (p : Perm I) :
      (∑ τ : I → Perm A, if ∀ i j, τ i (u (p i) j) = v i j then 1 else 0 : ℕ) =
        if ∀ i, state (u (p i)) = state (v i) then ∏ i,d i else 0 := by
    have eq := Fintype.prod_sum (fun i (t : Perm A) =>
       if ∀ j, t (u (p i) j) = v i j then 1 else (0:ℕ))
    simp only [← Finset.card_filter,relabel,prod_ite_zero,prod_const_one,mem_univ,forall_true_left] at eq
    simpa only [card_filter] using eq.symm
  rw [card_filter,Fintype.sum_prod_type]
  simp only [fixed,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  have sh := shuffle (fun i => state (v i)) (fun i => state (u i))
  rw [sh]
  rw [ite_mul,zero_mul]

abbrev Draw (I A : Type) := Perm I × (I → Perm A)
def view (u : I → K → A) (r : Draw I A) (i : I) (j : K) := r.2 i (u (r.1 i) j)
def free (v : I → K → A) := ∏ i, (Fintype.card A - (univ.image (v i)).card).factorial

/-- Sum a test of transformed local views over all random choices. -/
theorem law {R : Type} [CommSemiring R] (u : I → K → A) (Q : (I → K → A) → R) :
    ∑ r : Draw I A, Q (view u r) =
      ∑ v : I → K → A, if states v = states u then
        ((∏ s, (states v s).factorial : ℕ) : R) * (free v : R) * Q v else 0 := by
  rw [← Finset.sum_fiberwise univ (view u) (fun r => Q (view u r))]
  apply sum_congr rfl
  intro v _
  rw [show (∑ r : Draw I A with view u r = v, Q (view u r)) =
          ∑ r : Draw I A with view u r = v, Q v from
    sum_congr rfl (fun r hr => congrArg Q (mem_filter.mp hr).2)]
  have e (r : Draw I A) : view u r = v ↔ ∀ i j, r.2 i (u (r.1 i) j) = v i j := by
    simp only [funext_iff,view]
  simp only [sum_const,nsmul_eq_mul,e,wiring]
  split <;> simp [free]

/-- The exact contribution of an arbitrary type L factors into separate
weighted sums on variables and on target tables. U can copy variables to
the slots many times. Q may inspect the entire transformed table. -/
theorem type_sum {R X : Type} [CommSemiring R] (inputs : Finset X)
    (U : X → I → K → A) (P : X → R) (Q : (I → K → A) → R) (L : (K → Finset K) → ℕ) :
    (∑ x ∈ inputs with states (U x) = L, P x * ∑ r : Draw I A, Q (view (U x) r)) =
      (∑ x ∈ inputs with states (U x) = L, P x) *
        (((∏ s, (L s).factorial : ℕ) : R) *
          ∑ v : I → K → A with states v = L, (free v : R) * Q v) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [law,(mem_filter.mp hx).2,← sum_filter]
  apply congrArg (P x * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2,mul_assoc]

def output (u : I → A) (r : Draw I A) (i : I) : A := r.2 i (u (r.1 i))

/-- A fixed source word gives exactly the same number of draws for every
target table, even when several slots are copies of a single variable. -/
theorem one_row (u v : I → A) :
    (univ.filter fun r : Draw I A => output u r = v).card =
      (Fintype.card I).factorial *
        (Fintype.card A - 1).factorial ^ Fintype.card I := by
  let c := fun w : I → A => fun i (_ : Unit) => w i
  let full := fun _ : Unit => (univ : Finset Unit)
  have key (w : I → A) (i : I) : state (c w i) = full := by
    funext j
    ext k
    simp [full,state,block,c]
  have e (w : I → A) (s : Unit → Finset Unit) :
      states (c w) s = if full = s then Fintype.card I else 0 := by
    unfold states hist
    rw [Fintype.card_subtype]
    by_cases t : full = s <;> simp [key,t]
  have eq : states (c v) = states (c u) := funext fun s => (e _ _).trans (e _ _).symm
  have main := wiring (c u) (c v)
  have cond (r : Draw I A) : (∀ i j, r.2 i (c u (r.1 i) j) = c v i j) ↔ output u r = v := by
    simp [c,output,funext_iff]
  simp only [cond,eq,ite_true] at main
  rw [main,prod_eq_single full]
  · rw [e,ite_eq_left rfl]
    simp [c]
  · intro t _ ht
    simp [e,Ne.symm ht]
  · simp

/-- Numerator of the first moment, with all denominators cleared. -/
theorem mean {J : Type} [Fintype J] [DecidableEq J] (read : I → J)
    (accept : Finset (I → A)) :
    (∑ r : Draw I A, (univ.filter fun x : J → A =>
        output (x ∘ read) r ∈ accept).card) =
      Fintype.card (J → A) * (accept.card * ((Fintype.card I).factorial *
        (Fintype.card A - 1).factorial ^ Fintype.card I)) := by
  simp only [card_filter]
  rw [sum_comm]
  have row (x : J → A) :
      (∑ r : Draw I A, if output (x ∘ read) r ∈ accept then 1 else 0 : ℕ) =
        accept.card * ((Fintype.card I).factorial *
          (Fintype.card A - 1).factorial ^ Fintype.card I) := by
    have eq (r : Draw I A) :
        (if output (x ∘ read) r ∈ accept then 1 else 0 : ℕ) =
          ∑ v ∈ accept, if output (x ∘ read) r = v then 1 else 0 := by rw [sum_ite_eq]
    simp only [eq]
    rw [sum_comm]
    simp only [← card_filter,one_row,sum_const,nsmul_eq_mul,Nat.cast_id]
  simp only [row,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

end Trifference.Wiring
