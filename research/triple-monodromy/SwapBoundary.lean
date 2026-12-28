module

public import TokenRotation

@[expose] public section

/-!
# Swap-only physical boundary

A five-cycle plus an isolated sixth vertex admits a legal swap of two tokens,
but can never rotate all three. The isolate is forced into any independent
triple, and its token cannot move. This is a concrete failure of the shortcut
"nontrivial monodromy implies rotation".
-/

namespace TripleMonodromy.SwapBoundary

def cycle5Adj (a b : Fin 6) : Prop :=
  a.val < 5 ∧ b.val < 5 ∧ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val)

def graph : SimpleGraph (Fin 6) where
  Adj := cycle5Adj
  symm := ⟨by unfold cycle5Adj; decide⟩
  loopless := ⟨by unfold cycle5Adj; decide⟩

instance : DecidableRel graph.Adj := fun a b => by
  change Decidable (cycle5Adj a b)
  unfold cycle5Adj
  infer_instance

theorem isolate_no_edge : ∀ j : Fin 6, ¬ graph.Adj 5 j := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem every_triple_contains_isolate :
    ∀ t : Fin 3 → Fin 6, Legal graph t → ∃ i : Fin 3, t i = 5 := by
  unfold Legal Function.Injective
  decide

theorem isolate_stays {t u : Fin 3 → Fin 6} (h : Move graph t u) (i : Fin 3)
    (hi : t i = 5) : u i = 5 := by
  obtain ⟨_, j, ha, hf⟩ := h
  by_cases hj : i = j
  · subst j
    rw [hi] at ha
    exact (isolate_no_edge _ ha).elim
  · exact (hf i hj).trans hi

theorem isolate_stays_chain {t u : Fin 3 → Fin 6}
    (h : Relation.ReflTransGen (Move graph) t u) (i : Fin 3) (hi : t i = 5) :
    u i = 5 := by
  induction h with
  | refl => exact hi
  | tail _ hm ih => exact isolate_stays hm i ih

theorem not_rotates (t : Fin 3 → Fin 6) (ht : Legal graph t) :
    ¬ Rotates graph t := by
  intro hr
  obtain ⟨i, hi⟩ := every_triple_contains_isolate t ht
  have h := isolate_stays_chain hr i hi
  have he : i + 1 = i := ht.1 (h.trans hi.symm)
  exact cycleShift_ne i ((cycleShift_apply i).trans he)

def t0 : Fin 3 → Fin 6 := ![0, 2, 5]
def t1 : Fin 3 → Fin 6 := ![4, 2, 5]
def t2 : Fin 3 → Fin 6 := ![4, 1, 5]
def t3 : Fin 3 → Fin 6 := ![3, 1, 5]
def t4 : Fin 3 → Fin 6 := ![3, 0, 5]
def t5 : Fin 3 → Fin 6 := ![2, 0, 5]

theorem t0_legal : Legal graph t0 := by unfold Legal Function.Injective; decide

theorem step01 : Move graph t0 t1 := by unfold Move Legal Function.Injective; decide
theorem step12 : Move graph t1 t2 := by unfold Move Legal Function.Injective; decide
theorem step23 : Move graph t2 t3 := by unfold Move Legal Function.Injective; decide
theorem step34 : Move graph t3 t4 := by unfold Move Legal Function.Injective; decide
theorem step45 : Move graph t4 t5 := by unfold Move Legal Function.Injective; decide

theorem target_swap : t5 = t0 ∘ (Equiv.swap (0 : Fin 3) 1) := by
  decide

theorem swap_witness :
    Relation.ReflTransGen (Move graph) t0 (t0 ∘ Equiv.swap (0 : Fin 3) 1) := by
  rw [← target_swap]
  exact ((((Relation.ReflTransGen.single step01).tail step12).tail step23).tail step34).tail step45

theorem actual_swap_without_rotation :
    Legal graph t0 ∧
    Relation.ReflTransGen (Move graph) t0 (t0 ∘ Equiv.swap (0 : Fin 3) 1) ∧
    ¬ ∃ t : Fin 3 → Fin 6, Legal graph t ∧ Rotates graph t := by
  refine ⟨t0_legal, swap_witness, ?_⟩
  rintro ⟨t, ht, hr⟩
  exact not_rotates t ht hr

end TripleMonodromy.SwapBoundary
