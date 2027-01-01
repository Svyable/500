import Std

/-!
Enumerate words with prescribed multiplicities of symbols 2 and 4.
Every remaining position has three choices. The factorial identity
uses multiplication only, so no rounding or divisibility lemma is needed.
-/
namespace Warning.Balanced

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private abbrev Word (k : Nat) := Fin k → Fin 5

private def count {k : Nat} (w : Word k) (x : Fin 5) : Nat :=
  (List.finRange k).countP (fun i => decide (w i = x))

private def prepend {k : Nat} (x : Fin 5) (w : Word k) : Word (k+1) :=
  Fin.cases x w

private theorem count_prefix {k : Nat} (x y : Fin 5) (w : Word k) :
    count (prepend x w) y = count w y + if x = y then 1 else 0 := by
  simp only [count, List.finRange_succ, List.countP_cons, List.countP_map,
    Function.comp_def, prepend, Fin.cases_succ, Fin.cases_zero]
  by_cases h : x = y <;> simp [h] <;> rfl

private theorem injective_prefix {k : Nat} (x : Fin 5) :
    Function.Injective (prepend (k := k) x) := by
  intro u v h
  funext i
  simpa only [prepend, Fin.cases_succ] using congrFun h i.succ

/-- A tail to be prefixed by a symbol contributing u twos and v fours. -/
private def Tails {k : Nat} (l : List (Word k)) (a b u v : Nat) : Prop :=
  l.Nodup ∧ ∀ w ∈ l, count w 2 + u = a ∧ count w 4 + v = b

/-- Construct the roster in descending order of the first symbol.
A lower bound on that symbol keeps successive batches disjoint. -/
private def Batch {k : Nat} (l : List (Word (k+1))) (a b lo : Nat) : Prop :=
  l.Nodup ∧ ∀ w ∈ l, count w 2 = a ∧ count w 4 = b ∧ lo ≤ (w 0).val

private theorem extend {k a b : Nat} (x : Fin 5) {l : List (Word k)}
    {r : List (Word (k+1))}
    (hl : Tails l a b (if x = 2 then 1 else 0) (if x = 4 then 1 else 0))
    (hr : Batch r a b (x.val + 1)) :
    Batch (l.map (prepend x) ++ r) a b x.val := by
  constructor
  · refine List.nodup_append.mpr ⟨?_, hr.1, ?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (injective_prefix x e)) hl.1
    · intro u hu v hv e
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
      subst v
      have h := (hr.2 _ hv).2.2
      simp only [prepend, Fin.cases_zero] at h
      omega
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      rw [count_prefix, count_prefix]
      exact ⟨(hl.2 v hv).1, (hl.2 v hv).2, Nat.le_refl _⟩
    · obtain ⟨ha,hb,hi⟩ := hr.2 w h
      exact ⟨ha,hb,by omega⟩

private theorem enumerate (k a b c : Nat) (fit : a + b + c = k) :
    ∃ l : List (Word k), l.Nodup ∧ (∀ w ∈ l, count w 2 = a ∧ count w 4 = b) ∧
      l.length * fact a * fact b * fact c = fact k * 3^c := by
  induction k generalizing a b c with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    refine ⟨[fun _ => 0], ?_⟩
    simp [count,ha,hb,hc,fact]
  | succ k ih =>
    have twos : ∃ l : List (Word k), Tails l a b 1 0 ∧
        l.length * fact a * fact b * fact c = a * (fact k * 3^c) := by
      cases a with
      | zero => exact ⟨[], by simp [Tails]⟩
      | succ a =>
        obtain ⟨l,hn,hw,he⟩ := ih a b c (by omega)
        refine ⟨l, ⟨hn, fun w h => ?_⟩, ?_⟩
        · simp [(hw w h).1, (hw w h).2]
        · rw [fact]
          grind
    have fours : ∃ l : List (Word k), Tails l a b 0 1 ∧
        l.length * fact a * fact b * fact c = b * (fact k * 3^c) := by
      cases b with
      | zero => exact ⟨[], by simp [Tails]⟩
      | succ b =>
        obtain ⟨l,hn,hw,he⟩ := ih a b c (by omega)
        refine ⟨l, ⟨hn, fun w h => ?_⟩, ?_⟩
        · simp [(hw w h).1, (hw w h).2]
        · rw [fact]
          grind
    have neutral : ∃ l : List (Word k), Tails l a b 0 0 ∧
        3 * l.length * fact a * fact b * fact c = c * (fact k * 3^c) := by
      cases c with
      | zero => exact ⟨[], by simp [Tails]⟩
      | succ c =>
        obtain ⟨l,hn,hw,he⟩ := ih a b c (by omega)
        refine ⟨l, ⟨hn, fun w h => hw w h⟩, ?_⟩
        rw [fact, Nat.pow_succ]
        grind
    obtain ⟨l₂,h₂,e₂⟩ := twos
    obtain ⟨l₄,h₄,e₄⟩ := fours
    obtain ⟨l₀,h₀,e₀⟩ := neutral
    have empty : Batch (k := k) [] a b 5 := by simp [Batch]
    have h := extend 0 h₀ (extend 1 h₀ (extend 2 h₂ (extend 3 h₀ (extend 4 h₄ empty))))
    refine ⟨_, h.1, fun w hw => ⟨(h.2 w hw).1, (h.2 w hw).2.1⟩, ?_⟩
    simp only [List.length_append, List.length_map, List.length_nil]
    rw [fact]
    grind

theorem supply (k t : Nat) (fit : 2*t ≤ k) :
    ∃ l : List (Fin k → Fin 5), l.Nodup ∧
      (∀ w ∈ l, (List.finRange k).countP (fun i => decide (w i = 2)) = t ∧
        (List.finRange k).countP (fun i => decide (w i = 4)) = t) ∧
      l.length * fact t * fact t * fact (k-2*t) = fact k * 3^(k-2*t) :=
  enumerate k t t (k-2*t) (by omega)

end Warning.Balanced
