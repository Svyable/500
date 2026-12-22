import Model
namespace Four
variable {n : Nat} {u : Seq}

private theorem inj {s : List Nat} {f : Seq} (h : (s.map f).Nodup)
    (i : Nat) (a : i ∈ s) (j : Nat) (b : j ∈ s) (e : f i = f j) : i=j := by
  induction s with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp a with rfl|ai <;> rcases List.mem_cons.mp b with rfl|bj
    · rfl
    · exact False.elim (ne (List.mem_map.mpr ⟨j,bj,e.symm⟩))
    · exact False.elim (ne (List.mem_map.mpr ⟨i,ai,e⟩))
    exact ih nd' ai bj

def brief (u : Seq) (x : Nat) := w u (w u x) = x ∨ w u (w u (w u x)) = x

theorem aggregate (t : Tree n u) (p q : Price)
    (one : ∀ x ∈ labels n, w u x=x → p x ≤ q x)
    (two : ∀ x ∈ labels n, ∀ y ∈ labels n, y<x → w u x=y → w u y=x →
      p x+p y ≤ q x+q y)
    (three : ∀ x ∈ labels n, ∀ y ∈ labels n, ∀ z ∈ labels n, y<x → z<x → y ≠ z →
      w u x=y → w u y=z → w u z=x → p x+p y+p z ≤ q x+q y+q z)
    (long : ∀ x ∈ labels n, ¬ brief u x → p x ≤ q x) :
    total (labels n) p ≤ total (labels n) q := by
  let cost := fun (f : Price) (x : Nat) => f x + f (w u x)
  let six := fun (f : Price) (x : Nat) => cost f x + cost f (w u (w u x)) +
    cost f (w u (w u (w u (w u x))))
  have move (f : Price) : total (labels n) (fun i => f (w u i)) = total (labels n) f :=
    (mapSum _ _ _).symm.trans (sameSum t.graceful f)
  have twice (f : Price) :
      total (labels n) (fun i => f (w u (w u i))) = total (labels n) f :=
    (move (fun i => f (w u i))).trans (move f)
  have sum6 (f : Price) : total (labels n) (six f) = 6 * total (labels n) f := by
    have c : total (labels n) (cost f) = total (labels n) f + total (labels n) f :=
      (addSum _ f (fun i => f (w u i))).trans (by rw [move f])
    unfold six
    rw [addSum,addSum,twice (fun i => cost f (w u (w u i))),twice (cost f),c]
    omega
  have pass (x) (a : x ∈ labels n) (h : ¬ brief u x) : ¬ brief u (w u x) := by
    have i := inj (t.graceful.nodup_iff.mpr (nd n))
    rintro (b|b)
    · exact h (.inl (i _ (t.next (t.next a)) x a b))
    exact h (.inr (i _ (t.next (t.next (t.next a))) x a b))
  have local6 (x) (a : x ∈ labels n) : six p x ≤ six q x := by
    have b := t.next a
    have c := t.next b
    unfold six cost
    by_cases d : brief u x
    · by_cases e : w u x=x
      · have := one x a e
        simp only [e];omega
      rcases d with d|d
      · have pair : p x + p (w u x) ≤ q x + q (w u x) := by
          by_cases l : w u x < x
          · exact two x a _ b l rfl d
          have := two _ b x a (by omega) d rfl
          omega
        simp only [d]; omega
      have ne : w u (w u x) ≠ x := by
        intro eq
        rw [eq] at d
        contradiction
      have ne' : w u (w u x) ≠ w u x := by
        intro eq
        rw [eq,eq] at d
        contradiction
      simp only [d]
      by_cases l : w u x < x ∧ w u (w u x) < x
      · have := three x a _ b _ c l.1 l.2 ne'.symm rfl rfl d
        omega
      by_cases m : w u x < w u (w u x)
      · have := three _ c x a _ b (by omega) m (Ne.symm e) d rfl rfl
        omega
      have := three _ b _ c x a (by omega) (by omega) ne rfl d rfl
      omega
    have d1 := pass _ a d
    have d2 := pass _ b d1
    have d3 := pass _ c d2
    have d4 := pass _ (t.next c) d3
    have d5 := pass _ (t.next (t.next c)) d4
    have := long _ a d
    have := long _ b d1
    have := long _ c d2
    have := long _ (t.next c) d3
    have := long _ (t.next (t.next c)) d4
    have := long _ (t.next (t.next (t.next c))) d5
    omega
  have := mono (f:=six p) (g:=six q) local6
  rw [sum6,sum6] at this
  omega
end Four
