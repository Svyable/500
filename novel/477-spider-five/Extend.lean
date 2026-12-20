import Spider
namespace SpiderFive

def mapRow (g : Nat → Nat) (x : Row) : Row := ⟨g x.a,g x.b,g x.c,g x.d,g x.e⟩

@[simp] theorem coord (g : Nat → Nat) (x : Row) (d : Fin 5) :
    atD (mapRow g x) d = g (atD x d) := by
  unfold atD
  split <;> rfl

theorem transport {k r s : Nat} {f : Rows} (h : Graceful k r f) (g : Nat → Nat)
    (bound : ∀ x, x ≤ 5*k → g x ≤ 5*k)
    (inj : ∀ x y, x ≤ 5*k → y ≤ 5*k → g x = g y → x = y)
    (hs : s = g r)
    (iso : ∀ x y, x ≤ 5*k → y ≤ 5*k → gap (g x) (g y) = gap x y) :
    Graceful k s (fun i => mapRow g (f i)) := by
  subst s
  have w (i) (hi : i < k) : edges (g r) (mapRow g (f i)) = edges r (f i) := by
    have a := (h.vertex i hi 0).1
    have b := (h.vertex i hi 1).1
    have c := (h.vertex i hi 2).1
    have d := (h.vertex i hi 3).1
    have e := (h.vertex i hi 4).1
    unfold edges mapRow
    congr 1
    · exact iso _ _ h.hub a
    · exact iso _ _ a b
    · exact iso _ _ b c
    · exact iso _ _ c d
    · exact iso _ _ d e
  refine ⟨bound _ h.hub, ?_, ?_, ?_, ?_⟩
  · intro i hi d
    obtain ⟨b,n⟩ := h.vertex i hi d
    rw [coord]
    exact ⟨bound _ b, fun eq => n (inj _ _ b h.hub eq)⟩
  · intro i hi d
    rw [w i hi]
    exact h.weight i hi d
  · intro i j hi hj d e eq
    rw [coord, coord] at eq
    exact h.labels i j hi hj d e (inj _ _ (h.vertex i hi d).1 (h.vertex j hj e).1 eq)
  · intro i j hi hj d e eq
    dsimp only at eq
    rw [w i hi, w j hj] at eq
    exact h.weights i j hi hj d e eq

def join (m n r : Nat) (p : Rows) : Rows :=
  fun i => if i < m then p i else mapRow (· + r) (base n (i-m))

theorem extend {m n r : Nat} {p : Rows} (hr : r ≤ 5*m)
    (v : ∀ i, i < m → ∀ d, atD (p i) d ≤ 5*(m+n) ∧
      (atD (p i) d < r ∨ r+5*n < atD (p i) d))
    (w : ∀ i, i < m → ∀ d, 5*n < atD (edges r (p i)) d ∧
      atD (edges r (p i)) d ≤ 5*(m+n))
    (u : Unique m p) (z : Unique m (fun i => edges r (p i))) :
    Graceful (m+n) r (join m n r p) := by
  have add (x y : Nat) : gap (x+r) (y+r) = gap x y := by unfold gap; omega
  have shift (x : Row) : edges r (mapRow (· + r) x) = edges 0 x := by
    simp [edges, mapRow, add, show gap r (x.a+r) = gap 0 x.a by unfold gap; omega]
  have inner (i) (hi : i < m+n) (le : ¬ i < m) (d : Fin 5) :=
    (start n).vertex (i-m) (by omega) d
  have wt (i) (hi : i < m+n) (le : ¬ i < m) (d : Fin 5) :=
    (start n).weight (i-m) (by omega) d
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi d
    unfold join
    split
    · have := v i ‹_› d; omega
    · rw [coord]; have := inner i hi ‹_› d; omega
  · intro i hi d
    unfold join
    split
    · have := w i ‹_› d; omega
    · rw [shift]; have := wt i hi ‹_› d; omega
  · intro i j hi hj d e eq
    unfold join at eq
    split at eq <;> split at eq
    · exact u i j ‹_› ‹_› d e eq
    · rw [coord] at eq; have := v i ‹_› d; have := inner j hj ‹_› e; omega
    · rw [coord] at eq; have := v j ‹_› e; have := inner i hi ‹_› d; omega
    · rw [coord, coord] at eq
      obtain ⟨a,b⟩ := (start n).labels (i-m) (j-m) (by omega) (by omega) d e (by omega)
      exact ⟨by omega,b⟩
  · intro i j hi hj d e eq
    simp only [join] at eq
    split at eq <;> split at eq
    · exact z i j ‹_› ‹_› d e eq
    · rw [shift] at eq; have := w i ‹_› d; have := wt j hj ‹_› e; omega
    · rw [shift] at eq; have := w j ‹_› e; have := wt i hi ‹_› d; omega
    · rw [shift, shift] at eq
      obtain ⟨a,b⟩ := (start n).weights (i-m) (j-m) (by omega) (by omega) d e eq
      exact ⟨by omega,b⟩
