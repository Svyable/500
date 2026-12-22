import Rigidity

open Finset
namespace Piles
variable {k s : ℕ} {B : ℤ}

/-- Zero-based standard tableaux of square shape. -/
abbrev Tableau (k : ℕ) := {e : Cell k ≃ Idx k //
  ∀ p q, p.1 ≤ q.1 → p.2 ≤ q.2 → p ≠ q → e p < e q}

def word (B : ℤ) (s : ℕ) (e : Tableau k) (i : Idx k) :=
  value B (s*s) s (e.val.symm i)

def Winners (k s : ℕ) (B : ℤ) := {x : Idx k → ℤ | (∀ i, 0 ≤ x i) ∧
  (∑ i, x i) = k*k*B+(s:ℤ)^2 ∧ ∀ u : Finset (Idx k),
    MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ k*B+tri k+s}

theorem advances (B : ℤ) (s : ℕ) (e : Tableau k) (p q : Cell k) :
    (up (word B s e) (e.val p) (e.val q) → p.1 < q.1) ∧
    (down (word B s e) (e.val p) (e.val q) → p.2 < q.2) := by
  have aux (h : e.val p < e.val q) : ¬ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) :=
    fun g => (e.property q p g.1 g.2 (by rintro rfl; exact lt_irrefl _ h)).not_ge h.le
  simp only [up, down, word, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h,g⟩
    by_contra! bad
    exact (slope B (s*s) s q p bad (by have := aux h; omega)
      (by rintro rfl; exact lt_irrefl _ h)).not_ge g
  · rintro ⟨h,g⟩
    by_contra! bad
    exact (slope B (s*s) s p q (by have := aux h; omega) bad
      (by rintro rfl; exact lt_irrefl _ h)).not_ge g

theorem tableau_wins (hb : (k:ℤ) ≤ B) (hs : s ≤ k) (e : Tableau k) :
    word B s e ∈ Winners k s B := by
  let x := word B s e
  refine ⟨?_,?_,?_⟩
  · intro i; unfold word value extra; split <;> omega
  · simpa [word, sq] using (e.val.symm.sum_comp (value B (s*s) s)).trans
      (mass_value B hs le_rfl)
  intro u hu
  rcases hu with hu | hu
  · refine collect (x := x) (by omega : 0 ≤ B) hs (fun i => (e.val.symm i).1) ?_ ?_
      u ((up_iff x u).mpr hu)
    · intro i j h
      exact ((advances B s e (e.val.symm i) (e.val.symm j)).1 (by simpa using h)).ne
    · intro i; unfold x word value extra charge; split_ifs <;> omega
  · refine collect (x := x) (by omega : 0 ≤ B) hs (fun i => (e.val.symm i).2.rev) ?_ ?_
      u ((down_iff x u).mpr hu)
    · intro i j h he
      exact ((advances B s e (e.val.symm i) (e.val.symm j)).2
        (by simpa using h)).ne (Fin.rev_injective he)
    · intro i; unfold x word value extra charge
      rw [Fin.rev_rev, Fin.val_rev (e.val.symm i).2]
      split_ifs <;> omega

theorem word_injective (B : ℤ) (s : ℕ) : Function.Injective (word (k := k) B s) := by
  intro e f h
  let g := fun p => f.val.symm (e.val p)
  have a (p q : Cell k) := advances B s f (g p) (g q)
  simp only [g, Equiv.apply_symm_apply, ← h] at a
  have col (j : Fin k) : StrictMono (fun i => (g (i,j)).1) := by
    intro i l hil
    have ne : (i,j) ≠ (l,j) := by simp [hil.ne]
    apply (a (i,j) (l,j)).1
    refine ⟨e.property _ _ hil.le le_rfl ne, ?_⟩
    simp only [word, Equiv.symm_apply_apply]
    exact (slope B (s*s) s (i,j) (l,j) hil.le le_rfl ne).le
  have row (i : Fin k) : StrictMono (fun j => (g (i,j)).2) := by
    intro j l hjl
    have ne : (i,j) ≠ (i,l) := by simp [hjl.ne]
    apply (a (i,j) (i,l)).2
    refine ⟨e.property _ _ le_rfl hjl.le ne, ?_⟩
    simp only [word, Equiv.symm_apply_apply]
    exact (slope B (s*s) s (i,l) (i,j) le_rfl hjl.le ne.symm).le
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨i,j⟩
  apply f.val.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (congrFun (col j).eq_id i) (congrFun (row i).eq_id j)

theorem tableau_bijection (hs : 0 < s) (hsk : s < k)
    (big : (2*(k:ℤ)*(k+1)+3)*(tri k+k) ≤ B) :
    Function.Injective (word (k := k) B s) ∧
      Set.range (word (k := k) B s) = Winners k s B := by
  have ht : 0 ≤ tri k := by rw [tri_eq]; positivity
  have hb : (k:ℤ) ≤ B := by
    have h : (1:ℤ) ≤ 2*k*(k+1)+3 := by nlinarith
    exact (show (k:ℤ) ≤ tri k+k by omega).trans
      ((le_mul_of_one_le_left (by positivity) h).trans big)
  refine ⟨word_injective B s, Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨e,rfl⟩; exact tableau_wins hb hsk.le e
  rintro ⟨hx,hm,hc⟩
  obtain ⟨e,u,d,w⟩ := square_rigidity hs hsk big x hx hm hc
  have order : ∀ p q : Cell k, p.1 ≤ q.1 → p.2 ≤ q.2 → p ≠ q → e p < e q := by
    intro p q h g ne
    by_contra! bad
    have lt := lt_of_le_of_ne bad (e.injective.ne ne.symm)
    rcases le_total (x (e q)) (x (e p)) with a|a
    · exact h.not_gt (u q p ⟨lt,a⟩)
    · exact g.not_gt (d q p ⟨lt,a⟩)
  refine ⟨⟨e,order⟩,?_⟩
  funext t
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective t
  simp only [word, Equiv.symm_apply_apply, w, value, extra]
  have : i.rev.val < s → j.val < s → s*i.rev.val+j.val < s*s := by
    intro hi hj
    have := Nat.mul_le_mul_left s hi
    rw [Nat.mul_succ] at this
    omega
  split_ifs <;> grind
end Piles
#print axioms Piles.tableau_bijection
