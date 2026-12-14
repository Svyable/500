import Tail

/-!
Exact Zarankiewicz numbers with three rows outside a forbidden rectangle.
The forbidden dimensions are (m-3) by (3a+2), with the first dimension
on the m side. Repeated columns are allowed.
-/
open Finset
namespace Atlas213

def bonus (m n a : ℕ) : ℤ :=
  let B : ℤ := (a:ℤ)*m.choose 2 + (m:ℤ)/2
  let L : ℤ := (3*(a:ℤ)+1)*m.choose 3
  if L < n then L-n else min n (min B ((L-n)/((m:ℤ)-3)))

def answer (m n a : ℕ) : ℤ := ((m:ℤ)-3)*n + bonus m n a

private theorem optimize {m n a : ℕ} (hm : 10 ≤ m)
    (hn : a*m.choose 2 + 5 ≤ n) :
    let s : Finset (Fin m) := univ
    (∀ F, Free s a F → cols s F = n → gain s F ≤ bonus m n a) ∧
    ∃ F, Free s a F ∧ cols s F = n ∧ gain s F = bonus m n a := by
  intro s
  have cs : s.card = m := card_fin _
  have sz : 10 ≤ s.card := by omega
  have nt : base s a + 5 ≤ (n:ℤ) := by
    unfold base; rw [cs]; exact_mod_cast hn
  have e : bonus m n a =
      if budget s a < n then budget s a - n
      else min (n:ℤ) (min (peak s a) ((budget s a-n)/((s.card:ℤ)-3))) := by
    simp only [budget,peak,base,cs,bonus]
  rw [e]
  split
  next l =>
    refine ⟨?_,last_build s sz a (by omega) n l.le⟩
    intro F ok c
    have := last_bound s sz a F ok
    omega
  next l =>
    have pos : 0 < (s.card:ℤ)-3 := by omega
    constructor
    · intro F ok c
      obtain ⟨u,v⟩ := offset s sz a F ok
      refine le_min (by omega) (le_min u ?_)
      rw [Int.le_ediv_iff_mul_le pos,mul_comm]
      have := roman s sz a F ok
      omega
    · have np : 0 ≤ peak s a := by
        unfold peak base
        exact add_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have nd : 0 ≤ (budget s a-n)/((s.card:ℤ)-3) := by
        rw [Int.le_ediv_iff_mul_le pos,zero_mul]
        omega
      apply build s (by omega) a (by omega) n _ (by omega) (by omega) (by omega)
      rw [← le_sub_iff_add_le,mul_comm,← Int.le_ediv_iff_mul_le pos]
      omega

/-- Exact maximum among all binary matrices. Each column is its set of one-rows. -/
theorem zarankiewicz {m n a : ℕ} (hm : 10 ≤ m) (hn : a*m.choose 2 + 5 ≤ n) :
    (∀ A : Fin n → Finset (Fin m),
      (∀ r : Finset (Fin m), r.card = m-3 →
        (univ.filter (fun j => r ⊆ A j)).card < 3*a+2) →
      ((∑ j, (A j).card : ℕ) : ℤ) ≤ answer m n a) ∧
    ∃ A : Fin n → Finset (Fin m),
      (∀ r : Finset (Fin m), r.card = m-3 →
        (univ.filter (fun j => r ⊆ A j)).card < 3*a+2) ∧
      ((∑ j, (A j).card : ℕ) : ℤ) = answer m n a := by
  obtain ⟨up,F,ok,c,g⟩ := optimize hm hn
  constructor
  · intro A h
    obtain ⟨P,np,p⟩ := encode A
    have u := up P ((p.iff_free np (by omega) a).mpr h) p.size
    rw [← p.total,count_ones,p.size,card_fin]
    exact add_le_add_right u _
  · obtain ⟨A,p⟩ := decode F ok.1 c
    refine ⟨A,(p.iff_free ok.1 (by omega) a).mp ok,?_⟩
    rw [← p.total,count_ones,c,g,card_fin]
    rfl

#print axioms zarankiewicz

end Atlas213
