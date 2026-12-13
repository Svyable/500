import Cycle

namespace LastPair
open ThreeMarks Matrix Finset Equiv
variable {K : Type*} [Field K]

private lemma balance (s d : Perm D)
    (hs : ∀ i, i ≠ 4 → i ≠ 5 → (s i).val ≤ (d i).val) :
    (d 4).val + (d 5).val ≤ (s 4).val + (s 5).val ∧
    ((d 4).val + (d 5).val = (s 4).val + (s 5).val →
      (∀ i, i ≠ 4 → i ≠ 5 → s i = d i) ∧ (s 4 = d 4 ∨ s 4 = d 5)) := by
  have eq : ∑ i, (s i).val = ∑ i, (d i).val := (Equiv.sum_comp s Fin.val).trans (Equiv.sum_comp d Fin.val).symm
  simp only [Fin.sum_univ_succ] at eq
  change (s 0).val + ((s 1).val + ((s 2).val + ((s 3).val + ((s 4).val + ((s 5).val + 0))))) =
    (d 0).val + ((d 1).val + ((d 2).val + ((d 3).val + ((d 4).val + ((d 5).val + 0))))) at eq
  have a := hs 0 (by decide) (by decide)
  have b := hs 1 (by decide) (by decide)
  have c := hs 2 (by decide) (by decide)
  have e := hs 3 (by decide) (by decide)
  refine ⟨by omega, fun h => ?_⟩
  have fix (i : D) (hi : i ≠ 4) (hj : i ≠ 5) : s i = d i := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases this with rfl|rfl|rfl|rfl <;> apply Fin.ext <;> omega
  refine ⟨fix, ?_⟩
  obtain ⟨i,hi⟩ := d.surjective (s 4)
  by_cases h4 : i = 4
  · exact Or.inl (h4 ▸ hi.symm)
  by_cases h5 : i = 5
  · exact Or.inr (h5 ▸ hi.symm)
  exact (h4 (s.injective ((fix i h4 h5).trans hi))).elim

def Flag (B : D → M K) : Prop := ∀ i : D, i ≠ 4 → i ≠ 5 →
  ∀ r, B i r r ≠ 0 ∧ ∀ t, B i r t ≠ 0 → t.val ≤ r.val

def shift : Board D := fun i => Equiv.addRight (i + 2)
def start (B : D → M K) (p : Board D) := ThreeMarks.col (fun i _ => B i) p

private def fill (B : D → M K) (j r t : D) :=
  (((start B shift j).updateCol 4 ((1 : M K) r)).updateCol 5 ((1 : M K) t))

private def target (j : D) : Perm D := Equiv.addLeft (j+2)
private lemma pos4 (j : D) : target j 4 = j := by revert j; decide
private lemma pos5 (j : D) : target j 5 = j+1 := by revert j; decide
private lemma pos (j i : D) : target j i = shift i j := by revert j i; decide

private lemma term (B : D → M K) (h : Flag B) (j r t : D) (s : Perm D)
    (nz : ∏ i, fill B j r t (s i) i ≠ 0) :
    s 4 = r ∧ s 5 = t ∧ ∀ i, i ≠ 4 → i ≠ 5 → (s i).val ≤ (target j i).val := by
  have a (i : D) := prod_ne_zero_iff.mp nz i (mem_univ i)
  refine ⟨?_, ?_, fun i h4 h5 => ?_⟩
  · by_contra e
    exact a 4 (by simp [fill, Ne.symm e])
  · by_contra e
    exact a 5 (by simp [fill, Ne.symm e])
  · rw [pos]
    apply (h i h4 h5 _).2
    simpa [fill,h4,h5,start,ThreeMarks.col] using a i

theorem flag_support (B : D → M K) (h : Flag B) :
    CycleSupport (forms (start B shift) 4 5) := by
  constructor
  · intro j
    simp only [forms,of_apply] at *
    change (fill B j j (j+1)).det ≠ 0
    rw [det_apply', sum_eq_single (target j)]
    · refine mul_ne_zero (sign_ne _) (prod_ne_zero_iff.mpr fun i _ => ?_)
      by_cases h4 : i = 4
      · simp [h4,fill,pos4]
      by_cases h5 : i = 5
      · simp [h5,fill,pos5]
      simpa [fill,h4,h5,pos,start,ThreeMarks.col] using (h i h4 h5 (shift i j)).1
    · intro s _ ns
      by_contra bad
      obtain ⟨e,f,g⟩ := term B h j j (j+1) s (right_ne_zero_of_mul bad)
      have fix := ((balance s _ g).2 (by rw [pos4,pos5,e,f])).1
      apply ns
      ext i : 1
      by_cases h4 : i = 4
      · rw [h4,pos4,e]
      by_cases h5 : i = 5
      · rw [h5,pos5,f]
      exact fix i h4 h5
    · simp
  · intro j r t hn
    simp only [forms,of_apply] at *
    change (fill B j r t).det ≠ 0 at hn
    rw [det_apply'] at hn
    obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨e,f,g⟩ := term B h j r t s (right_ne_zero_of_mul hs)
    have u := balance s _ g
    rw [pos4,pos5,e,f] at u
    exact ⟨u.1, fun eq => (u.2 eq).2⟩

end LastPair
