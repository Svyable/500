import Tail
namespace Kleitman
/- A conditional step for the triple-only witness case.
   G and M count triples and missing fours without scaling.
   The explicit combinatorial inputs are a triple bound, a first cover,
   and (only where needed) the small matching bound or a second cover. -/
def Region (s l : Int) :=
  (l=2 ∧ 9≤s) ∨ (l=3 ∧ 9≤s) ∨ (l=4 ∧ 10≤s)

def Second (s l G M : Int) : Prop :=
  let n := 4*s-l
  let h := if s = 14 then 12 else 9
  let r := s-l
  let m := 4*r-h
  6*G ≤ U n (l+h/3-1) ∨
    ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ B (n-3*l-1) + 6*(a+b) ≤ 6*M ∧
      (h*B m)*(3*h*(h-1)*m*(m-1)) ≤
        6*a*(2*r-h)*(3*h*(h-1)*m*(m-1)) + 12*b*(h-r)*(h*B m)

theorem ratio (A B X Y a b gap : Int) (hA : 0<A) (hB : 0<B)
    (ha : 0≤a) (hb : 0≤b) (g1 : gap*X < A) (g2 : gap*Y < B)
    (cover : A*B ≤ 6*a*X*B + 6*b*Y*A) : gap < 6*(a+b) := by
  have pos := Int.mul_pos hA hB
  by_cases h : gap ≤ 0
  · have : 0 < a ∨ 0 < b := by
      by_cases t : a=0 ∧ b=0
      · simp [t.1,t.2] at cover
        omega
      omega
    omega
  have q : 0 < gap := by omega
  have step := Int.mul_le_mul_of_nonneg_left cover (Int.le_of_lt q)
  have aa := Int.mul_nonneg ha (Int.le_of_lt (Int.mul_pos (Int.sub_pos.mpr g1) hB))
  have bb := Int.mul_nonneg hb (Int.le_of_lt (Int.mul_pos (Int.sub_pos.mpr g2) hA))
  have nz : 0 < a ∨ 0 < b := by
    by_cases t : a=0 ∧ b=0
    · simp [t.1,t.2] at cover
      omega
    omega
  apply Classical.byContradiction
  intro bad
  have cc := Int.mul_nonneg (show 0 ≤ gap-6*(a+b) by omega) (Int.le_of_lt pos)
  rcases nz with h|h
  · have dd := Int.mul_pos h (Int.mul_pos (Int.sub_pos.mpr g1) hB)
    grind
  · have dd := Int.mul_pos h (Int.mul_pos (Int.sub_pos.mpr g2) hA)
    grind

theorem witness (s l G M : Int) (hr : Region s l)
    (emc : 6*G ≤ U (4*s-l) (s-1))
    (first : B (4*s-l-3*l-1) ≤ 6*M)
    (extra : ((l=3 ∧ s<12) ∨ (l=4 ∧ s<15)) → Second s l G M) :
    6*(G-M) < T (4*s-l) l := by
  have easy (h : Long s l) : 6*(G-M) < T (4*s-l) l := by
    simp only [Long] at h
    omega
  by_cases h : (l=3 ∧ s<12) ∨ (l=4 ∧ s<15)
  · rcases (margins s l hr).2 with e|e
    · exact easy e
    specialize extra h
    let H : Int := if s=14 then 12 else 9
    let r := s-l
    let m := 4*r-H
    let n := 4*s-l
    let A := H*B m
    let D := 3*H*(H-1)*m*(m-1)
    let gap := U n (s-1) - (T n l + B (n-3*l-1))
    have hH : 9≤H ∧ H≤12 := by unfold H; split <;> omega
    have hm : 12≤m := by unfold Region at hr; omega
    have hA : 0 < A :=
      Int.mul_pos (by omega) (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega))
    have hD : 0 < D :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    obtain ⟨_,_,weak,g1,g2⟩ := e
    rcases extra with low|⟨a,b,ha,hb,ab,cov⟩
    · omega
    have y : gap*(2*(H-r)) < D := by
      rcases g2 with eq|eq
      · change H=r at eq
        simpa [eq] using hD
      · rw [← Int.mul_assoc,Int.mul_comm gap 2]; exact eq
    have z := ratio A D (2*r-H) (2*(H-r)) a b gap hA hD ha hb g1 y
      (by change A*D ≤ 6*a*(2*r-H)*D + 12*b*(H-r)*A at cov; grind)
    unfold gap n at z
    omega
  · apply easy
    rcases hr with ⟨rfl,hs⟩|⟨rfl,hs⟩|⟨rfl,hs⟩
    · simpa using (line2 (s-9) (by omega)).2
    · simpa using (line3 (s-12) (by omega)).2
    · simpa using (line4 (s-15) (by omega)).2

/-- Short witnesses. p counts singletons and pairs together. -/
theorem short_witness (s l G M p : Int) (hr : Region s l)
    (emc : 6*G ≤ U (4*s-l) (s-1))
    (cap : 6*p ≤ 3*(4*s-l)*(4*s-l+1))
    (cover : if l=4 then
      (p ≤ 4*s-l ∧ B (4*s-l-9) ≤ 6*M) ∨ B (4*s-l-5) ≤ 6*M
      else B (4*s-l-3*l+3) ≤ 6*M) :
    6*(G+p-M) < T (4*s-l) l := by
  have a := (margins s l hr).1
  simp only [Main] at a
  by_cases h : l=4
  · rw [ite_eq_left h] at cover
    rw [ite_eq_left h] at a
    rcases cover with h|h <;> omega
  · rw [ite_eq_right h] at cover
    rw [ite_eq_right h] at a
    omega

#print axioms witness
#print axioms short_witness
end Kleitman
