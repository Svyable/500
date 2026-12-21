import Std

namespace CycleGap
set_option maxHeartbeats 4000000

/-- Part sizes in cyclic order. The parameter d is a degree cap. -/
def Fits (d a b c f g : Int) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < f ∧ 0 < g ∧
  g+b ≤ d ∧ a+c ≤ d ∧ b+f ≤ d ∧ c+g ≤ d ∧ f+a ≤ d

def edges (a b c f g : Int) := a*b+b*c+c*f+f*g+g*a
def top (d r : Int) := 5*(d*d)-2*(d*r)+r*r

private theorem deficit (d a b c f g u v w x y s : Int)
    (hu : u = d-(g+b)) (hv : v = d-(a+c)) (hw : w = d-(b+f))
    (hx : x = d-(c+g)) (hy : y = d-(f+a)) (hs : s = u+v+w+x+y) :
    4 * edges a b c f g = top d s - 4 * (u*w+v*x+w*y+x*u+y*v) := by
  subst s u v w x y
  unfold edges top
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_comm]
  omega

private theorem gap (d r s a b c f g u v w x y : Int)
    (hd : 5 ≤ d) (hr : r = 0 ∨ r = 1) (par : (d-r)%2 = 0)
    (h : Fits d a b c f g)
    (hu : u = d-(g+b)) (hv : v = d-(a+c)) (hw : w = d-(b+f))
    (hx : x = d-(c+g)) (hy : y = d-(f+a)) (hs : s = u+v+w+x+y)
    (low : 4 * edges a b c f g ≠ top d r) :
    4 * edges a b c f g ≤ top d (r+2) := by
  unfold Fits at h
  have idn := deficit d a b c f g u v w x y s hu hv hw hx hy hs
  have h1 : 0 ≤ u := by omega
  have h2 : 0 ≤ v := by omega
  have h3 : 0 ≤ w := by omega
  have h4 : 0 ≤ x := by omega
  have h5 : 0 ≤ y := by omega
  have big : r+2 ≤ s := by
    apply Classical.byContradiction
    intro he
    have eq : s = r := by omega
    have zero : ∀ i j : Int, 0 ≤ i → 0 ≤ j → i+j ≤ 1 → i*j = 0 := by
      intro i j hi hj hij
      rcases (show i = 0 ∨ j = 0 by omega) with hi' | hj'
      · rw [hi', Int.zero_mul]
      · rw [hj', Int.mul_zero]
    rw [zero u w h1 h3 (by omega), zero v x h2 h4 (by omega),
        zero w y h3 h5 (by omega), zero x u h4 h1 (by omega),
        zero y v h5 h2 (by omega), eq] at idn
    omega
  have hp : 0 ≤ u*w+v*x+w*y+x*u+y*v :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
      (Int.mul_nonneg h1 h3) (Int.mul_nonneg h2 h4)) (Int.mul_nonneg h3 h5))
      (Int.mul_nonneg h4 h1)) (Int.mul_nonneg h5 h2)
  by_cases small : s ≤ d
  · have m := Int.mul_nonneg (show 0 ≤ s-(r+2) by omega)
        (show 0 ≤ (d+d)-s-(r+2) by omega)
    have bound : top d s ≤ top d (r+2) := by
      generalize r+2 = t at m ⊢
      unfold top
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul] at m
      simp only [Int.mul_comm] at m ⊢
      omega
    omega
  · have sum : 2 * edges a b c f g ≤ d*(a+b+c+f+g) := by
      have z := Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
        (Int.mul_nonneg (show 0 ≤ a by omega) h1)
        (Int.mul_nonneg (show 0 ≤ b by omega) h2))
        (Int.mul_nonneg (show 0 ≤ c by omega) h3))
        (Int.mul_nonneg (show 0 ≤ f by omega) h4))
        (Int.mul_nonneg (show 0 ≤ g by omega) h5)
      rw [hu,hv,hw,hx,hy] at z
      unfold edges
      simp only [Int.mul_sub, Int.mul_add] at z ⊢
      simp only [Int.mul_comm] at z ⊢
      omega
    have m := Int.mul_le_mul_of_nonneg_left
      (show a+b+c+f+g ≤ d+d by omega) (show 0 ≤ d by omega)
    rw [Int.mul_add d d d] at m
    have sq := Int.mul_nonneg (show 0 ≤ d-(r+2) by omega) (show 0 ≤ d-(r+2) by omega)
    have bound : 4*(d*d) ≤ top d (r+2) := by
      generalize r+2 = t at sq ⊢
      unfold top
      simp only [Int.mul_sub, Int.sub_mul] at sq
      simp only [Int.mul_comm] at sq ⊢
      omega
    omega

theorem second (d r : Int) (hd : 5 ≤ d) (hr : r = 0 ∨ r = 1) (par : (d-r)%2 = 0) :
    ∀ a b c f g, Fits d a b c f g → 4 * edges a b c f g ≠ top d r →
    4 * edges a b c f g ≤ top d (r+2) := by
  intro a b c f g h low
  exact gap d r _ a b c f g _ _ _ _ _ hd hr par h rfl rfl rfl rfl rfl rfl low

theorem realize (d t : Int) (ht : 0 ≤ t) (hd : t+2 ≤ d) (par : (d-t)%2 = 0) :
    ∃ a b c f g, Fits d a b c f g ∧ a+c = d ∧ 4 * edges a b c f g = top d t := by
  let a := (d-t)/2
  let c := a+t
  refine ⟨a,a,c,c,a,?_,?_,?_⟩
  · unfold Fits
    dsimp [c,a]
    omega
  · dsimp [c,a]
    omega
  · have z := deficit d a a c c a t 0 0 0 0 t (by dsimp [a]; omega)
      (by dsimp [c,a]; omega) (by dsimp [c,a]; omega) (by dsimp [c,a]; omega)
      (by dsimp [c,a]; omega) (by omega)
    simpa using z

/-- Largest and second largest, in units of four times the edge count. -/
theorem sharp (d r : Int) (hd : 5 ≤ d) (hr : r = 0 ∨ r = 1) (par : (d-r)%2 = 0) :
    top d (r+2) < top d r ∧
    (∃ a b c f g, Fits d a b c f g ∧ a+c = d ∧ 4 * edges a b c f g = top d r) ∧
    (∃ a b c f g, Fits d a b c f g ∧ a+c = d ∧ 4 * edges a b c f g = top d (r+2)) ∧
    ∀ a b c f g, Fits d a b c f g →
      4 * edges a b c f g = top d r ∨ 4 * edges a b c f g ≤ top d (r+2) := by
  refine ⟨?_, realize d r (by omega) (by omega) par,
    realize d (r+2) (by omega) (by omega) (by omega), ?_⟩
  · unfold top
    simp only [Int.mul_add, Int.add_mul]
    omega
  · intro a b c f g h
    by_cases e : 4 * edges a b c f g = top d r
    · exact Or.inl e
    · exact Or.inr (second d r hd hr par a b c f g h e)

#print axioms sharp
#print axioms second
#print axioms realize
end CycleGap
