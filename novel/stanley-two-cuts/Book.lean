import Tower
namespace PathTwins.Book
open Tree

/- Evaluate the branch polynomial at z = 1 and its z-derivative at 1,
with the closed component of order i carrying weight i. -/
structure Jet where
  a : Int
  b : Int

def q (x y : Jet) := x.a*y.a + x.a*y.b + x.b*y.a
def join (t : Int) (x y : Jet) : Jet := ⟨x.a*y.a + t*q x y, q x y⟩
def det (x y : Jet) := x.a*y.b - x.b*y.a
def purePair (t : Int) (x y : Jet) := join t (join t x x) (join t y y)
def mixedPair (t : Int) (x y : Jet) := join t (join t x y) (join t y x)

set_option maxHeartbeats 2000000
theorem minor (x y : Jet) :
    q x x * q y y - q x y * q y x = -(det x y * det x y) := by
  simp only [q, det, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem linear (x y : Jet) :
    x.a*x.a*q y y + q x x*(y.a*y.a) = x.a*y.a*q y x + q x y*(y.a*x.a) := by
  simp only [q, Int.mul_add, Int.add_mul]
  ac_rfl

def H (t : Int) (x y : Jet) := x.a*y.a + t*q x y

theorem square (t : Int) (x y : Jet) :
    H t x x * H t y y - H t x y * H t y x = t*t * (-(det x y * det x y)) := by
  rw [← minor]
  have l := congrArg (fun w : Int => t*w) (linear x y)
  unfold H
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm] at l ⊢
  omega

theorem shifted (t : Int) (x y : Jet) :
    (join t x y).a + (join t x y).b = H (t+1) x y := by
  simp only [join, H, Int.add_mul, Int.one_mul, Int.add_assoc]

theorem factor (u v : Jet) :
    q u v = (u.a+u.b)*(v.a+v.b) - u.b*v.b := by
  simp only [q, Int.mul_add, Int.add_mul]
  omega

theorem nextCut (t : Int) (x y : Jet) :
    (purePair t x y).b - (mixedPair t x y).b =
    (t*(t+2)) * (-(det x y * det x y)) := by
  change q (join t x x) (join t y y) - q (join t x y) (join t y x) = _
  rw [factor, factor, shifted, shifted, shifted, shifted]
  have e := square (t+1) x y
  have m := minor x y
  change H (t+1) x x * H (t+1) y y - q x x * q y y -
    (H (t+1) x y * H (t+1) y x - q x y * q y x) = _
  have w : (t+1)*(t+1) = t*(t+2)+1 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    omega
  rw [w, Int.add_mul, Int.one_mul] at e
  omega

theorem openGap (t : Int) (x y : Jet) :
    (purePair t x y).a - (mixedPair t x y).a =
    t*t * (-(det x y * det x y)) +
    t*((purePair t x y).b - (mixedPair t x y).b) := by
  rw [← square, Int.mul_sub]
  change H t x x * H t y y + t*(purePair t x y).b -
    (H t x y * H t y x + t*(mixedPair t x y).b) = _
  omega

#print axioms nextCut
#print axioms openGap

def jet (t : Int) : Tree → Jet
  | empty => ⟨1,0⟩
  | node l r => join t (jet t l) (jet t r)

def gap (t : Int) (n : Nat) :=
  det (jet t (tower n false)) (jet t (tower n true))

theorem towerStep (t : Int) (n : Nat) :
    let x := jet t (tower (n+1) false)
    let y := jet t (tower (n+1) true)
    x.b - y.b = t*(t+2) * (-(gap t n * gap t n)) ∧
    x.a - y.a = t*t * (-(gap t n * gap t n)) + t*(x.b-y.b) :=
  ⟨nextCut t (jet t (tower n false)) (jet t (tower n true)),
   openGap t (jet t (tower n false)) (jet t (tower n true))⟩

#print axioms towerStep

end PathTwins.Book
