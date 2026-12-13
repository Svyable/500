module

public import Escape
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

/-!
# Two consecutive odd steps by changing the auxiliary scale

The two words [4,4] and [3,1,2,1] have trace 18 and determinant 1.
Synchronized powers give the identities needed to fold at scale two
and immediately fold the result at scale four.
-/
namespace ProofAtlas500.Asymmetric
open ProofAtlas500.Zaremba

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Repeat the whole word n times. -/
def repeatWord (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => w ++ repeatWord w n

private def PowerData (n u v : ℕ) : Prop :=
  Nat.fib (6*n+10) = 55*u+932*v ∧ Nat.fib (6*n+11) = 89*u+1508*v ∧
  (∀ x y, act (repeatWord [4,4] n) (x,y) =
    ((u+16*v)*x+4*v*y,4*v*x+u*y)) ∧
  (∀ x y, act (repeatWord [3,1,2,1] n) (x,y) =
    ((u+14*v)*x+11*v*y,4*v*x+(u+2*v)*y))

private theorem powers (n : ℕ) : ∃ u v : ℕ, PowerData n u v := by
  induction n with
  | zero =>
    refine ⟨1,0,by decide,by decide,?_,?_⟩ <;> intro x y <;> simp [repeatWord,act]
  | succ n ih =>
    obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := ih
    refine ⟨u+16*v,u+17*v,?_,?_,?_,?_⟩
    · have h (a : ℕ) : Nat.fib (a+6) = 5*Nat.fib a + 8*Nat.fib (a+1) := by
        simp only [show a+6=a+4+2 by omega, Nat.fib_add_two]
        linarith [Nat.fib_add_two (n := a),Nat.fib_add_two (n := a+1),
          Nat.fib_add_two (n := a+2),Nat.fib_add_two (n := a+3)]
      rw [show 6*(n+1)+10 = 6*n+10+6 by omega,h,h₁,show 6*n+10+1 = 6*n+11 by omega,h₂]
      ring
    · have h (a : ℕ) : Nat.fib (a+7) = 8*Nat.fib a + 13*Nat.fib (a+1) := by
        linarith [Nat.fib_add_two (n := a),Nat.fib_add_two (n := a+1),
          Nat.fib_add_two (n := a+2),Nat.fib_add_two (n := a+3),
          Nat.fib_add_two (n := a+4),Nat.fib_add_two (n := a+5)]
      rw [show 6*(n+1)+11 = 6*n+10+7 by omega,h,h₁,show 6*n+10+1 = 6*n+11 by omega,h₂]
      ring
    · intro x y
      rw [repeatWord,act_append,h₃]
      simp only [act,Prod.mk.injEq]
      constructor <;> ring
    · intro x y
      rw [repeatWord,act_append,h₄]
      simp only [act,Prod.mk.injEq]
      constructor <;> ring

/-- First input word of denominator F_(6n+10). -/
def primary (n : ℕ) := repeatWord [4,4] n ++ [4,4,3]

/-- Right-hand digits of the first join, of denominator twice the input. -/
def twice (n : ℕ) := [5] ++ repeatWord [4,4] n ++ [4,5]

/-- First extraction using central digit three. -/
def firstOdd (n : ℕ) := primary n ++ [3] ++ twice n

/-- Right-hand digits of the next join, of denominator four times the first output. -/
def fourfold (n : ℕ) := [1,1] ++ repeatWord [3,1,2,1] n ++
  [3,1,2,1,2,4,4,1,2,1] ++ repeatWord [3,1,2,1] n ++ [4,2]

/-- Second extraction using central digit one. -/
def secondOdd (n : ℕ) := firstOdd n ++ [1] ++ fourfold n

private theorem main_action {n u v : ℕ} (p : PowerData n u v) (x y : ℕ) :
    (act (firstOdd n) (x,y)).1 =
      7*(55*u+932*v)^2*x + (4042*u^2 + 137024*u*v + 1161280*v^2)*y := by
  have m : Entries [4,4,3,3,5] 965 182 228 43 := by constructor <;> rfl
  have e : Entries [4,5] 21 4 5 1 := by constructor <;> rfl
  have form : firstOdd n = repeatWord [4,4] n ++
      ([4,4,3,3,5] ++ (repeatWord [4,4] n ++ [4,5])) := by
    simp [firstOdd,primary,twice,List.append_assoc]
  rw [form,act_append,act_append,act_append,e.apply,p.2.2.1,m.apply,p.2.2.1]
  ring

theorem first_identity (n : ℕ) :
    den (primary n) = Nat.fib (6*n+10) ∧ den (twice n) = 2*den (primary n) ∧
    den (firstOdd n) = 7*den (primary n)^2 := by
  obtain ⟨u,v,h⟩ := powers n
  have prim : den (primary n) = 55*u+932*v := by
    have e : Entries [4,4,3] 55 17 13 4 := by constructor <;> rfl
    rw [den,primary,act_append,e.1,h.2.2.1]
    ring
  refine ⟨prim.trans h.1.symm,?_,?_⟩
  · have e : Entries [4,5] 21 4 5 1 := by constructor <;> rfl
    rw [prim,den,twice,act_append,e.1,act_append,h.2.2.1]
    simp only [act]
    ring
  · rw [prim,den,main_action h]
    ring

private theorem aux_action {n u v : ℕ} (h : PowerData n u v) :
    act (fourfold n) (1,0) = (4*(7*(55*u+932*v)^2),
      47357*u^2 + 1604824*u*v + 13595984*v^2) := by
  have e : Entries [4,2] 9 4 2 1 := by constructor <;> rfl
  have m : Entries [3,1,2,1,2,4,4,1,2,1] 3565 2629 956 705 := by constructor <;> rfl
  have f : Entries [1,1] 2 1 1 1 := by constructor <;> rfl
  rw [fourfold,act_append,e.1,act_append,h.2.2.2,act_append,m.apply,act_append,
    h.2.2.2,f.apply,Prod.mk.injEq]
  constructor <;> ring

theorem second_identity (n : ℕ) :
    den (fourfold n) = 4*den (firstOdd n) ∧
    den (secondOdd n) = 7*den (firstOdd n)^2 := by
  obtain ⟨u,v,h⟩ := powers n
  have pre : den (firstOdd n) = 7*(55*u+932*v)^2 := by
    rw [den,main_action h]; ring
  rw [pre]
  constructor
  · rw [den,aux_action h]
  · rw [den,secondOdd,act_append,aux_action h,act_append]
    simp only [act]
    rw [main_action h]
    ring


private theorem valid_append {u v : List ℕ} (hu : Valid 5 u) (hv : Valid 5 v) :
    Valid 5 (u ++ v) :=
  fun d hd => (List.mem_append.mp hd).elim (hu d) (hv d)

private theorem valid_repeat {w : List ℕ} (h : Valid 5 w) (n : ℕ) :
    Valid 5 (repeatWord w n) := by
  induction n with
  | zero => exact (by decide : Valid 5 [])
  | succ _ ih => exact valid_append h ih

private theorem valid_first (n : ℕ) : Valid 5 (firstOdd n) := by
  have h := valid_repeat (by decide : Valid 5 [4,4]) n
  exact valid_append (valid_append (valid_append h (by decide)) (by decide))
    (valid_append (valid_append (by decide) h) (by decide))

private theorem valid_second (n : ℕ) : Valid 5 (secondOdd n) := by
  have h := valid_repeat (by decide : Valid 5 [3,1,2,1]) n
  exact valid_append (valid_append (valid_first n) (by decide))
    (valid_append (valid_append (valid_append (valid_append (by decide) h)
      (by decide)) h) (by decide))

/-- Both joins give canonical words of bound five, with no exceptional indices. -/
theorem double_seven (n : ℕ) :
    Bound (7*(Nat.fib (6*n+10))^2) 5 ∧ Stable 5 (343*(Nat.fib (6*n+10))^4) := by
  obtain ⟨h₁,_,h₂⟩ := first_identity n
  have h₃ := (second_identity n).2
  rw [h₁] at h₂
  rw [h₂,show 7*(7*(Nat.fib (6*n+10))^2)^2=343*(Nat.fib (6*n+10))^4 by ring] at h₃
  constructor
  · have f : ∃ u, firstOdd n = u ++ [5] := by
      refine ⟨(primary n ++ [3]) ++ ([5] ++ repeatWord [4,4] n ++ [4]),?_⟩
      simp [firstOdd,twice,List.append_assoc]
    obtain ⟨u,eq⟩ := f
    have hv := valid_first n
    rw [eq] at hv h₂
    exact fromWord (fun _ hd => hv _ (List.mem_append_left _ hd))
      (by decide : 2 ≤ 5) le_rfl h₂
  · have hd : ∃ u, primary n = 4 :: u := by
      cases n <;> simp [primary,repeatWord]
    obtain ⟨u,hu⟩ := hd
    let v := repeatWord [3,1,2,1] n
    let w := u ++ [3] ++ twice n ++ [1,1,1] ++ v ++ [3,1,2,1,2,4,4,1,2,1] ++ v ++ [4]
    have eq : secondOdd n = (4 :: w) ++ [2] := by
      simp [secondOdd,firstOdd,fourfold,hu,w,v,List.append_assoc]
    have hv := valid_second n
    rw [eq] at hv h₃
    exact ⟨4,2,w,by decide,by decide,le_rfl,by decide,fun _ hd =>
      hv _ (List.mem_append_left _ (List.mem_cons_of_mem _ hd)),h₃⟩

/-- The second output can be used as a seed with arbitrary low columns of
twos and threes, including the empty continuation. -/
theorem switch_family (n j a b : ℕ) (ha : a < 2^j) (hb : b < 2^j) :
    Bound (2^a*3^b*(343*(Nat.fib (6*n+10))^4)^(2^j)) 5 := by
  let q := 343*(Nat.fib (6*n+10))^4
  have h : Stable 5 (2^a*3^b*q^(2^j)) := by
    induction j generalizing a b with
    | zero =>
      simp only [pow_zero] at ha hb
      simpa [show a=0 by omega,show b=0 by omega,q] using (double_seven n).2
    | succ j ih =>
      rw [pow_succ] at ha hb
      have h := ih (a/2) (b/2) (by omega) (by omega)
      have lo : 1 ≤ 2^(a%2)*3^(b%2) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      have hi : 2^(a%2)*3^(b%2) ≤ 5+1 := by
        rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with x|x <;>
          rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with y|y <;> rw [x,y] <;> decide
      have e (x y : ℕ) : x^(y%2)*(x^(y/2))^2 = x^y := by
        rw [← pow_mul,← pow_add,Nat.mul_comm (y/2) 2,Nat.mod_add_div]
      rw [pow_succ,pow_mul,← e 2 a,← e 3 b]
      convert h.fold lo hi using 1
      ring
  exact h.bound

end ProofAtlas500.Asymmetric
