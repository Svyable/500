/- Eight candidates. Each ballot lists two distinct leaders.
   A triple touches 36 of the 56 possible ordered ballot types.
   Counting dually, each ballot touches exactly 36 triples. -/
import Init
namespace TopTwoExposure
abbrev Candidate := Fin 8
abbrev Team := Candidate × Candidate × Candidate
abbrev Ballot := Candidate × Candidate

def teams : List Team := [
  (0,1,2),
  (0,1,3),
  (0,1,4),
  (0,1,5),
  (0,1,6),
  (0,1,7),
  (0,2,3),
  (0,2,4),
  (0,2,5),
  (0,2,6),
  (0,2,7),
  (0,3,4),
  (0,3,5),
  (0,3,6),
  (0,3,7),
  (0,4,5),
  (0,4,6),
  (0,4,7),
  (0,5,6),
  (0,5,7),
  (0,6,7),
  (1,2,3),
  (1,2,4),
  (1,2,5),
  (1,2,6),
  (1,2,7),
  (1,3,4),
  (1,3,5),
  (1,3,6),
  (1,3,7),
  (1,4,5),
  (1,4,6),
  (1,4,7),
  (1,5,6),
  (1,5,7),
  (1,6,7),
  (2,3,4),
  (2,3,5),
  (2,3,6),
  (2,3,7),
  (2,4,5),
  (2,4,6),
  (2,4,7),
  (2,5,6),
  (2,5,7),
  (2,6,7),
  (3,4,5),
  (3,4,6),
  (3,4,7),
  (3,5,6),
  (3,5,7),
  (3,6,7),
  (4,5,6),
  (4,5,7),
  (4,6,7),
  (5,6,7)]

def has (s : Team) (x : Candidate) : Bool := x == s.1 || x == s.2.1 || x == s.2.2
def touch (s : Team) (v : Ballot) : Nat := if has s v.1 || has s v.2 then 1 else 0
def loss (s : Team) (c : Candidate) (v : Ballot) : Nat :=
  if v.1 == c && has s v.2 then 1 else 0
def win (s : Team) (c : Candidate) (v : Ballot) : Nat :=
  if has s v.1 || (has s v.2 && v.1 != c) then 1 else 0

def sumOn {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + sumOn f xs

set_option maxHeartbeats 3000000 in
theorem exposure : ∀ x y : Candidate, x ≠ y →
    sumOn (fun s => touch s (x,y)) teams = 36 := by decide +kernel

theorem distinct : ∀ s ∈ teams, s.1 < s.2.1 ∧ s.2.1 < s.2.2 := by decide +kernel

theorem split (s : Team) (c : Candidate) (v : Ballot) (h : has s c = false) :
    win s c v + loss s c v = touch s v := by
  by_cases e : v.1 = c
  · simp [win, loss, touch, e, h]
  · simp [win, loss, touch, e]

theorem plus {α : Type} (f g : α → Nat) (l : List α) :
    sumOn (fun x => f x + g x) l = sumOn f l + sumOn g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumOn, ih]; omega

theorem total (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    sumOn (fun s => sumOn (touch s) p) teams = 36*p.length := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    simp only [sumOn, List.length_cons]
    rw [plus (fun s => touch s v) (fun s => sumOn (touch s) p),
      exposure v.1 v.2 (valid v (by simp)), ih (fun w hw => valid w (by simp [hw]))]
    omega

theorem pick (l : List Team) (f g : Team → Nat) (n : Nat)
    (hne : l ≠ []) (h : n*l.length + 19*sumOn g l ≤ 19*sumOn f l) :
    ∃ s ∈ l, n + 19*g s ≤ 19*f s := by
  induction l with
  | nil => contradiction
  | cons s l ih =>
    simp only [List.length_cons,Nat.mul_succ,sumOn] at h
    by_cases e : n + 19*g s ≤ 19*f s
    · exact ⟨s,by simp,e⟩
    by_cases z : l = []
    · subst l; simp only [List.length_nil, sumOn,Nat.mul_zero] at h; omega
    obtain ⟨t,ht,hb⟩ := ih z (by omega)
    exact ⟨t,by simp [ht],hb⟩

/-- Allows all 56 directed weights and arbitrary cross-block reports. -/
theorem guarantee (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (g : Team → Nat)
    (cover : ∀ s ∈ teams, ∀ c, has s c = false → sumOn (loss s c) p ≤ g s)
    (budget : 19*sumOn g teams ≤ 124*p.length) :
    ∃ s ∈ teams, ∀ c, has s c = false → 10*p.length ≤ 19*sumOn (win s c) p := by
  have h : 10*p.length*teams.length + 19*sumOn g teams ≤
      19*sumOn (fun s => sumOn (touch s) p) teams := by
    rw [total p valid, show teams.length = 56 from rfl]
    omega
  obtain ⟨s,hs,hb⟩ := pick teams _ g _ (by decide) h
  refine ⟨s,hs,?_⟩
  intro c hc
  have z := plus (win s c) (loss s c) p
  rw [show (fun v => win s c v + loss s c v) = touch s from
    funext (fun v => split s c v hc)] at z
  have := cover s hs c hc
  omega
end TopTwoExposure
#print axioms TopTwoExposure.guarantee
