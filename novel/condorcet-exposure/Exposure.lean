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

-- Fix a distinguished triple A. No restriction on the two reported leaders.
def inside (x : Candidate) : Bool := x.val < 3

def weight (s : Team) : Nat :=
  if !inside s.1 || inside s.2.2 then 0 else if inside s.2.1 then 11 else 4

def secure (s : Team) (v : Ballot) : Nat :=
  if inside v.1 then (if has s v.1 then 1 else 0) else touch s v

def back (v : Ballot) : Nat := if !inside v.1 && inside v.2 then 1 else 0

set_option maxHeartbeats 6000000 in
theorem mixed_count : ∀ x y : Candidate, x ≠ y →
    sumOn (fun s => weight s * secure s (x,y)) teams = 150 + 43*back (x,y) :=
  by decide +kernel

theorem mixed_total (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    sumOn (fun s => weight s * sumOn (secure s) p) teams =
      150*p.length + 43*sumOn back p := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    simp only [sumOn,List.length_cons,Nat.mul_add]
    rw [plus (fun s => weight s * secure s v) (fun s => weight s * sumOn (secure s) p),
      mixed_count v.1 v.2 (valid v (by simp)), ih (fun w hw => valid w (by simp [hw]))]
    rw [show back (v.1,v.2) = back v from rfl]
    omega

private theorem weighted_pick (l : List Team) (f : Team → Nat) (t : Nat)
    (hp : 0 < sumOn weight l)
    (h : t * sumOn weight l ≤ 285 * sumOn (fun s => weight s * f s) l) :
    ∃ s ∈ l, 0 < weight s ∧ t ≤ 285*f s := by
  induction l with
  | nil => contradiction
  | cons s l ih =>
    simp only [sumOn,Nat.mul_add] at hp h
    by_cases hw : weight s = 0
    · simp only [hw,Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at hp h
      obtain ⟨r,hr,e⟩ := ih hp h
      exact ⟨r,by simp [hr],e⟩
    by_cases e : t ≤ 285*f s
    · exact ⟨s,by simp,by omega,e⟩
    have u := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge e) (Nat.pos_of_ne_zero hw)
    rw [Nat.mul_assoc,Nat.mul_comm (f s)] at u
    have q : 0 < sumOn weight l := by
      apply Nat.pos_of_ne_zero
      intro hq
      have zero : ∀ a : List Team, sumOn weight a = 0 →
          sumOn (fun r => weight r * f r) a = 0 := by
        intro a
        induction a with
        | nil => exact fun _ => rfl
        | cons r a ha =>
          simp only [sumOn]
          intro z
          rw [show weight r = 0 by omega, Nat.zero_mul,ha (by omega)]
      rw [zero l hq,hq,Nat.mul_zero,Nat.mul_zero] at h
      omega
    obtain ⟨r,hr,z⟩ := ih q (by omega)
    exact ⟨r,by simp [hr],z⟩

theorem secure_le (s : Team) (c : Candidate) (hc : inside c = true) (p : List Ballot) :
    sumOn (secure s) p ≤ sumOn (win s c) p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons v p ih =>
    apply Nat.add_le_add _ ih
    unfold secure win touch
    by_cases e : v.1 = c
    · simp [e,hc]
    by_cases b : inside v.1 = true
    · cases has s v.1 <;> simp [b]
    · simp [b,e]

/-- A single mixed triple beats all A-challengers
with an explicit bonus for ballots going from B to A. -/
theorem mixed (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, inside c = true →
      150*p.length + 43*sumOn back p ≤ 285*sumOn (win s c) p := by
  have z : sumOn weight teams = 285 := by decide +kernel
  obtain ⟨s,hs,hw,h⟩ := weighted_pick teams (fun s => sumOn (secure s) p)
    (150*p.length + 43*sumOn back p) (by rw [z]; decide)
    (by rw [mixed_total p valid,z,Nat.mul_comm]; exact Nat.le_refl _)
  exact ⟨s,hs,hw,fun c hc => Nat.le_trans h (Nat.mul_le_mul_left _ (secure_le s c hc p))⟩


private theorem mono_sum (l : List Team) (f g : Team → Nat)
    (h : ∀ s, f s ≤ g s) : sumOn f l ≤ sumOn g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons s l ih => exact Nat.add_le_add (h s) ih

/-- A B-challenger may cause a shortfall relative to the secure count.
    Charge only that excess, and pool it across the mixed committees. -/
theorem score_bound (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (g : Team → Nat)
    (cover : ∀ s ∈ teams, 0 < weight s → ∀ c, has s c = false → inside c = false →
        sumOn (secure s) p ≤ sumOn (win s c) p + g s)
    :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      150*p.length + 43*sumOn back p ≤
        285*sumOn (win s c) p + sumOn (fun r => weight r * g r) teams := by
  let f := fun s => sumOn (secure s) p - g s
  have z : sumOn weight teams = 285 := by decide +kernel
  have h := mono_sum teams (fun s => weight s * sumOn (secure s) p)
    (fun s => weight s * f s + weight s * g s) (by
      intro s
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by unfold f; omega))
  rw [mixed_total p valid,plus (fun s => weight s * f s) (fun s => weight s * g s)] at h
  obtain ⟨s,hs,hw,t⟩ := weighted_pick teams f
    (150*p.length + 43*sumOn back p - sumOn (fun r => weight r * g r) teams) (by rw [z]; decide)
    (by rw [z]; omega)
  refine ⟨s,hs,hw,?_⟩
  intro c hc
  unfold f at t
  cases e : inside c with
  | false => have := cover s hs hw c hc e; omega
  | true => have := secure_le s c e p; omega

theorem pooled (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (g : Team → Nat)
    (cover : ∀ s ∈ teams, 0 < weight s → ∀ c, has s c = false → inside c = false →
        sumOn (secure s) p ≤ sumOn (win s c) p + g s)
    (budget : sumOn (fun s => weight s * g s) teams ≤ 43*sumOn back p) :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      10*p.length ≤ 19*sumOn (win s c) p := by
  obtain ⟨s,hs,hw,h⟩ := score_bound p valid g cover
  exact ⟨s,hs,hw,fun c hc => by have := h c hc; omega⟩

def candidates : List Candidate := [0,1,2,3,4,5,6,7]

def gap (p : List Ballot) (s : Team) (c : Candidate) : Nat :=
  if has s c || inside c then 0 else sumOn (secure s) p - sumOn (win s c) p

def biggest (f : Candidate → Nat) : List Candidate → Nat
  | [] => 0
  | x::xs => max (f x) (biggest f xs)

private theorem below (f : Candidate → Nat) (c : Candidate)
    (l : List Candidate) (hc : c ∈ l) : f c ≤ biggest f l := by
  induction l with
  | nil => simp at hc
  | cons x l ih =>
    rw [biggest]
    rcases List.mem_cons.mp hc with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def charge (p : List Ballot) : Nat :=
  sumOn (fun s => weight s * biggest (gap p s) candidates) teams

/-- Explicit lower bound with no structural assumption on the profile. -/
theorem universal (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      150*p.length + 43*sumOn back p ≤ 285*sumOn (win s c) p + charge p := by
  apply score_bound p valid (fun s => biggest (gap p s) candidates)
  intro s _ _ c hc he
  have h := below (gap p s) c candidates ((show ∀ x : Candidate, x ∈ candidates by decide) c)
  have t : gap p s c = sumOn (secure s) p - sumOn (win s c) p := by simp [gap,hc,he]
  rw [t] at h
  omega

theorem rounded (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (h : 285*((10*p.length-1)/19) + charge p < 150*p.length + 43*sumOn back p) :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      10*p.length ≤ 19*sumOn (win s c) p := by
  obtain ⟨s,hs,hw,t⟩ := universal p valid
  exact ⟨s,hs,hw,fun c hc => by have := t c hc; omega⟩

def cycle : List Ballot := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0)]

set_option maxHeartbeats 8000000 in
theorem eight_cycle :
    charge cycle = 68 ∧ 43*sumOn back cycle < charge cycle ∧
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      10*cycle.length ≤ 19*sumOn (win s c) cycle := by
  have h : charge cycle = 68 := by decide +kernel
  refine ⟨h, by rw [h]; decide, rounded cycle (by decide) ?_⟩
  rw [h]
  decide


/-! Stability under arbitrary additional reports. Each layer has three
copies of the directed triangle and one report per unordered B-pair. -/
def layer : List Ballot :=
  [(0,1),(1,2),(2,0),(0,1),(1,2),(2,0),(0,1),(1,2),(2,0),
   (3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

def reverseVote (v : Ballot) : Ballot := (v.2,v.1)

def floorWin (s : Team) (c : Candidate) (v : Ballot) : Nat :=
  if inside v.1 then win s c v else min (win s c v) (win s c (reverseVote v))

inductive Orient : List Ballot → List Ballot → Prop
  | nil : Orient [] []
  | keep {v p q} : Orient p q → Orient (v::p) (v::q)
  | swap {v : Ballot} {p q} : inside v.1 = false → inside v.2 = false →
      Orient p q → Orient (v::p) (reverseVote v::q)

private theorem orient_bound {p q : List Ballot} (h : Orient p q)
    (s : Team) (c : Candidate) :
    sumOn (secure s) q = sumOn (secure s) p ∧
    sumOn (floorWin s c) p ≤ sumOn (win s c) q := by
  induction h with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | @keep v p q _ ih =>
    refine ⟨congrArg (Nat.add _) ih.1,Nat.add_le_add ?_ ih.2⟩
    unfold floorWin
    split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _
  | @swap v p q a b _ ih =>
    have e : secure s (reverseVote v) = secure s v := by
      simp [secure, reverseVote, touch, a, b, Bool.or_comm]
    simp only [sumOn, e, ih.1]
    refine ⟨True.intro,Nat.add_le_add ?_ ih.2⟩
    simpa only [floorWin,a,Bool.false_eq_true,ite_false] using
      (Nat.min_le_right (win s c v) (win s c (reverseVote v)))

set_option maxHeartbeats 8000000 in
private theorem unit_slack : ∀ s ∈ teams, 0 < weight s → ∀ c : Candidate,
    has s c = false → inside c = false →
    sumOn (secure s) layer + 1 ≤ sumOn (floorWin s c) layer := by decide +kernel

inductive Stack : Nat → List Ballot → Prop
  | nil : Stack 0 []
  | add {n : Nat} {p q} : Stack n p → Orient layer q → Stack (n+1) (q ++ p)

private theorem sum_append (f : Ballot → Nat) (p q : List Ballot) :
    sumOn f (p ++ q) = sumOn f p + sumOn f q := by
  induction p with
  | nil => simp [sumOn]
  | cons v p ih => simp [sumOn,ih,Nat.add_assoc]

private theorem secure_card (s : Team) (p : List Ballot) : sumOn (secure s) p ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons v p ih =>
    have h : secure s v ≤ 1 := by unfold secure touch; split <;> split <;> decide
    simp only [sumOn, List.length_cons]
    omega

/-- Every 19-ballot layer can pay for an arbitrary extra top-two ballot.
The ten B orientations are independent within and across layers. -/
theorem robust {n : Nat} {p : List Ballot} (base : Stack n p)
    (extra : List Ballot) (size : extra.length ≤ n)
    (valid : ∀ v ∈ p ++ extra, v.1 ≠ v.2) :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      10*(p ++ extra).length ≤ 19*sumOn (win s c) (p ++ extra) := by
  apply pooled (p ++ extra) valid (fun _ => 0)
  · intro s hs hw c hc hB
    have margin : ∀ {m : Nat} {l : List Ballot}, Stack m l →
        sumOn (secure s) l + m ≤ sumOn (win s c) l := by
      intro m l h
      induction h with
      | nil => exact Nat.le_refl _
      | add _ ho ih =>
        have z := orient_bound ho s c
        have t := unit_slack s hs hw c hc hB
        rw [sum_append,sum_append]
        omega
    have := margin base
    have := secure_card s extra
    rw [sum_append,sum_append]
    omega
  · change 0 ≤ _
    exact Nat.zero_le _


/-! If an outsider can erase more than the layer slack, give it a seat. -/
def leads (c : Candidate) (v : Ballot) : Nat := if v.1 = c then 1 else 0

def containing (c : Candidate) : List Team :=
  teams.filter (fun s => decide (0 < weight s) && has s c)

private theorem fifteen : ∀ c : Candidate, inside c = false →
    (containing c).length = 15 := by decide +kernel

-- A first choice in A has six seats. A ballot starting in B touches
-- at least six triples, and all fifteen if its first choice is c.
set_option maxHeartbeats 8000000 in
private theorem incidence : ∀ c : Candidate, inside c = false →
    ∀ x y : Candidate, x ≠ y →
      6 + 9*leads c (x,y) ≤ sumOn (fun s => secure s (x,y)) (containing c) :=
  by decide +kernel

private theorem conditioned_total (c : Candidate) (hc : inside c = false)
    (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    6*p.length + 9*sumOn (leads c) p ≤
      sumOn (fun s => sumOn (secure s) p) (containing c) := by
  induction p with
  | nil =>
    simp only [List.length_nil,sumOn,Nat.mul_zero,Nat.zero_add]
    exact Nat.zero_le _
  | cons v p ih =>
    have h := incidence c hc v.1 v.2 (valid v (by simp))
    rw [show (v.1,v.2) = v from rfl] at h
    have q := ih (fun w hw => valid w (by simp [hw]))
    simp only [sumOn,List.length_cons]
    rw [plus (fun s => secure s v) (fun s => sumOn (secure s) p)]
    omega

private theorem none_sum (l : List Team) : sumOn (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumOn,ih]

/-- Fix a B candidate leading at least 4/19 of all ballots. One of the
fifteen mixed triples containing it reaches 10/19 against all of A. -/
theorem give_seat (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (c : Candidate) (hc : inside c = false)
    (mass : 4*p.length ≤ 19*sumOn (leads c) p) :
    ∃ s ∈ teams, 0 < weight s ∧ has s c = true ∧
      10*p.length ≤ 19*sumOn (secure s) p := by
  have z := fifteen c hc
  have total' := conditioned_total c hc p valid
  obtain ⟨s,hs,ht⟩ := pick (containing c) (fun s => sumOn (secure s) p)
    (fun _ => 0) (10*p.length) (by intro e; rw [e] at z; contradiction)
    (by rw [none_sum,z]; omega)
  have h := List.mem_filter.mp hs
  have u : 0 < weight s ∧ has s c = true := by simpa using h.2
  exact ⟨s,h.1,u.1,u.2,by omega⟩

private theorem kept (s : Team) (c d : Candidate) (p : List Ballot) (h : has s c = true) :
    sumOn (leads c) p ≤ sumOn (win s d) p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons v p ih =>
    apply Nat.add_le_add _ ih
    by_cases e : v.1 = c
    · simp [leads, win, e, h]
    · simp [leads,e]

private theorem exposed (s : Team) (c : Candidate) (p : List Ballot) :
    sumOn (secure s) p ≤ sumOn (win s c) p + sumOn (leads c) p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons v p ih =>
    have h : secure s v ≤ win s c v + leads c v := by
      by_cases e : v.1 = c
      · have z : secure s v ≤ 1 := by unfold secure touch; split <;> split <;> decide
        rw [leads,ite_eq_left e]
        omega
      · by_cases b : inside v.1 = true
        · cases u : has s v.1 <;> simp [secure,win,leads,e,b,u]
        · simp [secure,touch,win,leads,e,b]
    simp only [sumOn]
    omega

/-- No layers or balance assumptions. The same team attains 10/19
against A and is within the specified allowance against B. -/
theorem allowance (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (n : Nat) (size : 5*p.length ≤ 19*n) :
    ∃ s ∈ teams, 0 < weight s ∧ 10*p.length ≤ 19*sumOn (secure s) p ∧
      ∀ d, inside d = false → 10*p.length ≤ 19*(sumOn (win s d) p + n) := by
  by_cases heavy : ∃ c, inside c = false ∧ n < sumOn (leads c) p
  · obtain ⟨c,hc,m⟩ := heavy
    obtain ⟨s,hs,hw,hc',t⟩ := give_seat p valid c hc (by omega)
    exact ⟨s,hs,hw,t,fun d _ => by have := kept s c d p hc'; omega⟩
  · have z : sumOn weight teams = 285 := by decide +kernel
    obtain ⟨s,hs,hw,t⟩ := weighted_pick teams (fun s => sumOn (secure s) p)
      (150*p.length + 43*sumOn back p) (by rw [z]; decide)
      (by rw [mixed_total p valid,z,Nat.mul_comm]; exact Nat.le_refl _)
    refine ⟨s,hs,hw,by omega,?_⟩
    intro d hd
    have l : sumOn (leads d) p ≤ n := Nat.le_of_not_lt (fun h => heavy ⟨d,hd,h⟩)
    have := exposed s d p
    omega

private theorem layer_secure : ∀ s ∈ teams, 0 < weight s →
    sumOn (secure s) layer = 10 := by decide +kernel

private theorem stack_counts {n : Nat} {p : List Ballot} (base : Stack n p)
    (s : Team) (hs : s ∈ teams) (hw : 0 < weight s) :
    p.length = 19*n ∧ sumOn (secure s) p = 10*n ∧
    ∀ c, has s c = false → inside c = false → 11*n ≤ sumOn (win s c) p := by
  induction base with
  | nil => exact ⟨rfl,rfl,fun _ _ _ => Nat.le_refl _⟩
  | @add n p q _ ho ih =>
    have len : ∀ {a b}, Orient a b → b.length = a.length := by
      intro a b e
      induction e with
      | nil => rfl
      | keep _ h => simp [h]
      | swap _ _ _ h => simp [h]
    have l : q.length = 19 := len ho
    have sec := (orient_bound ho s 0).1.trans (layer_secure s hs hw)
    rw [List.length_append,sum_append]
    refine ⟨by omega,by omega,?_⟩
    intro c hc hb
    have x := ih.2.2 c hc hb
    have y := Nat.le_trans (unit_slack s hs hw c hc hb) (orient_bound ho s c).2
    rw [layer_secure s hs hw] at y
    rw [sum_append]
    omega

/-- Five sharp layers now absorb nineteen arbitrary ballots. -/
theorem robust_nineteen {n : Nat} {p : List Ballot} (base : Stack n p)
    (extra : List Ballot) (size : 5*extra.length ≤ 19*n)
    (valid : ∀ v ∈ p ++ extra, v.1 ≠ v.2) :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      10*(p ++ extra).length ≤ 19*sumOn (win s c) (p ++ extra) := by
  obtain ⟨s,hs,hw,t,u⟩ := allowance extra
    (fun v hv => valid v (List.mem_append.mpr (Or.inr hv))) n size
  obtain ⟨len,sec,b⟩ := stack_counts base s hs hw
  refine ⟨s,hs,hw,?_⟩
  intro c hc
  rw [List.length_append,sum_append]
  cases h : inside c with
  | true =>
    have := secure_le s c h p
    have := secure_le s c h extra
    omega
  | false =>
    have := b c hc h
    have := u c h
    omega


/-! One A member, two B members. Compare the 30 mixed triples of this
shape with the three completions of a fixed B pair. -/
def thirty := teams.filter (fun s => weight s == 4)
def completions (c d : Candidate) :=
  thirty.filter (fun s => has s c && has s d)

private theorem thirty_size : thirty.length = 30 := by decide +kernel

private theorem pair_size : ∀ c d : Candidate, inside c = false → inside d = false →
    c ≠ d → (completions c d).length = 3 := by decide +kernel

set_option maxHeartbeats 12000000 in
private theorem two_counts : ∀ c d : Candidate, inside c = false → inside d = false →
    c ≠ d → ∀ x y : Candidate, x ≠ y →
    21 + 30*(leads c (x,y) + leads d (x,y)) ≤
      sumOn (fun s => secure s (x,y)) thirty +
      11*sumOn (fun s => secure s (x,y)) (completions c d) := by decide +kernel

def credit (l : List Team) (p : List Ballot) :=
  sumOn (fun s => sumOn (secure s) p) l

private theorem credit_cons (l : List Team) (p : List Ballot) (v : Ballot) :
    credit l (v::p) = sumOn (fun s => secure s v) l + credit l p := by
  exact plus (fun s => secure s v) (fun s => sumOn (secure s) p) l

theorem pair_dual (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (c d : Candidate) (hc : inside c = false) (hd : inside d = false) (ne : c ≠ d) :
    21*p.length + 30*(sumOn (leads c) p + sumOn (leads d) p) ≤
      credit thirty p + 11*credit (completions c d) p := by
  induction p with
  | nil =>
    simp only [List.length_nil,sumOn,Nat.mul_zero,Nat.zero_add]
    exact Nat.zero_le _
  | cons v p ih =>
    have h := two_counts c d hc hd ne v.1 v.2 (valid v (by simp))
    rw [show (v.1,v.2) = v from rfl] at h
    have := ih (fun w hw => valid w (by simp [hw]))
    rw [credit_cons, credit_cons]
    simp only [List.length_cons,sumOn]
    omega

private theorem pair_kept (s : Team) (c d e : Candidate) (p : List Ballot)
    (ne : c ≠ d) (sc : has s c = true) (sd : has s d = true) :
    sumOn (leads c) p + sumOn (leads d) p ≤ sumOn (win s e) p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons v p ih =>
    have h : leads c v + leads d v ≤ win s e v := by
      by_cases a : v.1 = c
      · simp [leads,a,ne,win,sc]
      by_cases b : v.1 = d
      · simp [leads,b,Ne.symm ne,win,sd]
      simp [leads,a,b]
    simp only [sumOn]
    omega

private theorem mixed_of_thirty {s : Team} (hs : s ∈ thirty) :
    s ∈ teams ∧ 0 < weight s := by
  have h := List.mem_filter.mp hs
  have e : weight s = 4 := by simpa using h.2
  exact ⟨h.1,by omega⟩

/-- When a specified pair has enough first choices, its three completions
suffice as soon as their mean secure count reaches the target. -/
theorem two_seats (p : List Ballot) (n : Nat) (c d : Candidate)
    (hc : inside c = false) (hd : inside d = false) (ne : c ≠ d)
    (mass : 10*p.length ≤ 19*(sumOn (leads c) p + sumOn (leads d) p + n))
    (avg : 30*p.length ≤ 19*credit (completions c d) p) :
    ∃ s ∈ thirty, has s c = true ∧ has s d = true ∧
      10*p.length ≤ 19*sumOn (secure s) p ∧
      ∀ e, 10*p.length ≤ 19*(sumOn (win s e) p + n) := by
  have sz := pair_size c d hc hd ne
  unfold credit at avg
  obtain ⟨s,hs,t⟩ := pick (completions c d) (fun s => sumOn (secure s) p)
    (fun _ => 0) (10*p.length) (by intro h; rw [h] at sz; contradiction)
    (by rw [none_sum,sz]; omega)
  have u := List.mem_filter.mp hs
  have h : has s c = true ∧ has s d = true := by simpa using u.2
  exact ⟨s,u.1,h.1,h.2,by omega,
    fun e => by have := pair_kept s c d e p ne h.1 h.2; omega⟩

private theorem top_B (p : List Ballot) :
    ∃ c : Candidate, inside c = false ∧
      ∀ d, inside d = false → sumOn (leads d) p ≤ sumOn (leads c) p := by
  let f := fun i => sumOn (leads i) p
  have grow : ∀ l : List Candidate, ∀ a, inside a = false →
      ∃ c, inside c = false ∧ f a ≤ f c ∧ ∀ d ∈ l, inside d = false → f d ≤ f c := by
    intro l
    induction l with
    | nil => exact fun a ha => ⟨a,ha,Nat.le_refl _,by simp⟩
    | cons b l ih =>
      intro a ha
      obtain ⟨c,hc,t,u⟩ := ih a ha
      by_cases h : inside b = false ∧ f c < f b
      · refine ⟨b,h.1,by omega,?_⟩
        intro d hd he
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · exact Nat.le_trans (u d hd he) (Nat.le_of_lt h.2)
      refine ⟨c,hc,t,?_⟩
      intro d hd he
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.le_of_not_lt (fun lt => h ⟨he,lt⟩)
      · exact u d hd he
  obtain ⟨c,hc,_,t⟩ := grow candidates 3 (by decide)
  exact ⟨c,hc,fun d => t d ((show ∀ x : Candidate, x ∈ candidates by decide) d)⟩

def Covers (p : List Ballot) (n : Nat) : Prop :=
  ∃ s ∈ teams, 0 < weight s ∧ 10*p.length ≤ 19*sumOn (secure s) p ∧
    ∀ d, inside d = false → 10*p.length ≤ 19*(sumOn (win s d) p + n)

/-- Any B leader with 4/19 of the electorate either works with one
reserved seat or forces a second leader exceeding the allowance. -/
private theorem challenger (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (n : Nat) (fail : ¬ Covers p n) (c : Candidate) (hc : inside c = false)
    (high : 4*p.length ≤ 19*sumOn (leads c) p) :
    ∃ d, inside d = false ∧ c ≠ d ∧ n < sumOn (leads d) p := by
  obtain ⟨s,hs,hw,sc,t⟩ := give_seat p valid c hc high
  apply Classical.byContradiction
  intro none
  apply fail
  refine ⟨s,hs,hw,t,?_⟩
  intro d hd
  by_cases e : c = d
  · subst d
    have h : sumOn (secure s) p ≤ sumOn (win s c) p := by
      suffices ∀ l : List Ballot, sumOn (secure s) l ≤ sumOn (win s c) l from this p
      intro l
      induction l with
      | nil => exact Nat.le_refl _
      | cons v l ih =>
        apply Nat.add_le_add _ ih
        by_cases a : v.1 = c
        · simp [secure,touch,win,a,sc,hc]
        · simpa [sumOn,leads,a] using exposed s c [v]
    omega
  have l : sumOn (leads d) p ≤ n := Nat.le_of_not_lt (fun x => none ⟨d,hd,e,x⟩)
  have := exposed s d p
  omega

set_option maxHeartbeats 2500000 in
theorem four_allowance (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (n : Nat) (size : 4*p.length ≤ 19*n) : Covers p n := by
  obtain ⟨c,hc,top⟩ := top_B p
  by_cases small : sumOn (leads c) p ≤ n
  · have z : sumOn weight teams = 285 := by decide +kernel
    obtain ⟨s,hs,hw,t⟩ := weighted_pick teams (fun s => sumOn (secure s) p)
      (150*p.length + 43*sumOn back p) (by rw [z]; decide)
      (by rw [mixed_total p valid,z,Nat.mul_comm]; exact Nat.le_refl _)
    refine ⟨s,hs,hw,by omega,?_⟩
    intro d hd
    have := top d hd
    have := exposed s d p
    omega
  apply Classical.byContradiction
  intro fail
  obtain ⟨d,hd,ne,m⟩ := challenger p valid n fail c hc (by omega)
  by_cases avg : 30*p.length ≤ 19*credit (completions c d) p
  · obtain ⟨s,hs,_,_,t,u⟩ := two_seats p n c d hc hd ne (by omega) avg
    have q := mixed_of_thirty hs
    exact fail ⟨s,q.1,q.2,t,fun e _ => u e⟩
  have dual := pair_dual p valid c d hc hd ne
  unfold credit at avg dual
  obtain ⟨s,hs,t⟩ := pick thirty (fun s => sumOn (secure s) p) (fun _ => 0)
    (10*p.length + 19*sumOn (leads c) p - 19*n)
    (by decide)
    (by rw [none_sum,thirty_size]; omega)
  have q := mixed_of_thirty hs
  apply fail
  refine ⟨s,q.1,q.2,by omega,?_⟩
  intro e he
  have := top e he
  have := exposed s e p
  omega

theorem robust_four {n : Nat} {p : List Ballot} (base : Stack n p)
    (extra : List Ballot) (size : 4*extra.length ≤ 19*n)
    (valid : ∀ v ∈ p ++ extra, v.1 ≠ v.2) :
    ∃ s ∈ teams, 0 < weight s ∧ ∀ c, has s c = false →
      10*(p ++ extra).length ≤ 19*sumOn (win s c) (p ++ extra) := by
  obtain ⟨s,hs,hw,t,u⟩ := four_allowance extra
    (fun v hv => valid v (List.mem_append.mpr (Or.inr hv))) n size
  obtain ⟨len,sec,b⟩ := stack_counts base s hs hw
  refine ⟨s,hs,hw,?_⟩
  intro c hc
  rw [List.length_append,sum_append]
  cases h : inside c with
  | true =>
    have := secure_le s c h p
    have := secure_le s c h extra
    omega
  | false =>
    have := b c hc h
    have := u c h
    omega


/-! A forced seat with no layer hypothesis. -/
def anchored (c : Candidate) := teams.filter (fun s => has s c)
def seconds (c : Candidate) (v : Ballot) : Nat := if v.2 = c then 1 else 0
def spoil (d : Candidate) (s : Team) (v : Ballot) : Nat :=
  if has s d then 0 else loss s d v

private theorem anchor_size : ∀ c, (anchored c).length = 21 := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem anchor_row : ∀ c x y : Candidate, x ≠ y →
    11 + 10*leads c (x,y) + 10*seconds c (x,y) =
      sumOn (fun s => touch s (x,y)) (anchored c) := by decide +kernel

set_option maxHeartbeats 14000000 in
private theorem spoil_row : ∀ c d x y : Candidate, x ≠ y →
    sumOn (fun s => spoil d s (x,y)) (anchored c) ≤
      5*leads d (x,y) + 10*seconds c (x,y) := by decide +kernel

private theorem anchor_count (c : Candidate) (p : List Ballot)
    (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    sumOn (fun s => sumOn (touch s) p) (anchored c) =
      11*p.length + 10*sumOn (leads c) p + 10*sumOn (seconds c) p := by
  induction p with
  | nil => exact none_sum (anchored c)
  | cons v p ih =>
    have h := anchor_row c v.1 v.2 (valid v (by simp))
    rw [show (v.1,v.2) = v from rfl] at h
    have := ih (fun w hw => valid w (by simp [hw]))
    simp only [List.length_cons,sumOn]
    rw [plus (fun s => touch s v) (fun s => sumOn (touch s) p)]
    omega

private theorem spoil_count (c d : Candidate) (p : List Ballot)
    (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    sumOn (fun s => sumOn (spoil d s) p) (anchored c) ≤
      5*sumOn (leads d) p + 10*sumOn (seconds c) p := by
  induction p with
  | nil =>
    change sumOn (fun _ => 0) (anchored c) ≤ 0
    simp [none_sum]
  | cons v p ih =>
    have h := spoil_row c d v.1 v.2 (valid v (by simp))
    rw [show (v.1,v.2) = v from rfl] at h
    have := ih (fun w hw => valid w (by simp [hw]))
    simp only [sumOn]
    rw [plus (fun s => spoil d s v) (fun s => sumOn (spoil d s) p)]
    omega

private theorem loss_le (s : Team) (c : Candidate) (p : List Ballot) :
    sumOn (loss s c) p ≤ sumOn (leads c) p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons v p ih =>
    apply Nat.add_le_add _ ih
    by_cases h : v.1 = c
    · simp [loss,leads,h]; split <;> decide
    · simp [loss,leads,h]

private theorem tally (l : List Team) (f : Team → Nat) (r t : Nat)
    (h : ∀ s, f s ≤ r) :
    ∃ k ≤ l.length, sumOn (fun s => max (f s) t) l ≤ k*r + (l.length-k)*t ∧
      sumOn (fun s => max (f s) t) l ≤ sumOn f l + (l.length-k)*t := by
  induction l with
  | nil => exact ⟨0,by decide,by simp [sumOn]⟩
  | cons s l ih =>
    obtain ⟨k,hk,a,b⟩ := ih
    simp only [List.length_cons,sumOn]
    by_cases e : f s ≤ t
    · refine ⟨k,by omega,?_⟩
      rw [Nat.max_eq_right e,show l.length+1-k = l.length-k+1 by omega,Nat.succ_mul]
      omega
    refine ⟨k+1,by omega,?_⟩
    rw [Nat.max_eq_left (by omega : t ≤ f s),Nat.succ_mul,
      show l.length+1-(k+1) = l.length-k by omega]
    have := h s
    omega

private theorem cap_loss (c d : Candidate) (p : List Ballot)
    (valid : ∀ v ∈ p, v.1 ≠ v.2) (t : Nat) (ht : t ≤ sumOn (leads d) p) :
    2*sumOn (fun s => max (sumOn (spoil d s) p) t) (anchored c) ≤
      21*(sumOn (leads d) p + t) + 20*sumOn (seconds c) p := by
  have bd : ∀ s, sumOn (spoil d s) p ≤ sumOn (leads d) p := by
    intro s
    by_cases u : has s d = true
    · have z : ∀ l : List Ballot, sumOn (spoil d s) l = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons v l ih => simp [sumOn,spoil,u,ih]
      rw [z]
      exact Nat.zero_le _
    rw [show spoil d s = loss s d from funext (fun v => by simp [spoil,u])]
    exact loss_le s d p
  obtain ⟨k,hk,a,b⟩ := tally (anchored c) (fun s => sumOn (spoil d s) p)
    (sumOn (leads d) p) t bd
  rw [anchor_size] at hk a b
  have z := spoil_count c d p valid
  by_cases e : k ≤ 10
  · have u := Nat.mul_le_mul_left (10-k) ht
    rw [show 21-k = 11+(10-k) by omega,Nat.add_mul] at a
    have v := Nat.add_mul k (10-k) (sumOn (leads d) p)
    rw [show k+(10-k) = 10 by omega] at v
    omega
  have u := Nat.mul_le_mul_right t (show 21-k ≤ 10 by omega)
  omega

set_option maxHeartbeats 5000000 in
private theorem three_names : ∀ c d e : Candidate, c ≠ d → c ≠ e → d ≠ e →
    ∃ s ∈ teams, has s c = true ∧ has s d = true ∧ has s e = true := by decide +kernel

private theorem three_kept (s : Team) (c d e x : Candidate) (p : List Ballot)
    (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (a : has s c = true) (b : has s d = true) (u : has s e = true) :
    sumOn (leads c) p + sumOn (leads d) p + sumOn (leads e) p ≤ sumOn (win s x) p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons v p ih =>
    have h : leads c v + leads d v + leads e v ≤ win s x v := by
      by_cases i : v.1 = c
      · simp [leads,i,cd,ce,win,a]
      by_cases j : v.1 = d
      · simp [leads,j,Ne.symm cd,de,win,b]
      by_cases k : v.1 = e
      · simp [leads,k,Ne.symm ce,Ne.symm de,win,u]
      simp [leads,i,j,k]
    simp only [sumOn]
    omega

private theorem anchor_other : ∀ c d : Candidate, ∃ e : Candidate, c ≠ e ∧ d ≠ e :=
  by decide +kernel

def Seat (p : List Ballot) (c : Candidate) (k : Nat) : Prop :=
  ∃ s ∈ teams, has s c = true ∧ ∀ x, has s x = false → k < sumOn (win s x) p

private theorem strict_pick (l : List Team) (f g : Team → Nat) (k : Nat)
    (h : k*l.length + sumOn g l < sumOn f l) :
    ∃ s ∈ l, k + g s < f s := by
  induction l with
  | nil => simp [sumOn] at h
  | cons s l ih =>
    simp only [List.length_cons,Nat.mul_succ,sumOn] at h
    by_cases e : k + g s < f s
    · exact ⟨s,by simp,e⟩
    obtain ⟨t,ht,b⟩ := ih (by omega)
    exact ⟨t,by simp [ht],b⟩

private theorem select_anchor (c : Candidate) (p : List Ballot)
    (valid : ∀ v ∈ p, v.1 ≠ v.2) (k : Nat)
    (hk : 63*k < 22*p.length + 41*sumOn (leads c) p)
    (g : Team → Nat)
    (h : ∀ s, has s c = true → ∀ x, has s x = false → sumOn (loss s x) p ≤ g s)
    (cost : 2*sumOn g (anchored c) + 21*sumOn (leads c) p ≤
      21*k + 20*sumOn (seconds c) p) : Seat p c k := by
  have z := anchor_size c
  obtain ⟨s,hs,t⟩ := strict_pick (anchored c) (fun s => sumOn (touch s) p)
    g k
    (by rw [anchor_count c p valid,z]; omega)
  have u := List.mem_filter.mp hs
  refine ⟨s,u.1,u.2,?_⟩
  intro x hx
  have b := h s u.2 x hx
  have e := plus (win s x) (loss s x) p
  rw [show (fun v => win s x v + loss s x v) = touch s from
    funext (fun v => split s x v hx)] at e
  omega

set_option maxHeartbeats 3000000 in
/-- For every profile and every prescribed first seat c, a single
committee scores strictly above k against all outsiders whenever
63 k < 22 N + 41 m, where m is the first-choice count of c. -/
theorem anchor_bound (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (c : Candidate) (k : Nat) (hk : 63*k < 22*p.length + 41*sumOn (leads c) p) :
    Seat p c k := by
  by_cases seated : Seat p c k
  · exact seated
  have three : ∀ d e : Candidate, c ≠ d → c ≠ e → d ≠ e →
      sumOn (leads c) p + sumOn (leads d) p + sumOn (leads e) p ≤ k := by
    intro d e cd ce de
    obtain ⟨s,hs,a,b,u⟩ := three_names c d e cd ce de
    apply Nat.le_of_not_lt
    intro h
    exact seated ⟨s,hs,a,fun x _ => Nat.lt_of_lt_of_le h (three_kept s c d e x p cd ce de a b u)⟩
  have two (d : Candidate) (hd : c ≠ d) : sumOn (leads c) p + sumOn (leads d) p ≤ k := by
    obtain ⟨e,ce,de⟩ := anchor_other c d
    have := three d e hd ce de
    omega
  by_cases heavy : ∃ d, c ≠ d ∧ k < sumOn (leads c) p + 2*sumOn (leads d) p
  · obtain ⟨d,hd,big⟩ := heavy
    let t := k - (sumOn (leads c) p + sumOn (leads d) p)
    have m := two d hd
    have r : t ≤ sumOn (leads d) p := by unfold t; omega
    apply select_anchor c p valid k hk (fun s => max (sumOn (spoil d s) p) t)
    · intro s sc x sx
      by_cases dx : d = x
      · subst x
        rw [show spoil d s = loss s d from funext (fun v => by simp [spoil,sx])]
        exact Nat.le_max_left _ _
      have cx : c ≠ x := by intro e; subst x; simp [sc] at sx
      have := three d x hd cx dx
      apply Nat.le_trans (loss_le s x p)
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      unfold t
      omega
    have z := cap_loss c d p valid t r
    unfold t at *
    omega
  · let t := (k - sumOn (leads c) p)/2
    apply select_anchor c p valid k hk (fun _ => t)
    · intro s sc x sx
      have cx : c ≠ x := by intro e; subst x; simp [sc] at sx
      have l : sumOn (leads c) p + 2*sumOn (leads x) p ≤ k :=
        Nat.le_of_not_lt (fun h => heavy ⟨x,cx,h⟩)
      have := loss_le s x p
      unfold t
      omega
    have const (l : List Team) : sumOn (fun _ => t) l = l.length*t := by
      induction l with
      | nil => simp [sumOn]
      | cons s l ih => simp only [sumOn,List.length_cons,Nat.succ_mul,ih]; omega
    obtain ⟨d,h,_⟩ := anchor_other c c
    have := two d h
    rw [const,anchor_size]
    unfold t
    omega

theorem anchor_ten (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (c : Candidate) (mass : 212*p.length ≤ 779*sumOn (leads c) p) :
    ∃ s ∈ teams, has s c = true ∧ ∀ x, has s x = false →
      10*p.length ≤ 19*sumOn (win s x) p := by
  by_cases e : p.length = 0
  · obtain ⟨d,cd,_⟩ := anchor_other c c
    obtain ⟨u,cu,du⟩ := anchor_other c d
    obtain ⟨s,hs,a,_⟩ := three_names c d u cd cu du
    exact ⟨s,hs,a,fun _ _ => by omega⟩
  obtain ⟨s,hs,a,h⟩ := anchor_bound p valid c ((10*p.length-1)/19) (by omega)
  exact ⟨s,hs,a,fun x hx => by have := h x hx; omega⟩


/-! Sharp boundary for one family, not a counterexample to the free-seat claim. -/
def residual : List Ballot :=
  [(0,1),(1,2),(2,0),(0,1),(1,2),(2,0),(0,1),(1,2),(2,0),
   (3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

def copies (l : List Ballot) : Nat → List Ballot
  | 0 => []
  | n+1 => l ++ copies l n

def trial (g m : Nat) := copies residual g ++ copies [(7,0)] m

private theorem copy_length (l : List Ballot) (n : Nat) :
    (copies l n).length = n*l.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,ih,Nat.succ_mul,Nat.add_comm]

private theorem copy_sum (f : Ballot → Nat) (l : List Ballot) (n : Nat) :
    sumOn f (copies l n) = n*sumOn f l := by
  induction n with
  | zero => simp [copies,sumOn]
  | succ n ih => rw [copies,sum_append,ih,Nat.succ_mul,Nat.add_comm]

private theorem copy_valid (l : List Ballot) (h : ∀ v ∈ l, v.1 ≠ v.2) (n : Nat) :
    ∀ v ∈ copies l n, v.1 ≠ v.2 := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    intro v hv
    rw [copies,List.mem_append] at hv
    exact Or.elim hv (h v) (ih v)

theorem trial_data (g m : Nat) : (trial g m).length = 15*g+m ∧
    sumOn (leads 7) (trial g m) = m ∧ ∀ v ∈ trial g m, v.1 ≠ v.2 := by
  unfold trial
  rw [List.length_append,copy_length,copy_length,sum_append,copy_sum,copy_sum]
  refine ⟨?_,?_,?_⟩
  · change g*15 + m*1 = _
    omega
  · change g*0 + m*1 = _
    omega
  intro v h
  exact Or.elim (List.mem_append.mp h)
    (copy_valid residual (by decide) g v) (copy_valid [(7,0)] (by decide) m v)

private theorem veto : ∀ s ∈ teams, has s 7 = true →
    ∃ c : Candidate, has s c = false ∧ sumOn (win s c) residual ≤ 6 := by decide +kernel

def Reaches (p : List Ballot) (s : Team) :=
  ∀ c : Candidate, has s c = false → 10*p.length ≤ 19*sumOn (win s c) p

theorem prescribed_exact (g m : Nat) :
    (∃ s ∈ teams, has s 7 = true ∧ Reaches (trial g m) s) ↔ 4*g ≤ m := by
  constructor
  · rintro ⟨s,hs,h7,t⟩
    obtain ⟨c,hc,b⟩ := veto s hs h7
    have z := t c hc
    rw [(trial_data g m).1,trial,sum_append,copy_sum,copy_sum,
      show sumOn (win s c) [(7,0)] = 1 by simp [sumOn,win,h7]] at z
    have := Nat.mul_le_mul_left g b
    omega
  intro hm
  refine ⟨(0,1,7),by decide,by decide,?_⟩
  intro c hc
  have a : ∀ x : Candidate, has (0,1,7) x = false →
      6 ≤ sumOn (win (0,1,7) x) residual := by decide
  have := Nat.mul_le_mul_left g (a c hc)
  rw [(trial_data g m).1,trial,sum_append,copy_sum,copy_sum,
    show sumOn (win (0,1,7) c) [(7,0)] = 1 from rfl]
  omega

theorem free_trial (g m : Nat) : ∃ s ∈ teams, Reaches (trial g m) s := by
  by_cases e : 4*g ≤ m
  · obtain ⟨s,hs,_,t⟩ := (prescribed_exact g m).mpr e
    exact ⟨s,hs,t⟩
  refine ⟨(0,1,3),by decide,?_⟩
  intro c hc
  rw [(trial_data g m).1,trial,sum_append,copy_sum,copy_sum]
  by_cases z : c = 7
  · subst c
    change 10*(15*g+m) ≤ 19*(g*12 + m*0)
    omega
  have a : ∀ x : Candidate, has (0,1,3) x = false →
      9 ≤ sumOn (win (0,1,3) x) residual := by decide
  have := Nat.mul_le_mul_left g (a c hc)
  rw [show sumOn (win (0,1,3) c) [(7,0)] = 1 by
    simp [sumOn,win,has,Ne.symm z]]
  omega


private theorem best (f : Candidate → Nat) (P : Candidate → Prop)
    (i : Candidate) (hi : P i) : ∃ c, P c ∧ ∀ d, P d → f d ≤ f c := by
  have grow : ∀ l : List Candidate, ∀ a, P a →
      ∃ c, P c ∧ f a ≤ f c ∧ ∀ d ∈ l, P d → f d ≤ f c := by
    intro l
    induction l with
    | nil => exact fun a ha => ⟨a,ha,Nat.le_refl _,by simp⟩
    | cons b l ih =>
      intro a ha
      obtain ⟨c,hc,t,u⟩ := ih a ha
      by_cases h : P b ∧ f c < f b
      · refine ⟨b,h.1,by omega,?_⟩
        intro d hd he
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · exact Nat.le_trans (u d hd he) (Nat.le_of_lt h.2)
      refine ⟨c,hc,t,?_⟩
      intro d hd he
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.le_of_not_lt (fun lt => h ⟨he,lt⟩)
      · exact u d hd he
  obtain ⟨c,hc,_,t⟩ := grow candidates i hi
  exact ⟨c,hc,fun d => t d ((show ∀ x : Candidate, x ∈ candidates by decide) d)⟩


/-- Clip each challenger's loss from below at the third plurality count.
The two bounds in tally meet at one third of the family size. -/
private theorem clip (l : List Team) (p : List Ballot) (d : Candidate)
    (t E : Nat) (ht : t ≤ sumOn (leads d) p)
    (cost : 3*sumOn (fun s => sumOn (spoil d s) p) l ≤ l.length*sumOn (leads d) p + E) :
    3*sumOn (fun s => max (sumOn (spoil d s) p) t) l ≤
      l.length*sumOn (leads d) p + 2*(l.length*t) + E := by
  have bd : ∀ s, sumOn (spoil d s) p ≤ sumOn (leads d) p := by
    intro s
    by_cases u : has s d = true
    · have z : ∀ l : List Ballot, sumOn (spoil d s) l = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons v l ih => simp [sumOn,spoil,u,ih]
      rw [z]
      exact Nat.zero_le _
    rw [show spoil d s = loss s d from funext (fun v => by simp [spoil,u])]
    exact loss_le s d p
  obtain ⟨k,hk,a,b⟩ := tally l (fun s => sumOn (spoil d s) p)
    (sumOn (leads d) p) t bd
  have z := Nat.add_mul k (l.length-k) t
  rw [Nat.add_sub_of_le hk] at z
  by_cases e : 3*k ≤ l.length
  · have h := Nat.mul_le_mul_left (l.length-3*k) ht
    have aux (x : Nat) : l.length*x = 3*(k*x) + (l.length-3*k)*x := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_sub_of_le e]
    have u := aux t
    have v := aux (sumOn (leads d) p)
    omega
  have h := Nat.mul_le_mul_right t (show l.length ≤ 3*k by omega)
  rw [Nat.mul_assoc] at h
  omega

private theorem flat (l : List Team) (t : Nat) :
    sumOn (fun _ => t) l = l.length*t := by
  induction l with
  | nil => simp [sumOn]
  | cons s l ih => simp only [sumOn, ih, List.length_cons, Nat.succ_mul]; omega

set_option maxHeartbeats 3000000 in
private theorem family (p : List Ballot) (l : List Team) (sub : ∀ s ∈ l, s ∈ teams)
    (E : Candidate → Nat) (B k : Nat) (budget : ∀ a b, a ≠ b → E a + E b ≤ B)
    (cost : ∀ d, 3*sumOn (fun s => sumOn (spoil d s) p) l ≤ l.length*sumOn (leads d) p + E d)
    (rich : 4*(l.length*k) + B < 3*sumOn (fun s => sumOn (touch s) p) l) :
    ∃ s ∈ teams, ∀ x, has s x = false → k < sumOn (win s x) p := by
  let f := fun d => sumOn (leads d) p
  obtain ⟨a,_,ha⟩ := best f (fun _ => True) 0 trivial
  obtain ⟨i,ai,_⟩ := anchor_other a a
  obtain ⟨b,ab,hb⟩ := best f (fun d => a ≠ d) i ai
  obtain ⟨j,aj,bj⟩ := anchor_other a b
  obtain ⟨c,⟨ac,bc⟩,hc⟩ := best f (fun d => a ≠ d ∧ b ≠ d) j ⟨aj,bj⟩
  by_cases big : k < f a + f b + f c
  · obtain ⟨s,hs,u,v,w⟩ := three_names a b c ab ac bc
    exact ⟨s,hs,fun x _ => Nat.lt_of_lt_of_le big (three_kept s a b c x p ab ac bc u v w)⟩
  let t := f c
  let A := fun s => sumOn (spoil a s) p
  let D := fun s => sumOn (spoil b s) p
  let g := fun s => max (max (A s) (D s)) t
  have pooled : 3*sumOn g l ≤ l.length*k + B := by
    have u := clip l p a t (E a) (ha c trivial) (cost a)
    have v := clip l p b t (E b) (hb c ac) (cost b)
    have w := mono_sum l (fun s => g s + t) (fun s => max (A s) t + max (D s) t)
      (by intro s; unfold g; omega)
    rw [plus g (fun _ => t), flat, plus (fun s => max (A s) t) (fun s => max (D s) t)] at w
    have z := Nat.mul_le_mul_left l.length (Nat.le_of_not_lt big)
    rw [Nat.mul_add,Nat.mul_add] at z
    have q := budget a b ab
    unfold A D at w
    unfold t at w u v
    unfold f at w u v z
    omega
  obtain ⟨s,hs,h⟩ := strict_pick l (fun s => sumOn (touch s) p) g k
    (by rw [Nat.mul_comm k]; omega)
  refine ⟨s,sub s hs,?_⟩
  intro x hx
  have m : sumOn (loss s x) p ≤ g s := by
    have eq : loss s x = spoil x s := funext (fun v => by simp [spoil,hx])
    unfold g A D
    by_cases ax : a = x
    · rw [eq,ax]; omega
    by_cases bx : b = x
    · rw [eq,bx]; omega
    exact Nat.le_trans (loss_le s x p) (Nat.le_trans (hc x ⟨ax,bx⟩) (Nat.le_max_right _ t))
  have e := plus (win s x) (loss s x) p
  rw [show (fun v => win s x v + loss s x v) = touch s from
    funext (fun v => split s x v hx)] at e
  omega

private def omitLast := teams.filter (fun s => !has s 7)

set_option maxHeartbeats 10000000 in
private theorem sizes : omitLast.length = 35 ∧ teams.length = 56 := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem hits : ∀ x y : Candidate, x ≠ y →
    sumOn (fun s => touch s (x,y)) omitLast +
      10*(leads 7 (x,y) + seconds 7 (x,y)) = 25 := by decide +kernel

private theorem coverage (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    sumOn (fun s => sumOn (touch s) p) omitLast +
      10*(sumOn (leads 7) p + sumOn (seconds 7) p) = 25*p.length := by
  induction p with
  | nil => simp [sumOn,none_sum]
  | cons v p ih =>
    have h := hits v.1 v.2 (valid v (by simp))
    rw [show (v.1,v.2) = v from rfl] at h
    have := ih (fun w hw => valid w (by simp [hw]))
    simp only [sumOn,List.length_cons]
    rw [plus (fun s => touch s v) (fun s => sumOn (touch s) p)]
    omega

private def fee (d : Candidate) := if d = 7 then 10 else 0

set_option maxHeartbeats 16000000 in
private theorem prices : ∀ d x y : Candidate, x ≠ y →
    3*sumOn (fun s => spoil d s (x,y)) omitLast ≤ 35*leads d (x,y) + fee d * leads 7 (x,y) ∧
    3*sumOn (fun s => spoil d s (x,y)) teams ≤ 56*leads d (x,y) := by decide +kernel

private theorem costs (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) (d : Candidate) :
    3*sumOn (fun s => sumOn (spoil d s) p) omitLast ≤
      35*sumOn (leads d) p + fee d * sumOn (leads 7) p ∧
    3*sumOn (fun s => sumOn (spoil d s) p) teams ≤ 56*sumOn (leads d) p := by
  induction p with
  | nil => simp [sumOn,none_sum]
  | cons v p ih =>
    have h := prices d v.1 v.2 (valid v (by simp))
    rw [show (v.1,v.2) = v from rfl] at h
    have := ih (fun w hw => valid w (by simp [hw]))
    simp only [sumOn,Nat.mul_add (fee d)]
    rw [plus (fun s => spoil d s v) (fun s => sumOn (spoil d s) p) omitLast,
      plus (fun s => spoil d s v) (fun s => sumOn (spoil d s) p) teams]
    omega

/-- One triple simultaneously protects against all five outsiders. -/
theorem eight_unconditional (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    ∃ s ∈ teams, ∀ x, has s x = false → 27*p.length ≤ 56*sumOn (win s x) p := by
  by_cases z : p.length = 0
  · exact ⟨(0,1,2),by decide,fun _ _ => by omega⟩
  let k := (27*p.length-1)/56
  obtain ⟨s,hs,h⟩ := family p teams (fun _ hs => hs) (fun _ => 0) 0 k
    (by intros; omega) (fun d => by rw [sizes.2,Nat.add_zero]; exact (costs p valid d).2)
    (by rw [sizes.2,total p valid]; unfold k; omega)
  refine ⟨s,hs,fun x hx => ?_⟩
  have := h x hx
  unfold k at this
  omega

/-- A second universal guarantee, sensitive to the two ranks of name 7. -/
theorem deletion_bound (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2) :
    ∃ s ∈ teams, ∀ x, has s x = false →
      15*p.length ≤ 28*sumOn (win s x) p + 8*sumOn (leads 7) p + 6*sumOn (seconds 7) p := by
  let F := sumOn (leads 7) p
  let S := sumOn (seconds 7) p
  by_cases z : 15*p.length ≤ 8*F + 6*S
  · unfold F S at z
    exact ⟨(0,1,2),by decide,fun _ _ => by omega⟩
  let k := (15*p.length-8*F-6*S-1)/28
  have budget : ∀ a b, a ≠ b → fee a * F + fee b * F ≤ 10*F := by
    intro a b ab
    by_cases ha : a = 7
    · have hb : b ≠ 7 := fun e => ab (ha.trans e.symm)
      simp [fee,ha,hb]
    by_cases hb : b = 7 <;> simp [fee,ha,hb]
  obtain ⟨s,hs,h⟩ := family p omitLast (fun _ hs => (List.mem_filter.mp hs).1)
    (fun d => fee d * F) (10*F) k budget
    (fun d => by rw [sizes.1]; exact (costs p valid d).1)
    (by rw [sizes.1]; have := coverage p valid; unfold k; unfold F S at z ⊢; omega)
  refine ⟨s,hs,fun x hx => ?_⟩
  have := h x hx
  unfold k at this
  unfold F S at this
  omega

theorem rare_ten (p : List Ballot) (valid : ∀ v ∈ p, v.1 ≠ v.2)
    (rare : 19*(8*sumOn (leads 7) p + 6*sumOn (seconds 7) p) ≤ 5*p.length) :
    ∃ s ∈ teams, Reaches p s := by
  obtain ⟨s,hs,h⟩ := deletion_bound p valid
  refine ⟨s,hs,?_⟩
  intro x hx
  have := h x hx
  omega

set_option maxHeartbeats 10000000 in
private theorem replace_last : ∀ s ∈ teams, ∃ t ∈ teams, has t 7 = false ∧
    ∀ x : Candidate, x ≠ 7 → has s x = true → has t x = true := by decide +kernel

/-- Seven candidates, encoded by the first seven labels. Both the ballots
and the returned committee avoid label 7. -/
theorem seven_unconditional (p : List Ballot)
    (valid : ∀ v ∈ p, v.1 ≠ v.2 ∧ v.1 ≠ 7 ∧ v.2 ≠ 7) :
    ∃ t ∈ teams, has t 7 = false ∧ ∀ x, x ≠ 7 → has t x = false →
      15*p.length ≤ 28*sumOn (win t x) p := by
  have zero : sumOn (leads 7) p = 0 ∧ sumOn (seconds 7) p = 0 := by
    induction p with
    | nil => exact ⟨rfl,rfl⟩
    | cons v p ih =>
      obtain ⟨_,a,b⟩ := valid v (by simp)
      obtain ⟨u,w⟩ := ih (fun v hv => valid v (by simp [hv]))
      simp [sumOn,leads,seconds,a,b,u,w]
  obtain ⟨s,hs,h⟩ := deletion_bound p (fun v hv => (valid v hv).1)
  obtain ⟨t,ht,free,inc⟩ := replace_last s hs
  refine ⟨t,ht,free,?_⟩
  intro x hx out
  have sx : has s x = false := by
    cases e : has s x with
    | false => rfl
    | true => have := inc x hx e; simp [out] at this
  have bound := h x sx
  have mono : ∀ q : List Ballot, (∀ v ∈ q, v.1 ≠ 7 ∧ v.2 ≠ 7) →
      sumOn (win s x) q ≤ sumOn (win t x) q := by
    intro q
    induction q with
    | nil => exact fun _ => Nat.le_refl _
    | cons v q ih =>
      intro ok
      apply Nat.add_le_add _ (ih (fun w hw => ok w (by simp [hw])))
      obtain ⟨a,b⟩ := ok v (by simp)
      by_cases i : has s v.1 = true
      · simp [win,i,inc _ a i]
      by_cases j : has s v.2 = true
      · cases e : has t v.1 <;> cases u : (v.1 != x) <;> simp [win,i,j,inc _ b j,e,u]
      simp [win,i,j]
  have := mono p (fun v hv => (valid v hv).2)
  omega

end TopTwoExposure
#print axioms TopTwoExposure.guarantee
#print axioms TopTwoExposure.mixed
#print axioms TopTwoExposure.pooled
#print axioms TopTwoExposure.universal
#print axioms TopTwoExposure.rounded
#print axioms TopTwoExposure.eight_cycle
#print axioms TopTwoExposure.robust
#print axioms TopTwoExposure.give_seat
#print axioms TopTwoExposure.allowance
#print axioms TopTwoExposure.robust_nineteen

#print axioms TopTwoExposure.pair_dual
#print axioms TopTwoExposure.two_seats
#print axioms TopTwoExposure.four_allowance
#print axioms TopTwoExposure.robust_four
#print axioms TopTwoExposure.anchor_bound
#print axioms TopTwoExposure.anchor_ten
#print axioms TopTwoExposure.trial_data
#print axioms TopTwoExposure.prescribed_exact
#print axioms TopTwoExposure.free_trial
#print axioms TopTwoExposure.eight_unconditional
#print axioms TopTwoExposure.deletion_bound
#print axioms TopTwoExposure.rare_ten
#print axioms TopTwoExposure.seven_unconditional
