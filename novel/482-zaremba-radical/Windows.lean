module

public import Barrier

@[expose] public section

/-!
# Constant witnesses on an interval of reversed fractions

A window controls L/D ≤ R/Q ≤ H/D, with Q at least M.
The two endpoint errors suffice because the signed error is affine.
-/
namespace ProofAtlas500.Barrier
open ProofAtlas500.Asymmetric ProofAtlas500.Zaremba

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure Window where
  M : ℕ
  D : ℕ
  L : ℕ
  H : ℕ

def Fits (u : Window) (Q R : ℕ) :=
  0 < u.D ∧ u.M ≤ Q ∧ u.L*Q ≤ u.D*R ∧ u.D*R ≤ u.H*Q

def test (u : Window) (s k : ℕ) (v : ℕ × ℕ) : Bool :=
  let w := v.1
  let z := v.2
  let F := max (w*u.D - s*z*u.L) (s*z*u.H - w*u.D)
  decide (0 < z ∧ z < u.M ∧ w % s = k*z % s ∧ F < u.D ∧
    7*F*(u.D*z+F) ≤ s*u.D^2)

theorem test_sound {u : Window} {s k Q R : ℕ} {v : ℕ × ℕ}
    (fit : Fits u Q R) (ok : test u s k v = true) : Blocked Q R s k := by
  obtain ⟨w,z⟩ := v
  let D := u.D
  let F := max (w*D - s*z*u.L) (s*z*u.H - w*D)
  simp only [test,decide_eq_true_eq] at ok
  obtain ⟨pos,lt,con,low,high⟩ := ok
  obtain ⟨hd,bq,L,H⟩ := fit
  have bound : D*err Q R s w z ≤ F*Q := by
    have a : w*D ≤ s*z*u.L + F := by unfold F; omega
    have b : s*z*u.H ≤ w*D + F := by unfold F; omega
    have f := Nat.mul_le_mul_right Q a
    have g := Nat.mul_le_mul_right Q b
    have l := Nat.mul_le_mul_left (s*z) L
    have h := Nat.mul_le_mul_left (s*z) H
    change u.L*Q ≤ D*R at L
    change D*R ≤ u.H*Q at H
    unfold err
    rcases le_total (s*R*z) (w*Q) with e|e
    · rw [Nat.sub_eq_zero_of_le e,add_zero,Nat.mul_sub_left_distrib]
      apply Nat.sub_le_iff_le_add.mpr
      change s*z*(u.L*Q) ≤ s*z*(D*R) at l
      linarith only [f,l]
    · rw [Nat.sub_eq_zero_of_le e,zero_add,Nat.mul_sub_left_distrib]
      apply Nat.sub_le_iff_le_add.mpr
      change s*z*(D*R) ≤ s*z*(u.H*Q) at h
      linarith only [g,h]
  refine ⟨w,z,pos,lt.trans_le bq,con,?_,?_⟩
  · exact Nat.lt_of_mul_lt_mul_left (bound.trans_lt
      (Nat.mul_lt_mul_of_pos_right low (by omega : 0 < Q)))
  · let e := err Q R s w z
    have h : D*(Q*z+e) ≤ (D*z+F)*Q := by linarith only [show D*e ≤ F*Q from bound]
    have m := Nat.mul_le_mul bound h
    have n : 7*F*(D*z+F) ≤ s*D^2 := high
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D^2 from Nat.pow_pos hd)
    change D^2*(7*e*(Q*z+e)) ≤ D^2*(s*Q^2)
    change D*e*(D*(Q*z+e)) ≤ F*Q*((D*z+F)*Q) at m
    linarith only [m,Nat.mul_le_mul_right (Q^2) n]

/-- All moving cases use witnesses transported by a repeated matrix. -/
def moving (rev : Bool) (s k : ℕ) : Bool :=
  if rev then (s,k) == (2,1)
  else [(4,3),(8,5),(8,7),(12,7),(24,1)].contains (s,k)

def frac (rev : Bool) (n : ℕ) : ℕ × ℕ :=
  act (if rev then secondOdd n else (secondOdd n).reverse) (1,0)

def point (Q R : ℕ) : Window := ⟨Q,Q,R,R⟩

def edge (a b c d : ℕ) : Window := ⟨a,a*b,b*c,a*d⟩

def tail (rev : Bool) : Window :=
  if rev then edge 182717648081 43133785636 43133785636 10182505537
  else edge 1687592618365 451702867434 763220931551 204284540899

theorem repeat_add (v : List ℕ) (i j : ℕ) :
    repeatWord v (i+j) = repeatWord v i ++ repeatWord v j := by
  induction i with
  | zero => simp [repeatWord]
  | succ i ih => rw [Nat.succ_add,repeatWord,ih,repeatWord,List.append_assoc]

theorem repeat_reverse (v : List ℕ) (i : ℕ) :
    (repeatWord v i).reverse = repeatWord v.reverse i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [repeatWord,List.reverse_append,ih,repeat_add]
    simp [repeatWord]

theorem positive (w : List ℕ) (hw : Valid 5 w) : 0 < (act w (1,0)).1 := by
  induction w with
  | nil => exact Nat.zero_lt_one
  | cons a v ih =>
    have h := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    exact Nat.add_pos_left (Nat.mul_pos (hw _ List.mem_cons_self).1 h) _

private theorem edge_fit {a b c d x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (det : b*c ≤ a*d) (hx : 0 < x) :
    Fits (edge a b c d) (a*x+b*y) (c*x+d*y) := by
  refine ⟨Nat.mul_pos ha hb, (Nat.le_mul_of_pos_right _ hx).trans (Nat.le_add_right _ _),?_,?_⟩
  · change b*c*(a*x+b*y) ≤ a*b*(c*x+d*y)
    linarith only [Nat.mul_le_mul_right (b*y) det]
  · change a*b*(c*x+d*y) ≤ a*d*(a*x+b*y)
    linarith only [Nat.mul_le_mul_right (a*x) det]

def lead (rev : Bool) (n : ℕ) : List ℕ :=
  if rev then repeatWord [4,4] n else [2,4] ++ repeatWord [1,2,1,3] n

def rest (rev : Bool) (n : ℕ) : List ℕ :=
  if rev then [4,4,3,3] ++ twice n ++ [1] ++ fourfold n
  else [1,2,1,4,4,2,1,2,1,3] ++ repeatWord [1,2,1,3] n ++ [1,1,1] ++
    (firstOdd n).reverse

theorem split_word (rev : Bool) (n : ℕ) :
    (if rev then secondOdd n else (secondOdd n).reverse) = lead rev n ++ rest rev n := by
  cases rev <;> simp [lead,rest,secondOdd,firstOdd,primary,fourfold,repeat_reverse,
    List.reverse_cons,List.append_assoc]

theorem rest_valid (rev : Bool) (n : ℕ) : Valid 5 (rest rev n) := by
  have h := valid_second n
  have h' : Valid 5 (if rev then secondOdd n else (secondOdd n).reverse) := by
    cases rev
    · exact fun d hd => h d (List.mem_reverse.mp hd)
    · exact h
  rw [split_word] at h'
  exact fun d hd => h' d (List.mem_append_right _ hd)

theorem tail_fit (rev : Bool) (j : ℕ) :
    Fits (tail rev) (frac rev (9+j)).1 (frac rev (9+j)).2 := by
  have h := rest_valid rev (9+j)
  have hv (v : List ℕ) (hv : Valid 5 v) :
      0 < (act (repeatWord v j ++ rest rev (9+j)) (1,0)).1 := by
    apply positive
    have all : Valid 5 (repeatWord v j) := by
      clear h
      induction j with
      | zero => exact fun _ e => nomatch e
      | succ j ih =>
        rw [repeatWord]
        exact fun d hd => (List.mem_append.mp hd).elim (hv d) (ih d)
    exact fun d hd => (List.mem_append.mp hd).elim (all d) (h d)
  unfold frac
  rw [split_word]
  cases rev
  · have m : Entries (lead false 9) 1687592618365 451702867434 763220931551 204284540899 :=
      by constructor <;> rfl
    have eq : lead false (9+j) = lead false 9 ++ repeatWord [1,2,1,3] j := by
      simp [lead,repeat_add]
    rw [eq,List.append_assoc,act_append]
    generalize hx : act (repeatWord [1,2,1,3] j ++ rest false (9+j)) (1,0) = t
    have pos := hv [1,2,1,3] (by decide)
    rw [hx] at pos
    obtain ⟨x,y⟩ := t
    rw [m.apply]
    exact edge_fit (by decide) (by decide) (by decide) pos
  · have m : Entries (lead true 9) 182717648081 43133785636 43133785636 10182505537 :=
      by constructor <;> rfl
    have eq : lead true (9+j) = lead true 9 ++ repeatWord [4,4] j := by
      simp [lead,repeat_add]
    rw [eq,List.append_assoc,act_append]
    generalize hx : act (repeatWord [4,4] j ++ rest true (9+j)) (1,0) = t
    have pos := hv [4,4] (by decide)
    rw [hx] at pos
    obtain ⟨x,y⟩ := t
    rw [m.apply]
    exact edge_fit (by decide) (by decide) (by decide) pos

end ProofAtlas500.Barrier

namespace ProofAtlas500.Barrier

def check (u : Window) (rev : Bool) (j : ℕ)
    (cert : ℕ → ℕ → ℕ → ℕ × ℕ) : Bool :=
  (List.range 38).all fun s =>
    s < 2 || s % 7 == 0 || (List.range s).all fun k =>
      s.gcd k != 1 || (j == 9 && moving rev s k) ||
        test u s k (cert s k j)

def CoveredWindow (rev : Bool) (j : ℕ) (u : Window) : Prop :=
    ∀ Q R, Fits u Q R → ∀ s k, 2 ≤ s → s ≤ 37 → k < s → s.Coprime k →
      (¬ 7 ∣ s) → (j = 9 → moving rev s k = false) → Blocked Q R s k

theorem check_sound {u : Window} {rev : Bool} {j : ℕ} {cert : ℕ → ℕ → ℕ → ℕ × ℕ}
    (h : check u rev j cert = true) : CoveredWindow rev j u := by
  intro Q R fit s k hs hi ks cop nd nm
  have e := List.all_eq_true.mp h s (List.mem_range.mpr (by omega))
  have ns : s % 7 ≠ 0 := fun t => nd (Nat.dvd_of_mod_eq_zero t)
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  have e' := List.all_eq_true.mp (e.resolve_left (by omega)) k (List.mem_range.mpr ks)
  simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at e'
  apply test_sound (s := s) (k := k) (v := cert s k j) fit
  rcases e' with (bad|⟨j9,m⟩)|ok
  · exact (bad cop.gcd_eq_one).elim
  · simp [nm j9] at m
  · exact ok

end ProofAtlas500.Barrier
