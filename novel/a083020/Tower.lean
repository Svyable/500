import Std

/-!
OEIS A083020, Cino Hilliard (2003).
The squarefree conjecture was already refuted by @PrimordialAA on Left to Solve.
Here we lift the obstruction to every precision, including prescribed residues.
https://oeis.org/A083020
https://lefttosolve.com/p/oeis-a083020
-/
namespace Tower

-- Exact first-order expansion with an integral remainder.
private theorem expand (d g c z i : Nat) (h : g = 1 + d * (c + 29*z)) :
    ∃ w, g^i = 1 + d * (c*i + 29*(z*i) + d*w) := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + (c*i + 29*(z*i) + d*w)*(c+29*z), ?_⟩
    rw [Nat.pow_succ, hw, h]
    grind

private theorem liftStep (D g c : Nat)
    (h : ∃ z, g = 1 + D*29*(c+29*z))
    (h' : ∃ z, g^29 = 1 + D*29^2*(c+29*z)) (k : Nat) :
    ∃ z, g^(29^k) = 1 + D*29^(k+1)*(c+29*z) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    cases k with
    | zero => simpa using h'
    | succ k =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨w,hw⟩ := expand _ _ _ _ 29 hz
      refine ⟨z + D*29^k*w, ?_⟩
      rw [Nat.pow_succ 29 (k+1), Nat.pow_mul, hw]
      simp only [Nat.pow_succ]
      grind

-- The digit i corrects the next residue while preserving the previous ones.
-- Two nonnegative carries encode a signed congruence without integer casts.
private theorem reach (D g c A B T inv m : Nat)
    (h : ∃ z, g = 1 + D*29*(c+29*z))
    (h' : ∃ z, g^29 = 1 + D*29^2*(c+29*z))
    (hi : (A*c*inv)%29 = 1)
    (base : ∃ l r, A*g^m+B+D*29*l = T+D*29*r) (k : Nat) :
    ∃ t l r, m ≤ t ∧ A*g^t+B+D*29^(k+1)*l = T+D*29^(k+1)*r := by
  induction k with
  | zero => obtain ⟨l,r,e⟩ := base; exact ⟨m,l,r,Nat.le_refl _,by simpa using e⟩
  | succ k ih =>
    obtain ⟨t,l,r,ht,he⟩ := ih
    obtain ⟨z,hz⟩ := liftStep D g c h h' k
    let i := inv*(l+28*r)
    obtain ⟨w,hw⟩ := expand _ _ _ _ i hz
    have hg : g%29 = 1 := by
      obtain ⟨v,hv⟩ := h
      rw [hv, show 1+D*29*(c+29*v) = 1+29*(D*(c+29*v)) by grind,
        Nat.add_mul_mod_self_left]
    have hu : (A*g^t*c*inv)%29 = 1 := by
      rw [show A*g^t*c*inv = A*c*inv*g^t by grind, Nat.mul_mod, hi, Nat.pow_mod g, hg]
      simp
    have hq := Nat.mod_add_div (A*g^t*c*inv) 29
    rw [hu] at hq
    let q := A*g^t*c*inv/29
    have hd : r + A*g^t*c*i = l + 29*(r+q*(l+28*r)) := by
      rw [show A*g^t*c*i = A*g^t*c*inv*(l+28*r) by unfold i; rw [Nat.mul_assoc (A*g^t*c)]]
      rw [← hq]
      unfold q
      grind
    refine ⟨t + 29^k*i, 0, r+q*(l+28*r)+A*g^t*(z*i+D*29^k*w), by omega, ?_⟩
    rw [Nat.pow_add, Nat.pow_mul, hw]
    have hh := congrArg (fun x => D*29^(k+1)*x) hd
    simp only [Nat.pow_succ] at he hh ⊢
    grind

set_option exponentiation.threshold 30000
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

private theorem outer₁ : ∃ z : Nat, 3^812 = 1 + 29*29*(15+29*z) :=
  ⟨3^812 / 29^3, by decide +kernel⟩
private theorem outer₂ : ∃ z : Nat, (3^812)^29 = 1 + 29*29^2*(15+29*z) :=
  ⟨(3^812)^29 / 29^4, by decide +kernel⟩
private theorem inner₁ : ∃ z : Nat, 3^84 = 1 + 28*29*(13+29*z) :=
  ⟨3^84 / (28*29^2), by decide +kernel⟩
private theorem inner₂ : ∃ z : Nat, (3^84)^29 = 1 + 28*29^2*(13+29*z) :=
  ⟨(3^84)^29 / (28*29^3), by decide +kernel⟩

private theorem period (k x j : Nat) :
    3^(x + 28*29^(k+1)*j) % 29^(k+1) = 3^x % 29^(k+1) := by
  obtain ⟨z,h⟩ := liftStep _ _ _ outer₁ outer₂ k
  have hp : (3^812)^(29^k) % 29^(k+1) = 1 := by
    rw [h, show 1+29*29^(k+1)*(15+29*z) = 1+29^(k+1)*(29*(15+29*z)) by grind,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    rw [Nat.pow_succ]
    have : 0 < 29^k := Nat.pow_pos (by decide)
    omega
  rw [show 28*29^(k+1) = 812*29^k by rw [Nat.pow_succ]; grind,
    Nat.pow_add, Nat.pow_mul, Nat.pow_mul 3 812, Nat.mul_mod,
    Nat.pow_mod ((3^812)^(29^k)), hp]
  simp

private theorem start (a b m u : Nat) (ha : a%812 = 31) (hb : b%812 = 1) :
    ∃ l r, a*b^m+0+28*29*l = 31+812*u+28*29*r := by
  have h : a*b^m % 812 = 31 := by
    rw [Nat.mul_mod, Nat.pow_mod b m, ha, hb, Nat.one_pow, Nat.mul_one]
  refine ⟨u,a*b^m/812,?_⟩
  have hh := Nat.mod_add_div (a*b^m) 812
  omega

private theorem inner (k m u : Nat) : ∃ t ≥ m,
    ∃ a b, 3^(73+84*t)+28*29^(k+1)*a = 31+812*u+28*29^(k+1)*b := by
  obtain ⟨t,a,b,ht,he⟩ := reach 28 (3^84) 13 (3^73) 0 (31+812*u) 19 m
    inner₁ inner₂ (by decide +kernel) (start _ _ m u (by decide +kernel) (by decide +kernel)) k
  refine ⟨t,ht,a,b,?_⟩
  rw [Nat.pow_add, Nat.pow_mul]
  exact he

private theorem outer (k v : Nat) : ∃ u, (3^(31+812*u)+2)%29^(k+1) = (841*v)%29^(k+1) := by
  obtain ⟨u,l,r,_,hu⟩ := reach 29 (3^812) 15 (3^31) 2 (841*v) 28 0 outer₁ outer₂
    (by decide +kernel) ⟨v,(3^31+2)/841,by rw [Nat.pow_zero, Nat.mul_one, Nat.add_comm (841*v)]⟩ k
  refine ⟨u, ?_⟩
  rw [Nat.pow_add, Nat.pow_mul]
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨29*l,29*r,?_⟩
  rw [show 29*l*29^(k+1) = 29*29^(k+1)*l by ac_rfl,
    show 29*r*29^(k+1) = 29*29^(k+1)*r by ac_rfl, hu]

/-- Every multiple of 841 occurs as a residue at every positive precision,
arbitrarily far along the sequence. -/
theorem residues (k m v : Nat) :
    ∃ n ≥ m, (3^(3^n)+2)%29^(k+1) = (841*v)%29^(k+1) := by
  obtain ⟨u,ho⟩ := outer k v
  obtain ⟨t,ht,a,b,he⟩ := inner k m u
  refine ⟨73+84*t, by omega, ?_⟩
  have hm := congrArg (fun e => 3^e % 29^(k+1)) he
  rw [period, period] at hm
  rw [Nat.add_mod, hm, ← Nat.add_mod, ho]

theorem unbounded (k m : Nat) : ∃ n ≥ m, 29^k ∣ 3^(3^n)+2 := by
  obtain ⟨n,hn,h⟩ := residues k m 0
  refine ⟨n,hn,Nat.dvd_trans (Nat.pow_dvd_pow 29 (Nat.le_succ k)) ?_⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa using h)

/-- Infinitely many terms have each prescribed exact multiplicity at least two. -/
theorem exactMultiplicity (k m : Nat) :
    ∃ n ≥ m, 29^(k+2) ∣ 3^(3^n)+2 ∧ ¬ 29^(k+3) ∣ 3^(3^n)+2 := by
  obtain ⟨n,hn,h⟩ := residues (k+2) m (29^k)
  have hp : 0 < 29^(k+2) := Nat.pow_pos (by decide)
  have hl : 29^(k+2) < 29^(k+3) := by rw [Nat.pow_succ 29 (k+2)]; omega
  rw [show 841*29^k = 29^(k+2) by rw [Nat.pow_add, Nat.mul_comm],
      Nat.mod_eq_of_lt hl] at h
  refine ⟨n,hn,?_,?_⟩
  · apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 29 (Nat.le_succ (k+2))), h, Nat.mod_self]
  · intro hd
    exact (Nat.ne_of_gt hp) (h.symm.trans (Nat.mod_eq_zero_of_dvd hd))

/-- Squarefreeness spelled out for positive naturals. -/
theorem refutation : ¬ ∀ n d : Nat, d^2 ∣ 3^(3^n)+2 → d ≤ 1 := by
  obtain ⟨n,_,hd⟩ := unbounded 2 0
  intro h
  exact (by decide : ¬ (29 : Nat) ≤ 1) (h n 29 hd)

end Tower
#print axioms Tower.residues
#print axioms Tower.unbounded
#print axioms Tower.exactMultiplicity
#print axioms Tower.refutation
