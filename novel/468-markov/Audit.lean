import Realize
import First
import Gap
import Glue
import Decode
import Reverse
import Mixed
import Fourth
import Levels

open Markov

-- Expand the definitions independently in the target.
example {a b c d m p n : Nat}
    (hp : 1 < p ∧ ∀ r, r ∣ p → r = 1 ∨ r = p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : p^n ∣ 3*m-2)
    (large : 3*m-2 ≤ 5*p^n ∨ 4*(3*m-2) ≤ 15*min a c*p^n)
    (h : 0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m = 3*m*a*b)
    (g : 0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m = 3*m*c*d) :
    a = c ∧ b = d :=
  unique_scaled hp hp2 hn hd large h g

private def trial (p : Nat) : Nat → Bool
  | 0 => true
  | k+1 => p % (k+2) != 0 && trial p k

private theorem test {p k : Nat} (h : trial p k = true) {d : Nat}
    (lo : 2 ≤ d) (hi : d ≤ k+1) : ¬ d ∣ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp [trial] at h
    by_cases e : d = k+2
    · subst d
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 (by omega)

private theorem certify {p k : Nat} (hp : 1 < p) (hs : p < (k+2)*(k+2))
    (h : trial p k = true) : Prime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  obtain ⟨e,he⟩ := hd
  have pd : 0 < d := by cases d <;> simp_all
  have pe : 0 < e := by cases e <;> simp_all
  by_cases a : d = 1
  · exact .inl a
  by_cases b : e = 1
  · simp_all
  have hd' : k+2 ≤ d := by
    apply Nat.le_of_not_gt
    intro lt
    exact test h (d := d) (by omega) (by omega) ⟨e,he⟩
  have he' : k+2 ≤ e := by
    apply Nat.le_of_not_gt
    intro lt
    exact test h (d := e) (by omega) (by omega) ⟨d, by rw [Nat.mul_comm, ← he]⟩
  have := Nat.mul_le_mul hd' he'
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem instanceFive {a b : Nat} (h : Triple a b 13782649) : a = 34 ∧ b = 135137 :=
  unique (p := 8269589) (n := 1)
    (certify (k := 2875) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) h (by unfold Triple; decide)

#print axioms Markov.unique
#print axioms Markov.unique_scaled
#print axioms instanceFive

example {a b c d m p r n k f g : Nat}
    (hp : 1 < p ∧ ∀ t, t ∣ p → t = 1 ∨ t = p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : 1 < r ∧ ∀ t, t ∣ r → t = 1 ∨ t = r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (small : 8*(Nat.lcm f g)^4 < m)
    (h : 0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m = 3*m*a*b)
    (j : 0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m = 3*m*c*d) :
    a = c ∧ b = d :=
  unique_coupled hp hp2 hn hr hr2 hk hm ht small h j

set_option maxRecDepth 64000 in
set_option maxHeartbeats 16000000 in
theorem instanceCoupled {a b : Nat} (h : Triple a b 48928105) : a = 433 ∧ b = 37666 :=
  unique_coupled (p := 11291101) (r := 146784317) (n := 1) (k := 1) (f := 13) (g := 1)
    (certify (k := 3360) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide)
    (certify (k := 12116) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide) h (by unfold Triple; decide)

#print axioms Markov.collision_bound
#print axioms Markov.unique_coupled
#print axioms instanceCoupled

private theorem prime_eq {p t : Nat} (hp : Prime p) (ht : Prime t) (h : p ∣ t) : p = t :=
  (ht.2 p h).resolve_left (by have := hp.1; omega)

/-- A real Markov triple outside the coupled size test for every choice of powers. -/
theorem coverage_limit : Triple 1 10946 28657 ∧
    ∀ p r n k f g : Nat, Prime p → Prime r → 0 < n → 0 < k →
    3*28657-2 = p^n*f → 3*28657+2 = r^k*g → 28657 ≤ 8*(Nat.lcm f g)^4 := by
  refine ⟨by unfold Triple; decide, ?_⟩
  intro p r n k f g _ hr _ hk hm ht
  have rd : r ∣ 149*577 := by
    have h : r ∣ r^k := by simpa using Nat.pow_dvd_pow r (show 1 ≤ k from hk)
    exact Nat.dvd_trans h ⟨g,ht⟩
  have casesR : r = 149 ∨ r = 577 :=
    (splitPrime hr rd).imp
      (prime_eq hr (certify (k := 12) (by decide) (by decide) (by decide +kernel)))
      (prime_eq hr (certify (k := 24) (by decide) (by decide) (by decide +kernel)))
  have one : k = 1 := by
    by_cases h : 2 ≤ k
    · have bad : r^2 ∣ 149*577 := Nat.dvd_trans (Nat.pow_dvd_pow r h) ⟨g,ht⟩
      exfalso
      rcases casesR with rfl|rfl <;> revert bad <;> decide
    · omega
  subst k
  have big : 149 ≤ g := by rcases casesR with rfl|rfl <;> simp at ht <;> omega
  have pos : 0 < f := by
    by_cases e : f = 0
    · subst f; simp at hm
    · omega
  have large := Nat.le_trans big (Nat.le_of_dvd (Nat.lcm_pos pos (by omega)) (Nat.dvd_lcm_right f g))
  exact Nat.le_trans (by decide : 28657 ≤ 8*149^4) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left large 4))

#print axioms coverage_limit

-- Independent expansion of the three factorizations and both triples.
example {a b c d m p r n k f g s e h : Nat}
    (hp : 1 < p ∧ ∀ t, t ∣ p → t = 1 ∨ t = p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : 1 < r ∧ ∀ t, t ∣ r → t = 1 ∨ t = r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (hs : 1 < s ∧ ∀ t, t ∣ s → t = 1 ∨ t = s) (hs2 : 2 < s) (he : 0 < e)
    (sm : m = s^e*h) (large : (Nat.lcm f g)^2*h^4 ≤ m)
    (left : 0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m = 3*m*a*b)
    (right : 0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m = 3*m*c*d) :
    a = c ∧ b = d :=
  unique_cofactors hp hp2 hn hr hr2 hk hm ht hs hs2 he sm large left right

theorem close_previous_escape {a b : Nat} (h : Triple a b 28657) :
    a = 1 ∧ b = 10946 :=
  unique_cross (s := 28657) (e := 1) (h := 1)
    (certify (k := 169) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by simp; omega) h coverage_limit.1

set_option maxRecDepth 96000 in
set_option maxHeartbeats 24000000 in
theorem joint_example {a b : Nat} (h : Triple a b 111242465) :
    a = 29 ∧ b = 1278818 :=
  unique_cofactors (p := 990289) (r := 333727397) (s := 22248493)
    (n := 1) (k := 1) (e := 1) (f := 337) (g := 1) (h := 5)
    (certify (k := 996) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide)
    (certify (k := 18270) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide)
    (certify (k := 4717) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) h (by unfold Triple; decide)

example : 111242465 ≤ 8*337^4 ∧ 22248493 ≤ 5*337^3 ∧ 337^2*5^4 ≤ 111242465 := by
  decide

#print axioms Markov.collision_three
#print axioms Markov.unique_three
#print axioms Markov.cross_bound
#print axioms Markov.unique_cross
#print axioms Markov.collision_cofactors
#print axioms Markov.unique_cofactors
#print axioms close_previous_escape
#print axioms joint_example

-- A real maximum for which every eligible choice misses all three size tests.
theorem size_escape : Triple 1 75025 196418 ∧
    ∀ r s k e f g h : Nat, Prime r → Prime s → 2 < r → 2 < s → 0 < k → 0 < e →
      0 < f → 3*196418+2 = r^k*g → 196418 = s^e*h →
      196418 ≤ 8*(Nat.lcm f g)^4 ∧ s^e ≤ 5*(Nat.lcm f g)^3 ∧
      196418 < (Nat.lcm f g)^2*h^4 ∧ 4*196418 < h^2 := by
  refine ⟨by unfold Triple; decide, ?_⟩
  intro r s k e f g h hr hs hr2 hs2 hk he hf ht hm
  have rd : r ∣ 8*(73*1009) := Nat.dvd_trans
    (by simpa using Nat.pow_dvd_pow r (show 1 ≤ k from hk) : r ∣ r^k) ⟨g,ht⟩
  have sd : s ∣ 2*(17*(53*109)) := Nat.dvd_trans
    (by simpa using Nat.pow_dvd_pow s (show 1 ≤ e from he) : s ∣ s^e) ⟨h,hm⟩
  have rr : r = 73 ∨ r = 1009 := by
    rcases splitPrime hr rd with d|d
    · have nd : ¬r ∣ 2 := fun z => by have := Nat.le_of_dvd (by decide) z; omega
      have four := (splitPrime hr (show r ∣ 2*4 from d)).resolve_left nd
      exact False.elim (nd ((splitPrime hr (show r ∣ 2*2 from four)).resolve_left nd))
    exact (splitPrime hr d).imp
      (prime_eq hr (certify (k := 8) (by decide) (by decide) (by decide +kernel)))
      (prime_eq hr (certify (k := 31) (by decide) (by decide) (by decide +kernel)))
  have ss : s = 17 ∨ s = 53 ∨ s = 109 := by
    rcases splitPrime hs sd with d|d
    · have := Nat.le_of_dvd (by decide) d; omega
    rcases splitPrime hs d with t|t
    · exact Or.inl (prime_eq hs (certify (k := 4) (by decide) (by decide) (by decide +kernel)) t)
    exact Or.inr ((splitPrime hs t).imp
      (prime_eq hs (certify (k := 7) (by decide) (by decide) (by decide +kernel)))
      (prime_eq hs (certify (k := 10) (by decide) (by decide) (by decide +kernel))))
  have keq : k = 1 := by
    by_cases bad : 2 ≤ k
    · have z : r^2 ∣ 589256 := Nat.dvd_trans (Nat.pow_dvd_pow r bad) ⟨g,ht⟩
      exfalso; rcases rr with rfl|rfl <;> revert z <;> decide
    omega
  have eeq : e = 1 := by
    by_cases bad : 2 ≤ e
    · have z : s^2 ∣ 196418 := Nat.dvd_trans (Nat.pow_dvd_pow s bad) ⟨h,hm⟩
      exfalso; rcases ss with rfl|rfl|rfl <;> revert z <;> decide
    omega
  subst k; subst e
  have bg : 584 ≤ g := by rcases rr with rfl|rfl <;> simp at ht <;> omega
  have bh : 1802 ≤ h := by rcases ss with rfl|rfl|rfl <;> simp at hm <;> omega
  have bl := Nat.le_trans bg (Nat.le_of_dvd (Nat.lcm_pos hf (by omega)) (Nat.dvd_lcm_right f g))
  have := Nat.pow_le_pow_left bl 4
  have := Nat.pow_le_pow_left bl 3
  have := Nat.pow_le_pow_left bh 2
  have := Nat.mul_le_mul (Nat.pow_le_pow_left bl 2) (Nat.pow_le_pow_left bh 4)
  rw [Nat.pow_one]
  omega

#print axioms size_escape

theorem kill196418 {a b : Nat} (h : Triple a b 196418) : a = 1 ∧ b = 75025 :=
  resolve196418 size_escape.1
    (certify (k := 4) (by decide) (by decide) (by decide +kernel))
    (certify (k := 7) (by decide) (by decide) (by decide +kernel))
    (certify (k := 10) (by decide) (by decide) (by decide +kernel)) h

example {a b : Nat} (ha : 0 < a) (ab : a ≤ b) (bm : b ≤ 196418)
    (eq : a*a+b*b+196418*196418 = 3*196418*a*b) : a = 1 ∧ b = 75025 :=
  kill196418 ⟨ha,ab,bm,eq⟩

example :
    (∀ m a b c d : Nat,
      (0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m = 3*m*a*b) →
      (0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m = 3*m*c*d) → a = c ∧ b = d) ↔
    (∀ m : Nat, 2 ≤ m → ∀ t u, Pass m t → Pass m u → (m:Int)*m ∣ t-u) :=
  first_hit_reduction

#print axioms Markov.no_signed_box
#print axioms kill196418
#print axioms Markov.triple_iff_root
#print axioms Markov.same_slope_iff
#print axioms Markov.first_exists
#print axioms Markov.hit_ray
#print axioms Markov.first_test
#print axioms Markov.first_hit_reduction

theorem gap_example {a b : Nat} (h : Triple a b 205272962) : a=1325 ∧ b=51641 :=
  unique_gap3 (p := 122041) (n := 1) (h := 1682) (k := 12996)
    (certify (k := 349) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by unfold Gap3; decide)
    h (by unfold Triple; decide)

-- Ignoring the residue of xy would leave this candidate in the interval.
example : (3*205272962+2)*12997 ≤ 1682^4 ∧
    1682^4 ≤ 3*205272962*12997+12997^2+1 := by decide

theorem gap_example_two {a b : Nat} (h : Triple a b 298045301) : a=233 ∧ b=426389 :=
  unique_gap3 (p := 184777) (n := 1) (h := 1613) (k := 7569)
    (certify (k := 430) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by unfold Gap3; decide)
    h (by unfold Triple; decide)

theorem gap_roots {t u : Int} (pt : Pass 205272962 t) (pu : Pass 205272962 u) :
    (205272962 : Int)*205272962 ∣ t-u := by
  obtain ⟨rt,a,b,st⟩ := (active_iff (by decide : 2 ≤ 205272962) t).mp
    ((pass_iff (by decide) t).mp pt)
  obtain ⟨ru,c,d,su⟩ := (active_iff (by decide : 2 ≤ 205272962) u).mp
    ((pass_iff (by decide) u).mp pu)
  have := gap_example (of_root rt st)
  have := gap_example (of_root ru su)
  exact (same_slope_iff rt st ru su).mpr (by omega)

example {m : Nat} {t u : Int} (hm : 2 ≤ m) (pt : Pass m t) (pu : Pass m u)
    (ne : ¬(m:Int)*m ∣ t-u) :
    ∃ A B : Nat, A*B=m*m ∧ 0 < A ∧ 0 < B ∧ Nat.gcd A B ∣ 4 ∧
      (A:Int) ∣ t-u ∧ (B:Int) ∣ t+u-3*m ∧
      (∃ x y : Int, 0 < x ∧ 0 < y ∧ x*x+y*y+3*m*x*y = (A:Int)*A) ∧
      (∃ x y : Int, 0 < x ∧ 0 < y ∧ x*x+y*y+3*m*x*y = (B:Int)*B) :=
  paired_norms hm pt pu ne

#print axioms Markov.paired_norms
#print axioms Markov.squares_iff
#print axioms Markov.pass_gap
#print axioms Markov.exclude_pair
#print axioms Markov.unique_power
#print axioms Markov.unique_gap3
#print axioms gap_example
#print axioms gap_example_two
#print axioms gap_roots
#print axioms Markov.pass_spacing

-- Expand the two norm equations, scaling, inverse coordinates and ordering
-- independently of the definitions used by the proof.
example {m : Nat} (hm : 2 ≤ m) :
    (∃ A B x y z w : Int, 0 < A ∧ 0 < B ∧ A*B=(m:Int)*m ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      x*x+y*y+3*m*x*y=B*B ∧ z*z+w*w+3*m*z*w=A*A ∧
      let f := A*y+B*z
      let g := B*w+A*x
      let p := (3*m*f+2*g)/(9*(m:Int)*m-4)
      let q := (3*m*g+2*f)/(9*(m:Int)*m-4)
      0 < p ∧ p ≤ q ∧ q+B*z ≤ m*p ∧
      3*m*p-2*q=f ∧ 3*m*q-2*p=g ∧
      ∃ i j : Int, i*p+j*((m:Int)*m)=1) ↔
    (∃ a b c d : Nat,
      (0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m=3*m*a*b) ∧
      (0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m=3*m*c*d) ∧
      ¬(a=c ∧ b=d)) := paired_iff_collision hm

-- Repeating (1,2,5) preserves the norms and cross divisibility.
-- The strict orientation is essential.
theorem diagonal_control :
    N 5 3 11 = 625 ∧ N 5 0 25 = 625 ∧ (25:Int) ∣ 0*11 ∧ ¬Joint 5 1 2 2 4 := by
  refine ⟨by unfold N; decide,by unfold N; decide,by decide,?_⟩
  intro h
  exact Nat.lt_irrefl 2 h.gap

#print axioms Markov.det_forced
#print axioms Markov.recover
#print axioms Markov.joint_iff
#print axioms Markov.assemble
#print axioms Markov.paired_iff_collision
#print axioms Markov.paired_iff_two_pass
#print axioms diagonal_control

example {m : Nat} (hm : 2 ≤ m) :
    Single m ↔ ∃ a b c d : Nat,
      (0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m=3*m*a*b) ∧
      (0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m=3*m*c*d) ∧
      ¬(a=c ∧ b=d) := single_iff_collision hm

#print axioms Markov.unpack
#print axioms Markov.balanced_impossible
#print axioms Markov.single_iff_paired
#print axioms Markov.single_iff_collision
#print axioms Markov.single_iff_two_pass

example {m : Nat} (hm : 2 ≤ m) :
    Scan m ↔ ∃ a b c d : Nat,
      (0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m=3*m*a*b) ∧
      (0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m=3*m*c*d) ∧
      ¬(a=c ∧ b=d) := scan_iff_collision hm

#print axioms Markov.mate_exact
#print axioms Markov.reverse_exact
#print axioms Markov.seedOfTest
#print axioms Markov.scan_iff_paired
#print axioms Markov.scan_iff_collision
#print axioms Markov.scan_iff_two_pass
#print axioms Markov.chain_impossible
#print axioms Markov.no_chain_link
#print axioms Markov.norms_without_link
#print axioms Markov.reject41693

example {m : Nat} (hm : 2 ≤ m) :
    Packet m ↔ ∃ a b c d : Nat,
      (0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m=3*m*a*b) ∧
      (0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m=3*m*c*d) ∧
      ¬(a=c ∧ b=d) := packet_iff_collision hm

#print axioms Markov.assembleExact
#print axioms Markov.link_mixed
#print axioms Markov.mixed_quotients
#print axioms Markov.unique_sign
#print axioms Markov.crossed_rejected
#print axioms Markov.packet_iff_collision
#print axioms Markov.packet_iff_scan
#print axioms Markov.link_separation

example {a b c d m : Nat} (hm : 2 ≤ m)
    (h : 0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m=3*m*a*b)
    (g : 0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m=3*m*c*d)
    (l : 3*((a:Int)*a*(a*a)) ≤ m ∧
      (m:Int) ≤ 3*((9*(a*a)-3)*(9*(a*a)-3)))
    (r : 3*((c:Int)*c*(c*c)) ≤ m ∧
      (m:Int) ≤ 3*((9*(c*c)-3)*(9*(c*c)-3))) : a=c ∧ b=d :=
  unique_band hm h g l r

theorem band_example {a b : Nat} (h : Triple a b 4434764269) (l : Band 4434764269 a) :
    a=89 ∧ b=16609837 :=
  unique_band (by decide) h (by unfold Triple; decide) l (by unfold Band; decide)

#print axioms Markov.fourth_identity
#print axioms Markov.fourth_steps
#print axioms Markov.fourth_order
#print axioms Markov.fourth_gap
#print axioms Markov.product_gap
#print axioms Markov.scaled_gap
#print axioms Markov.packet_bounds
#print axioms Markov.collision_fourth
#print axioms Markov.unique_band
#print axioms band_example

#print axioms Markov.score_sign
#print axioms Markov.entry_separates
#print axioms Markov.entry_mod
#print axioms Markov.entry_test
#print axioms Markov.shell_iff
#print axioms Markov.unique_entry
#print axioms Markov.unique_shell

example {a b : Nat} (h : Triple a b 51641) (l : Shell 51641 a 5) :
    a=13 ∧ b=1325 :=
  unique_shell (by decide) h (by unfold Triple; decide) l (by unfold Shell score; decide)

example : ¬ Band 51641 13 := by unfold Band; decide

example {a b : Nat} (h : Triple a b 1405695061) (l : Shell 1405695061 a 13) :
    a=34 ∧ b=13782649 :=
  unique_shell (by decide) h (by unfold Triple; decide) l (by unfold Shell score; decide)

example : ¬ Band 1405695061 34 := by unfold Band; decide

#print axioms Markov.entry_bound
#print axioms Markov.shell_complete

example {a b c d m : Nat} (hm : 2 ≤ m)
    (h : Triple a b m) (g : Triple c d m)
    (l : entry a b m ≤ 28) (r : entry c d m ≤ 28) :
    a=c ∧ b=d := unique_below29 hm h g (by omega) (by omega)

example {a b : Nat} (h : Triple a b 51641) (l : score 51641 ((a:Int)*a) 29 < 0) :
    a=13 ∧ b=1325 :=
  unique_score29 (by decide) h (by unfold Triple; decide) l (by unfold score; decide)

#print axioms Markov.entry_realized
#print axioms Markov.small_entry
#print axioms Markov.shifts
#print axioms Markov.unique_below29
#print axioms Markov.unique_score29
