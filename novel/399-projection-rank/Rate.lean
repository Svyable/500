import Lower

/-!
A finite comparison of unrestricted trifference with relative distance > 1/30.
The constants are explicit so this step needs no analytic limit library.
-/
namespace ProofAtlas500.Trifference
open Finset

private def cap (t : ℕ) := 243 * (81^2)^t

private theorem small_ball (n : ℕ) : (ball n (n/30)).card ≤ cap (n/60) := by
  let t := n/60
  let q := n/30
  let r := n%30
  have hq : q ≤ 2*t + 1 := by unfold q t; omega
  have hnr : n = 30*q + r := by unfold q r; omega
  have hr : r ≤ 29 := by unfold r; omega
  have endpiece : 30^r ≤ 3*29^r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 30^(29-r) from Nat.pow_pos (by decide))
    rw [← pow_add, Nat.add_sub_of_le hr]
    calc
      30^29 ≤ 3 * 29^29 := by decide
      _ = (3*29^r)*29^(29-r) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have h : (ball n q).card ≤ 81^q * 3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 29^(n-q) from Nat.pow_pos (by decide))
    calc
      _ ≤ 30^n := volume n q 29 (by decide)
      _ = (30^30)^q * 30^r := by rw [← pow_mul, ← pow_add, ← hnr]
      _ ≤ (81*29^29)^q * (3*29^r) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) q) endpiece
      _ = 81^q * 3 * 29^(n-q) := by
        rw [mul_pow, show n-q = 29*q + r by omega, pow_add, pow_mul]
        ring
  apply h.trans
  apply (Nat.mul_le_mul_right 3 (Nat.pow_le_pow_right (by decide : 0 < 81) hq)).trans
  change 81^(2*t+1) * 3 ≤ 243 * (81^2)^t
  rw [pow_succ, pow_mul]
  exact le_of_eq (by ring)

private theorem growth (t s : ℕ) (ht : 25*(11+s) ≤ t) :
    2 * (4 * 2^s * cap t)^2 * 25^(15*t) ≤ 81^(15*t) := by
  let a := 81^4 * 25^15
  let b := 81^15
  have step : 4 * a^25 ≤ b^25 := by decide
  have bnd : 4^(11+s) * a^t ≤ b^t := by
    let r := t - 25*(11+s)
    have e : t = 25*(11+s)+r := by unfold r; omega
    rw [e, pow_add a, pow_add b, ← mul_assoc, pow_mul a, ← mul_pow, pow_mul b]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left step _) (Nat.pow_le_pow_left (by decide) _)
  calc
    _ = (32*243^2)*4^s * a^t := by
      unfold a cap
      rw [mul_pow (81^4), pow_mul 25, ← pow_mul 81 4, ← pow_mul 81 2,
        show 4^s = (2^s)^2 by rw [← pow_mul, mul_comm s, pow_mul]; rfl]
      rw [show 4*t = 2*t*2 by omega, pow_mul 81 (2*t)]
      ring
    _ ≤ 4^(11+s)*a^t := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ _ := by rw [pow_mul 81]; exact bnd

/-- The distance-restricted optimum loses at most a 2^(-s) fraction of
the unrestricted optimum. B may come from a different code when C is small. -/
theorem rate_transfer {n s : ℕ} (hn : 16500 + 1500*s ≤ n) (C : Finset (Word n))
    (hC : Trifferent C) :
    ∃ B : Finset (Word n), Trifferent B ∧ Separated B (n/30) ∧
      2^s * C.card ≤ (2^s+1) * B.card := by
  let t := n/60
  let L := cap t
  have hl : 243 ≤ L := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hpow : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  have hL : (ball n (n/30)).card ≤ L := small_ball n
  have hg := growth t s (by unfold t; omega)
  obtain ⟨A,hA,hsize⟩ := lower (n := n) (by unfold t; omega)
    (by change 6 ≤ 4 * 2^s * L; nlinarith) hg
  obtain ⟨B,_,hB,hsep,hb⟩ := expurgate hA (n/30)
  obtain ⟨D,_,hD,hdist,hd⟩ := expurgate hC (n/30)
  have large : 2^s * (ball n (n/30)).card ≤ B.card := by
    change 4 * 2^s * L ≤ 2*A.card at hsize
    nlinarith
  by_cases he : B.card ≤ D.card
  · exact ⟨D,hD,hdist,by nlinarith⟩
  · exact ⟨B,hB,hsep,by nlinarith⟩

/-- Rational exponential upper bounds up to a constant factor, starting
at any sufficiently large length. The predicate selects the code class. -/
def Bound (P : ∀ n, Finset (Word n) → Prop) (a b : ℕ) : Prop :=
  ∃ K N : ℕ, ∀ n ≥ N, ∀ C : Finset (Word n), Trifferent C → P n C →
    C.card * b^n ≤ K * a^n

def free (_n : ℕ) (_C : Finset (Word _n)) := True

private theorem restrict {P : ∀ n, Finset (Word n) → Prop} {a b : ℕ} :
    Bound free a b → Bound P a b := by
  rintro ⟨c,N,h⟩
  exact ⟨c,N, fun n hn C hc _ => h n hn C hc trivial⟩

/-- The same rational exponential upper bounds, including the boundary. -/
theorem same_rate (a b : ℕ) :
    Bound free a b ↔ Bound (fun n C => Separated C (n/30)) a b := by
  refine ⟨restrict, ?_⟩
  rintro ⟨c,N,h⟩
  refine ⟨2*c, max N 16500, ?_⟩
  intro n hn C hc _
  obtain ⟨B,hb,hd,he⟩ := rate_transfer (s := 0) (by omega) C hc
  simp only [pow_zero, one_mul] at he
  calc
    _ ≤ (2*B.card) * b^n := Nat.mul_le_mul_right _ he
    _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (h n (by omega) B hb hd)

private theorem mono_weight {n p q i j : ℕ} (hp : p ≤ q) (hi : i ≤ j) (hj : j ≤ n) :
    p^j * q^(n-j) ≤ p^i * q^(n-i) := by
  have e : n-i = (j-i) + (n-j) := by omega
  rw [e, pow_add, ← mul_assoc]
  conv_lhs => lhs; rw [← Nat.add_sub_of_le hi, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

private theorem weighted (n r p q : ℕ) (hp : p ≤ q) (hr : r ≤ n) :
    (ball n r).card * (p^r * q^(n-r)) ≤ (p+q)^n := by
  let I : Finset (Fin n) := univ
  have size : I.card = n := by simp [I]
  have h := prod_add (fun _ => p) (fun _ => q) I
  simp only [prod_const, size] at h
  rw [h, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (show ball n r ⊆ I.powerset from filter_subset _ _))
  refine sum_le_sum fun U hu => ?_
  obtain ⟨hu, hU⟩ := mem_filter.mp hu
  rw [card_sdiff_of_subset (mem_powerset.mp hu), size]
  exact mono_weight hp hU hr

/-- Integer entropy test. The certificate only involves the chosen constants. -/
theorem entropy_test {p q a b : ℕ} (hp : p ≤ q) (hq : 0 < q)
    (cert : ((p+q)*b)^(p+q) ≤ a^(p+q) * (p^p*q^q)) (n : ℕ) :
    (ball n (p*n/(p+q))).card * b^n ≤ a^n := by
  let d := p+q
  let r := p*n/d
  have hd : 0 < d := by unfold d; omega
  have hr : r ≤ n := by
    exact Nat.div_le_of_le_mul (by unfold d; nlinarith)
  have he : r*d ≤ p*n := Nat.div_mul_le_self _ _
  have hq' : q*n = n*d-p*n := by unfold d; rw [mul_add, mul_comm n p, mul_comm n q]; omega
  have hw : (p^p*q^q)^n ≤ (p^r*q^(n-r))^d := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.sub_mul, hq']
    apply mono_weight hp he
    unfold d
    nlinarith
  have hpos : 0 < p^p*q^q := by
    apply Nat.mul_pos _ (Nat.pow_pos hq)
    by_cases h : p = 0
    · simp [h]
    · exact Nat.pow_pos (by omega)
  have hw' := (Nat.pow_pos hpos (n := n)).trans_le hw
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply Nat.le_of_mul_le_mul_right _ hw'
  change ((ball n r).card*b^n)^d * (p^r*q^(n-r))^d ≤ (a^n)^d * _
  rw [← mul_pow, mul_right_comm _ (b^n)]
  calc
    _ ≤ ((p+q)^n*b^n)^d := Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (weighted n r p q hp hr)) _
    _ = (((p+q)*b)^d)^n := by rw [← mul_pow, ← pow_mul, mul_comm n, pow_mul]
    _ ≤ (a^d * (p^p*q^q))^n := Nat.pow_le_pow_left cert _
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul a, mul_comm d n, pow_mul]
      exact Nat.mul_le_mul_left _ hw

def far (n : ℕ) (C : Finset (Word n)) := Separated C (7*n/50)

/-- For any target base at least 1.49925, it suffices to work at
relative distance strictly above 14 percent. -/
theorem far_iff {a b : ℕ} (hb : 5997*b ≤ 4000*a) :
    Bound free a b ↔ Bound far a b := by
  refine ⟨restrict, ?_⟩
  rintro ⟨c,N,h⟩
  refine ⟨c+1,N,?_⟩
  intro n hn C hc _
  obtain ⟨B,_,ht,hs,he⟩ := expurgate hc (7*n/50)
  have bv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
    entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
  have hv : (ball n (7*n/50)).card * b^n ≤ a^n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4000) (n := n))
    rw [← mul_assoc, mul_comm (4000^n), ← mul_pow 4000]
    apply (Nat.mul_le_mul_right _ bv).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hb n
  rw [add_mul, one_mul]
  exact (Nat.mul_le_mul_right _ he).trans (by rw [add_mul]; exact Nat.add_le_add (h n hn B ht hs) hv)

/-- A uniform exponential improvement on the Elias base. -/
def BeatsElias (P : ∀ n, Finset (Word n) → Prop) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ 2*a < 3*b ∧ Bound P a b

/-- Exact reduction of the strict exponential improvement problem. -/
theorem beats_iff : BeatsElias free ↔ BeatsElias far := by
  constructor
  · rintro ⟨a,b,hb,he,h⟩
    exact ⟨a,b,hb,he,restrict h⟩
  · rintro ⟨a,b,hb,he,h⟩
    by_cases ha : 5997*b ≤ 4000*a
    · exact ⟨a,b,hb,he,(far_iff ha).mpr h⟩
    refine ⟨5997,4000,by decide,by decide,(far_iff (by decide)).mpr ?_⟩
    obtain ⟨c,N,hc⟩ := h
    refine ⟨c,N,?_⟩
    intro n hn C ht hf
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
    rw [mul_right_comm, mul_assoc c, ← mul_pow]
    apply (Nat.mul_le_mul_right _ (hc n hn C ht hf)).trans
    rw [mul_assoc, ← mul_pow, mul_comm a, mul_comm 5997 b]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

#print axioms rate_transfer
#print axioms same_rate
#print axioms entropy_test
#print axioms far_iff
#print axioms beats_iff
end ProofAtlas500.Trifference
