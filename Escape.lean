/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace Escape
open Nat

def U (n : ℕ) : Prop := Odd n ∧ ¬ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k + p

def Ray (a d n : ℕ) : Prop := ∃ j, n = a + d * j

-- Target: for each d > 0 a whole ray in U at -1 mod d, where no ray
-- of step dividing d can stay inside U.
private def X (i : ℕ) : ℕ := 2 ^ (2 ^ i)

private lemma sq (i : ℕ) : X (i+1) = X i ^ 2 := by
  unfold X
  rw [pow_succ 2 i, pow_mul]

private lemma liftPow {i j q : ℕ} (h : i ≤ j)
    (e : X i ^ 3 ≡ 1 [MOD q]) : X j ^ 3 ≡ 1 [MOD q] := by
  induction j, h using Nat.le_induction with
  | base => exact e
  | succ j _ ih =>
    rw [sq, ← pow_mul, Nat.mul_comm, pow_mul]
    simpa using ih.pow 2

private lemma diffSq {z : ℕ} (hz : 1 ≤ z) : z^2 - 1 = (z-1)*(z+1) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hz
  rw [ht, Nat.add_sub_cancel_left, show (1+t)^2 = t*(1+t+1)+1 by ring, Nat.add_sub_cancel]

private lemma nextCube {i q : ℕ} (h : q ∣ X i ^ 3 + 1) : X (i+1)^3 ≡ 1 [MOD q] := by
  rw [sq, ← pow_mul, Nat.mul_comm, pow_mul]
  symm
  apply (modEq_iff_dvd' (by unfold X; exact Nat.succ_le_of_lt (by positivity))).mpr
  rw [diffSq (by unfold X; exact Nat.succ_le_of_lt (by positivity))]
  exact dvd_mul_of_dvd_right h _

private lemma seed (i : ℕ) (hi : 0 < i) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧
    q ∣ X i ^ 3 + 1 ∧ X (i+1) ^ 3 ≡ 1 [MOD q] ∧ ¬ X (i+1) ≡ 1 [MOD q] := by
  let x := X i
  have hx : 2 ≤ x := Nat.le_self_pow (by positivity) _
  have h : x ≤ x^2 := by nlinarith
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (show x^2 - x + 1 ≠ 1 by
    have : x < x^2 := by nlinarith
    omega)
  have fac : q ∣ x^3+1 := by
    have eq : x^3+1 = (x^2-x+1)*(x+1) := by
      have aux := Nat.sub_add_cancel h
      nlinarith [congrArg (· * (x+1)) aux]
    rw [eq]
    exact dvd_mul_of_dvd_left hdiv _
  have oddq : q ≠ 2 := by
    intro he
    have hd : 2 ∣ x^3 := dvd_pow (dvd_pow (dvd_refl 2) (by positivity : 2^i ≠ (0:ℕ))) (by decide)
    rw [he] at fac
    omega
  have not3 : q ≠ 3 := by
    intro he
    rw [he] at hdiv
    have e : x ≡ 1 [MOD 3] := by
      unfold x X
      rw [show 2 ^ i = 2 * 2 ^ (i-1) by
        rw [← pow_succ', show (i-1).succ = i by omega], pow_mul]
      simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (2^(i-1))
    have aux : x^2 + 1 ≡ x [MOD 3] := by
      symm
      apply (modEq_iff_dvd' (by omega)).2
      rwa [show x^2+1-x = x^2-x+1 by omega]
    have bad := ((e.pow 2).add_right 1).symm.trans (aux.trans e)
    exact (by decide : ¬ (1:ℕ)^2+1 ≡ 1 [MOD 3]) bad
  refine ⟨q,hq,oddq,not3,fac,?_,?_⟩
  · exact nextCube fac
  · rw [sq]
    intro he
    have aux : x^2 + 1 ≡ x [MOD q] := by
      symm
      apply (modEq_iff_dvd' (by omega)).2
      rwa [show x^2+1-x = x^2-x+1 by omega]
    have e : x ≡ 2 [MOD q] := aux.symm.trans (he.add_right 1)
    have bad := (e.pow 2).symm.trans he
    have hh : q ∣ 3 := bad.symm.dvd'
    exact not3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hh |>.resolve_left hq.ne_one)

private lemma stable (d : ℕ) (hd : 0 < d) :
    ∃ i, 0 < i ∧ ∀ j ≥ i, ∀ q, q.Prime → q ∣ X j ^ 3 + 1 → ¬ q ∣ d := by
  let g (i : ℕ) := gcd d (X i ^ 3 - 1)
  classical
  have ex : ∃ z, ∃ i, 0 < i ∧ d - g i = z := ⟨_,1,by decide,rfl⟩
  obtain ⟨i,hi,heq⟩ := Nat.find_spec ex
  have hmax (j : ℕ) (hj : 0 < j) : g j ≤ g i := by
    have hh := Nat.find_min' ex (show ∃ k, 0 < k ∧ d - g k = d - g j from ⟨j,hj,rfl⟩)
    have : g j ≤ d := Nat.le_of_dvd hd (gcd_dvd_left _ _)
    omega
  refine ⟨i,hi,?_⟩
  intro j hj q hq hf hqd
  have xp (k : ℕ) : 1 ≤ X k ^ 3 := by unfold X; exact Nat.succ_le_of_lt (by positivity)
  have old : X i ^ 3 ≡ 1 [MOD g i] :=
    ((modEq_iff_dvd' (xp i)).mpr (gcd_dvd_right _ _)).symm
  have dv : g i ∣ g (j+1) := dvd_gcd (gcd_dvd_left _ _)
    (liftPow (by omega : i ≤ j+1) old).symm.dvd'
  have eq := Nat.dvd_antisymm dv (by
    have hle := hmax (j+1) (by exact Nat.succ_pos _)
    have hge := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hd) dv
    exact dvd_of_eq (le_antisymm hle hge))
  have newq : q ∣ g (j+1) := by
    apply dvd_gcd hqd
    exact (nextCube hf).symm.dvd'
  rw [← eq] at newq
  have e := (liftPow hj old).of_dvd newq
  have dd : q ∣ 2 := ((e.add_right 1).dvd_iff (dvd_refl q)).mp hf
  have he := (Nat.dvd_prime prime_two).mp dd |>.resolve_left hq.ne_one
  subst q
  have heven : 2 ∣ X j ^ 3 := dvd_pow (dvd_pow (dvd_refl 2) (by positivity : 2^j ≠ (0:ℕ))) (by decide)
  omega

private lemma fresh {d i L : ℕ} (hi : 0 < i) (hil : i < L)
    (hst : ∀ q, q.Prime → q ∣ X i ^ 3 + 1 → ¬ q ∣ d) :
    ∃ q : ℕ, q.Prime ∧ q.Coprime (d * (X L - 1) * 2) ∧
      X L ^ 3 ≡ 1 [MOD q] ∧ q ∣ X i ^ 3 + 1 := by
  obtain ⟨q,hq,ht,_,hf,e,ne⟩ := seed i hi
  have bad : ¬ X L ≡ 1 [MOD q] := by
    induction L, hil using Nat.le_induction with
    | base => exact ne
    | succ j hj ih =>
      rw [sq]
      intro hh
      have hc := liftPow hj e
      rw [pow_succ] at hc
      apply ih
      simpa using (hh.mul_right (X j)).symm.trans hc
  have one : 1 ≤ X L := by unfold X; exact Nat.succ_le_of_lt (by positivity)
  have nd : ¬ q ∣ X L - 1 := fun h => bad ((modEq_iff_dvd' one).mpr h).symm
  exact ⟨q,hq,((hq.coprime_iff_not_dvd.mpr (hst _ hq hf)).mul_right
    (hq.coprime_iff_not_dvd.mpr nd)).mul_right ((coprime_primes hq prime_two).mpr ht),
    liftPow hil e, hf⟩

private lemma cut (L k : ℕ) (h : ¬ 2^L ∣ k) :
    ∃ m : ℕ, 1 < m ∧ m ∣ X L - 1 ∧ m ∣ 2^k + 1 := by
  induction L with
  | zero => simp at h
  | succ i ih =>
    have hx : 2 ≤ X i := Nat.le_self_pow (by positivity) _
    have eq : X (i+1)-1 = (X i - 1)*(X i+1) := by
      rw [sq, diffSq (by omega : 1 ≤ X i)]
    rw [eq]
    by_cases hd : 2^i ∣ k
    · obtain ⟨r,rfl⟩ := hd
      have ho : Odd r := by
        rw [Nat.odd_iff]
        by_contra hn
        apply h
        rw [pow_succ]
        exact Nat.mul_dvd_mul_left _ (by omega)
      rw [pow_mul]
      refine ⟨X i + 1,by omega,dvd_mul_left _ _,?_⟩
      obtain ⟨t,rfl⟩ := ho
      have e : X i ^ 2 ≡ 1 [MOD X i+1] := by
        symm
        apply (modEq_iff_dvd' (by nlinarith)).mpr
        rw [diffSq (by omega : 1 ≤ X i)]
        exact dvd_mul_left _ _
      change X i + 1 ∣ X i ^ (2*t+1) + 1
      rw [pow_succ, pow_mul]
      have hh := ((e.pow t).mul_right (X i)).add_right 1
      rw [one_pow, one_mul] at hh
      exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    · obtain ⟨m,hm,h1,h2⟩ := ih hd
      exact ⟨m,hm,dvd_mul_of_dvd_left h1 _,h2⟩

private lemma small {n k p B : ℕ} (h : n = 2^k+p) (hp : p ≤ B)
    (hn : 2^(B+2) ∣ n+1) : False := by
  subst n
  have hb : B+1 < 2^(B+1) := Nat.lt_two_pow_self
  rw [show B+2 = B+1+1 by rfl, pow_succ] at hn
  by_cases hk : k ≤ B+1
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have := Nat.le_of_dvd (by positivity) hn
    omega
  · have hh := Nat.pow_dvd_pow 2 (show B+2 ≤ k by omega)
    rw [pow_succ 2 (B+1)] at hh
    rw [add_assoc] at hn
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_iff_right hh).mpr hn)
    omega

private lemma triple {d : ℕ} (hd : 0 < d) :
    ∃ L a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
      (a*b*c).Coprime (d*(X L-1)*2) ∧ (a*b).Coprime c ∧ a.Coprime b ∧
      X L ^ 3 ≡ 1 [MOD a] ∧ X L ^ 3 ≡ 1 [MOD b] ∧ X L ^ 3 ≡ 1 [MOD c] := by
  obtain ⟨i,hi,st⟩ := stable d hd
  let L := i+3
  obtain ⟨a,ha,ca,ea,fa⟩ := fresh hi (by unfold L; omega : i < L) (st i le_rfl)
  obtain ⟨b,hb,cb,eb,fb⟩ := fresh (by omega : 0 < i+1)
    (by unfold L; omega : i+1 < L) (st _ (by omega))
  obtain ⟨c,hc,cc,ec,fc⟩ := fresh (by omega : 0 < i+2)
    (by unfold L; omega : i+2 < L) (st _ (by omega))
  have sep {q r j k : ℕ} (hq : q.Prime) (hr : r.Prime)
      (fq : q ∣ X j ^ 3 + 1) (fr : r ∣ X k ^ 3 + 1) (hj : j < k)
      (co : q.Coprime (d*(X L-1)*2)) : q.Coprime r := by
    apply (coprime_primes hq hr).mpr
    rintro rfl
    have e := nextCube fq
    have h2 : q ∣ 2 := (((liftPow hj e).add_right 1).dvd_iff (dvd_refl q)).mp fr
    exact (hq.coprime_iff_not_dvd.mp co) (dvd_mul_of_dvd_right h2 _)
  exact ⟨L,a,b,c,ha,hb,hc,(ca.mul_left cb).mul_left cc,
    (sep ha hc fa fc (by omega) ca).mul_left (sep hb hc fb fc (by omega) cb),
    sep ha hb fa fb (by omega) ca,ea,eb,ec⟩

/-- Every negative unit class contains a progression of exceptions, including
when exponent zero is allowed in the representation. -/
theorem escape (d : ℕ) (hd : 0 < d) :
    ∃ r s : ℕ, 0 < s ∧ ∀ n, Ray r s n → d ∣ n+1 ∧ U n := by
  obtain ⟨L,a,b,c,ha,hb,hc,co,ab,aa,ea,eb,ec⟩ := triple hd
  let B := X L + a + b + c
  let D := d * (X L - 1) * 2^(B+2)
  have hx : 2 ≤ X L := Nat.le_self_pow (by positivity) _
  have hD : 0 < D := by unfold D; have : 0 < X L - 1 := (by omega); positivity
  have cop : (a*b*c).Coprime D :=
    (Coprime.of_dvd_right (dvd_mul_right _ _) co).mul_right
      ((Coprime.of_dvd_right (dvd_mul_left _ _) co).pow_right _)
  obtain ⟨u,ua,ub⟩ := chineseRemainder aa 1 (X L)
  obtain ⟨v,vu,vc⟩ := chineseRemainder ab u (X L ^ 2)
  obtain ⟨r,rv,rd⟩ := chineseRemainder cop v (D-1)
  refine ⟨r,a*b*c*D,by have := ha.pos; have := hb.pos; have := hc.pos; positivity,?_⟩
  rintro n ⟨j,hj⟩
  have er : n ≡ r [MOD a*b*c*D] := by rw [hj]; exact add_modulus_mul_modEq_iff.mpr (ModEq.refl _)
  have en := (er.of_dvd (dvd_mul_right (a*b*c) D)).trans rv
  have em : D ∣ n+1 := by
    have e := ((er.of_dvd (dvd_mul_left D (a*b*c))).trans rd).add_right 1
    rw [Nat.sub_add_cancel hD] at e
    exact (e.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have h2 : 2^(B+2) ∣ n+1 := dvd_trans (dvd_mul_left _ _) em
  have ht : 2 ∣ n+1 := dvd_trans (dvd_pow (dvd_refl _) (by omega : B+2 ≠ 0)) h2
  refine ⟨dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) em,
    Nat.odd_iff.mpr (by omega),?_⟩
  rintro ⟨k,p,hp,eq⟩
  apply small eq _ h2
  by_cases hk : 2^L ∣ k
  · obtain ⟨t,rfl⟩ := hk
    rw [pow_mul] at eq
    change n = X L ^ t + p at eq
    have force {q w : ℕ} (hq : q.Prime) (hw : n ≡ X L ^ w [MOD q])
        (he : X L ^ 3 ≡ 1 [MOD q]) (hr : t % 3 = w) : p = q := by
      have e : X L ^ t ≡ X L ^ w [MOD q] := by
        conv_lhs => rw [← Nat.mod_add_div t 3, pow_add, pow_mul, hr]
        simpa using (he.pow (t/3)).mul_left (X L ^ w)
      rw [eq] at hw
      exact (hp.dvd_iff_eq hq.ne_one).mp (add_modEq_left_iff.mp (hw.trans e.symm))
    have eu := (en.of_dvd (dvd_mul_right _ _)).trans vu
    unfold B
    rcases (show t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 by omega) with h|h|h
    · have := force ha (by simpa using (eu.of_dvd (dvd_mul_right _ _)).trans ua) ea h
      omega
    · have := force hb (by simpa using (eu.of_dvd (dvd_mul_left _ _)).trans ub) eb h
      omega
    · have := force hc ((en.of_dvd (dvd_mul_left _ _)).trans vc) ec h
      omega
  · obtain ⟨m,hm,hx',hk'⟩ := cut L k hk
    have hmn : m ∣ n+1 := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx' _) _) em
    rw [eq, add_right_comm] at hmn
    have hmp := (hp.dvd_iff_eq (by omega : m ≠ 1)).mp ((Nat.dvd_add_iff_right hk').mpr hmn)
    have := Nat.le_of_dvd (by omega : 0 < X L - 1) hx'
    unfold B
    omega

theorem primeClass (d : ℕ) (hd : 0 < d) :
    ∃ k r : ℕ, r.Coprime d ∧ d ∣ 2^k + r + 1 := by
  obtain ⟨i,_,st⟩ := stable d hd
  let r := (d-1)*(X i+1)
  have e : 2^(2^i) + r + 1 = d*(X i+1) := by
    change X i + r + 1 = _
    unfold r
    calc
      _ = (d-1+1)*(X i+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hd]
  refine ⟨2^i,r,?_,e.symm ▸ dvd_mul_right _ _⟩
  apply Nat.coprime_of_dvd
  intro q hq hqr hqd
  have hv : q ∣ 2^(2^i) + r + 1 := by rw [e]; exact dvd_mul_of_dvd_left hqd _
  rw [add_right_comm] at hv
  have h : q ∣ X i+1 := (Nat.dvd_add_iff_left hqr).mpr hv
  apply st i le_rfl q hq _ hqd
  have hx : 2 ≤ X i := Nat.le_self_pow (by positivity) _
  have hle : X i ≤ X i^2 := by nlinarith
  rw [show X i ^ 3 + 1 = (X i ^ 2 - X i + 1)*(X i+1) by
    nlinarith [congrArg (· * (X i+1)) (Nat.sub_add_cancel hle)]]
  exact dvd_mul_of_dvd_right h _

end Escape
