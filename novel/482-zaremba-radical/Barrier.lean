module

public import Switch

@[expose] public section

/-!
# A residue obstruction for a signed correction

For a reduced numerator A with A*R = -1 modulo Q, test both signs of
p*Q*A ± s simultaneously. The witness depends on the signed multiplier
modulo s. It need not be recomputed as the multiplier grows.
-/
namespace ProofAtlas500.Barrier
open ProofAtlas500.Zaremba ProofAtlas500.Transfer

set_option maxHeartbeats 2000000

def Legal (N B : ℕ) : Prop :=
  0 < B ∧ B < N ∧ B.Coprime N ∧ ∀ d ∈ quotients N B, d ≤ 5

def err (Q R s w z : ℕ) : ℕ :=
  (w*Q - s*R*z) + (s*R*z - w*Q)

def Witness (Q R s k w z : ℕ) : Prop :=
  0 < z ∧ z < Q ∧ w % s = k*z % s ∧
    err Q R s w z < Q ∧
    7*err Q R s w z*(Q*z + err Q R s w z) ≤ s*Q^2

def Blocked (Q R s k : ℕ) : Prop := ∃ w z, Witness Q R s k w z

variable {Q R A p N B s k w z : ℕ}

private theorem nat_congr {a b : ℕ} (h : (a : ℤ) ≡ b [ZMOD N]) :
    a ≡ b [MOD N] := by
  change a % N = b % N
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod]
  exact h

private theorem signed_gap (h : Legal N B) {P Y E : ℤ}
    (hP : P = (B : ℤ) ∨ P = -(B : ℤ))
    (hy : 0 < Y.natAbs) (lt : Y.natAbs < N)
    (congr : P*Y ≡ E [ZMOD N]) :
    N < 7*E.natAbs*Y.natAbs := by
  have abscon : (↑(B*Y.natAbs) : ℤ) ≡ E.natAbs [ZMOD N] ∨
      (↑(B*Y.natAbs+E.natAbs) : ℤ) ≡ 0 [ZMOD N] := by
    rw [Nat.cast_add,Nat.cast_mul]
    have aux : ∀ a b : ℤ, a ≡ -b [ZMOD N] → a+b ≡ 0 [ZMOD N] := by
      intro a b g
      simpa using g.add (Int.ModEq.refl (n := N) b)
    rcases hP with rfl|rfl <;> rcases Int.natAbs_eq Y with y|y <;>
      rcases Int.natAbs_eq E with e|e <;>
      rw [y,e] at congr
    all_goals try simp only [neg_mul,mul_neg,neg_neg] at congr
    all_goals first
      | exact .inl congr
      | exact .inr (aux _ _ congr)
      | have cc := congr.neg; simp only [neg_neg] at cc; exact .inl cc
      | have cc := congr.neg; simp only [neg_neg] at cc; exact .inr (aux _ _ cc)
  apply lower h.1 h.2.1 h.2.2.1 h.2.2.2 _ _ hy lt
  rcases abscon with g|g
  · exact .inl (nat_congr g)
  · exact .inr (nat_congr (b := 0) g)

/-- The coefficient Y makes the large terms vanish modulo p*Q². Its
remaining signed error is independent of the size of p. -/
theorem exclude (hA : Q ∣ A*R+1) (hs : 2 ≤ s)
    (hp : 0 < p) (P : ℤ) (hP : P.natAbs = p)
    (hn : (P*Q*A+s).natAbs = B)
    (hk : P ≡ k [ZMOD s]) (bad : Blocked Q R s k) :
    ¬ Legal (p*Q^2) B := by
  rintro valid
  obtain ⟨w,z,hz,zQ,wk,small,price⟩ := bad
  have hq : 0 < Q := by omega
  have ws : (w : ℤ) ≡ (k:ℤ)*z [ZMOD s] := by
    rw [← Nat.cast_mul,Int.ModEq,← Int.natCast_emod,← Int.natCast_emod,wk]
  obtain ⟨u,hu⟩ := ((hk.mul_right (z:ℤ)).trans ws.symm).dvd
  let Y : ℤ := u*Q - (R:ℤ)*z
  let E : ℤ := (w:ℤ)*Q - (s:ℤ)*R*z
  have he : E.natAbs = err Q R s w z := by
    unfold err E
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
    omega
  have ey : (s:ℤ)*Y = E - P*Q*z := by
    unfold Y E
    linarith [congrArg (fun a : ℤ => a*(Q:ℤ)) hu]
  have pq : Q ≤ p*Q*z :=
    (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_right _ hz)
  have y0 : 0 < Y.natAbs := by
    by_contra! h
    have zero : Y = 0 := by omega
    rw [zero,mul_zero,eq_comm,sub_eq_zero] at ey
    rw [ey,Int.natAbs_mul,Int.natAbs_mul,hP] at he
    simp only [Int.natAbs_natCast] at he
    omega
  have by' : s*Y.natAbs ≤ err Q R s w z + p*Q*z := by
    have e := Int.natAbs_sub_le E (P*Q*z)
    rw [← ey,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,hP,he] at e
    exact e
  have ylt : Y.natAbs < p*Q^2 := by
    have one : Y.natAbs ≤ s*Y.natAbs := Nat.le_mul_of_pos_left _ (by omega)
    have two := Nat.mul_le_mul_left (p*Q) (show z+1 ≤ Q by omega)
    rw [Nat.mul_add,Nat.mul_one, Nat.mul_assoc p Q Q,← pow_two] at two
    have := Nat.le_mul_of_pos_left Q hp
    omega
  obtain ⟨v,hv⟩ := hA
  have hv' : (A:ℤ)*R+1 = (Q:ℤ)*v := by exact_mod_cast hv
  have cong : (P*Q*A+s)*Y ≡ E [ZMOD ↑(p*Q^2)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have hh : (P*Q*A+s)*Y - E = P*(Q:ℤ)^2*((A:ℤ)*u - (v:ℤ)*z) := by
      have j := congrArg (fun a : ℤ => a * (P*Q*z)) hv'
      unfold Y at ey ⊢
      linarith
    rw [hh]
    push_cast
    rcases Int.natAbs_eq_iff.mp hP with e|e <;> rw [e]
    · exact dvd_mul_right _ _
    · rw [neg_mul,neg_mul]
      exact dvd_neg.mpr (dvd_mul_right _ _)
  have low := signed_gap valid (Int.natAbs_eq_iff.mp hn) y0 ylt cong
  rw [he] at low
  have top : s*Y.natAbs ≤ p*(Q*z+err Q R s w z) := by
    rw [Nat.mul_add,← Nat.mul_assoc]
    have := Nat.le_mul_of_pos_left (err Q R s w z) hp
    omega
  have high := calc
    s * (7*err Q R s w z*Y.natAbs) = 7*err Q R s w z*(s*Y.natAbs) := by ring
    _ ≤ 7*err Q R s w z*(p*(Q*z+err Q R s w z)) := Nat.mul_le_mul_left _ top
    _ = p*(7*err Q R s w z*(Q*z+err Q R s w z)) := by ring
    _ ≤ p*(s*Q^2) := Nat.mul_le_mul_left p price
    _ = s*(p*Q^2) := by ring
  exact (Nat.not_lt_of_ge high) (Nat.mul_lt_mul_of_pos_left low (by omega))


/-- All nontrivial offsets up to the stated radius. The coprimality
conditions eliminate only fractions that cannot be reduced. -/
def Screen (Q R radius : ℕ) : Prop :=
  ∀ s k, 2 ≤ s → s ≤ radius → k < s → s.Coprime k → ¬ 7 ∣ s → Blocked Q R s k

theorem offset_coprime (cop : B.Coprime (p*Q^2)) (P : ℤ)
    (hp : P.natAbs = p) (hn : (P*Q*A+s).natAbs = B) :
    s.Coprime (p*Q) := by
  let d := s.gcd (p*Q)
  have ds : d ∣ s := Nat.gcd_dvd_left _ _
  have dp : d ∣ p*Q := Nat.gcd_dvd_right _ _
  have dm : (d:ℤ) ∣ P*Q := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,hp]
    exact dp
  have db : d ∣ B := by
    rw [← hn]
    exact Int.natAbs_dvd_natAbs.mpr (show (d:ℤ) ∣ P*Q*A+s from
      dvd_add (dvd_mul_of_dvd_left dm _) (Int.ofNat_dvd.mpr ds))
  have dn : d ∣ p*Q^2 := by
    rw [pow_two,← mul_assoc]
    exact dvd_mul_of_dvd_left dp _
  exact (cop.of_dvd_left db).eq_one_of_dvd dn

/-- An arithmetic screen works for arbitrarily large multipliers, and
for both directions of the perturbation. -/
theorem Screen.rigidity {radius : ℕ} (h : Screen Q R radius)
    (h7 : 7 ∣ Q) (hA : Q ∣ A*R+1) (hp : 0 < p)
    (v : Legal (p*Q^2) B) (hr : s ≤ radius)
    (off : B = p*Q*A + s ∨ B+s = p*Q*A) :
    s = 1 ∧ p ≤ 6 := by
  have hq : 0 < Q := by
    by_contra! e
    have := v.2.1
    simp [show Q = 0 by omega] at this
  obtain ⟨P,hP,hn⟩ : ∃ P : ℤ, P.natAbs = p ∧ (P*Q*A+s).natAbs = B := by
    rcases off with e|e
    · refine ⟨p,rfl,Int.natAbs_eq_iff.mpr (.inl ?_)⟩
      exact_mod_cast e.symm
    · refine ⟨-(p:ℤ),by simp,Int.natAbs_eq_iff.mpr (.inr ?_)⟩
      have e' : (B:ℤ)+s = (p:ℤ)*Q*A := by exact_mod_cast e
      linarith
  have cop := offset_coprime v.2.2.1 P hP hn
  have sq : s.Coprime Q := cop.of_dvd_right (Nat.dvd_mul_left _ _)
  have ns : ¬ 7 ∣ s := by
    intro d
    have := (sq.of_dvd_left d).eq_one_of_dvd h7
    omega
  have one : s = 1 := by
    have sn : s ≠ 0 := fun e => ns (by rw [e]; exact dvd_zero _)
    by_contra ne
    let k := (P % (s:ℤ)).toNat
    have rem : (k:ℤ) = P % (s:ℤ) := Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by omega))
    have ks : k < s := by
      have := Int.emod_lt_of_pos P (show (0:ℤ) < s by omega)
      omega
    have pk : P ≡ k [ZMOD s] := by rw [Int.ModEq,rem,Int.emod_emod]
    have ck : s.Coprime k := by
      let d := s.gcd k
      have ds : d ∣ s := Nat.gcd_dvd_left _ _
      have dk : d ∣ k := Nat.gcd_dvd_right _ _
      have dp : (d:ℤ) ∣ P :=
        (pk.of_dvd (Int.ofNat_dvd.mpr ds)).dvd_iff.mpr (Int.ofNat_dvd.mpr dk)
      have dpp : d ∣ p := by rw [← hP]; exact Int.natAbs_dvd_natAbs.mpr dp
      exact (cop.of_dvd_left ds).eq_one_of_dvd (dvd_mul_of_dvd_left dpp _)
    exact exclude hA (by omega : 2 ≤ s) hp P hP hn pk (h s k (by omega) hr ks ck ns) v
  refine ⟨one,?_⟩
  subst s
  by_contra! big
  have le : 7*Q^2 ≤ p*Q^2 := Nat.mul_le_mul_right _ (by omega)
  have lt : Q < p*Q^2 := by
    have := Nat.mul_lt_mul_of_pos_right (show 1 < 7 by decide) (Nat.pow_pos (n := 2) hq)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) Q
    omega
  have g := lower v.1 v.2.1 v.2.2.1 v.2.2.2 Q Q hq lt
  rw [show (5+2)*Q*Q = 7*Q^2 by ring] at g
  apply Nat.not_lt_of_ge le
  apply g
  rcases off with e|e
  · left
    rw [e,add_mul,one_mul,show p*Q*A*Q=p*Q^2*A by ring]
    simp [Nat.ModEq]
  · right
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,e,show p*Q*A*Q=p*Q^2*A by ring]
    simp [Nat.ModEq]

end ProofAtlas500.Barrier
