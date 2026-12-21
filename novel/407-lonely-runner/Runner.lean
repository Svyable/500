import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! ProofAtlas 407. Fan and Sun, EJC 33(1) P1.38, Theorem 5.
Fold the two phases into a half circle. The two possible orders and
two relative signs put an integer strictly between consecutive integers. -/
namespace Runner

def Far (d x : ℝ) : Prop := ∀ a : ℤ, d ≤ |x - a|

def Wins (q p d t : ℝ) : Prop :=
  Far d (q*t) ∧ Far d ((p-q)*t) ∧ Far d (p*t) ∧ Far d ((p+q)*t)

def Exact (q p d : ℝ) : Prop :=
  (∃ t, Wins q p d t) ∧ ∀ r t, Wins q p r t → r ≤ d

private theorem gap (a b : ℤ) (h : (a : ℝ) < b) (k : (b : ℝ) < a + 1) : False := by
  have hab : a < b := Int.cast_lt.mp h
  have hba : b < a + 1 := Int.cast_lt (R := ℝ) |>.mp (by push_cast; exact k)
  omega

private theorem trap (s k : ℕ) (q p d x y : ℝ)
    (hp : p = 4*s+3) (hq : q = 8*k) (large : q < p) (pos : 0 < q)
    (hd : p*d = s+1/2+(2*k-q*d)/2) (w₁ : 0 < 2*k-q*d) (w₂ : 2*k-q*d < 1/4)
    (lo : 1/5 < d) (hi : d < 1/4)
    (hx : d < x) (hy : d < y) (ux : x ≤ 1/2) (uy : y ≤ 1/2)
    (sep : d < |x-y|) (z : ℤ)
    (hz : (z : ℝ) = p*x+q*y ∨ (z : ℝ) = p*x-q*y) : False := by
  have h₀ : 0 < p := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have qy := mul_lt_mul_of_pos_left hy pos
  have qu := mul_le_mul_of_nonneg_left uy pos.le
  rcases lt_or_ge x y with h | h
  · rw [abs_of_neg (by linarith : x-y < 0)] at sep
    have a := mul_lt_mul_of_pos_left hx h₀
    have b := mul_lt_mul_of_pos_left (show x < 1/2-d by linarith) h₀
    have c := mul_lt_mul_of_pos_left (show x < y-d by linarith) h₀
    have e := mul_le_mul_of_nonneg_left uy (sub_nonneg.mpr large.le)
    have ql := mul_lt_mul_of_pos_left (show 2*d < y by linarith) pos
    rcases hz with hz | hz
    · apply gap ((s : ℤ)+4*k) z <;> push_cast <;> linarith
    · apply gap ((s : ℤ)-4*k) z <;> push_cast <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at sep
    have a := mul_lt_mul_of_pos_left (show 2*d < x by linarith) h₀
    have b := mul_le_mul_of_nonneg_left ux h₀.le
    have c := mul_lt_mul_of_pos_left (show y+d < x by linarith) h₀
    have qt := mul_lt_mul_of_pos_left (show y < 1/2-d by linarith) pos
    have e := mul_lt_mul_of_pos_left hy (sub_pos.mpr large)
    rcases hz with hz | hz
    · apply gap (2*(s : ℤ)+1+2*k) z <;> push_cast <;> linarith
    · apply gap (2*(s : ℤ)+1-2*k) z <;> push_cast <;> linarith

private theorem folded (u : ℝ) : ∃ a : ℤ, |u-a| ≤ 1/2 := by
  refine ⟨⌊u+1/2⌋, abs_le.mpr ?_⟩
  constructor <;> linarith [Int.floor_le (u+1/2), Int.lt_floor_add_one (u+1/2)]

private theorem signs (x y q p d : ℝ) (z : ℤ) (hz : p*x-q*y = z)
    (hm : d < |y-x|) (ha : d < |y+x|) :
    d < abs (|x| - |y|) ∧ ∃ k : ℤ,
      (k : ℝ) = p*|x|+q*|y| ∨ (k : ℝ) = p*|x|-q*|y| := by
  rcases le_total 0 x with h | h <;> rcases le_total 0 y with g | g
  · rw [abs_of_nonneg h, abs_of_nonneg g, abs_sub_comm]
    exact ⟨hm, z, Or.inr hz.symm⟩
  · rw [abs_of_nonneg h, abs_of_nonpos g, sub_neg_eq_add, add_comm x y]
    exact ⟨ha, z, Or.inl (by linarith)⟩
  · rw [abs_of_nonpos h, abs_of_nonneg g, show -x-y = -(y+x) by ring, abs_neg]
    exact ⟨ha, -z, Or.inl (by push_cast; linarith)⟩
  · rw [abs_of_nonpos h, abs_of_nonpos g, show -x - -y = y-x by ring]
    exact ⟨hm, -z, Or.inr (by push_cast; linarith)⟩

private theorem upper (s k : ℕ) (q p d : ℝ)
    (hp : p = 4*s+3) (hq : q = 8*k) (large : q < p) (pos : 0 < q)
    (hd : p*d = s+1/2+(2*k-q*d)/2) (w₁ : 0 < 2*k-q*d) (w₂ : 2*k-q*d < 1/4)
    (lo : 1/5 < d) (hi : d < 1/4) (r t : ℝ) (w : Wins q p r t) : r ≤ d := by
  by_contra! h
  obtain ⟨a, ha⟩ := folded (q*t)
  obtain ⟨b, hb⟩ := folded (p*t)
  obtain ⟨f,g,i,j⟩ := w
  have hm := h.trans_le (g (b-a))
  have hu := h.trans_le (j (b+a))
  push_cast at hm hu
  rw [show (p-q)*t-(b-a : ℝ) = (p*t-b)-(q*t-a) by ring] at hm
  rw [show (p+q)*t-(b+a : ℝ) = (p*t-b)+(q*t-a) by ring] at hu
  obtain ⟨sep,z,hz⟩ := signs _ _ q p d (8*(k : ℤ)*b-(4*(s : ℤ)+3)*a)
    (by push_cast; rw [hp,hq]; ring) hm hu
  exact trap s k q p d _ _ hp hq large pos hd w₁ w₂ lo hi (h.trans_le (f a)) (h.trans_le (i b)) ha hb sep z hz

private theorem cell (x d : ℝ) (a : ℤ) (l : a+d ≤ x) (u : x ≤ a+1-d) :
    Far d x := by
  intro b
  rcases le_or_gt b a with h | h
  · linarith [Int.cast_le (R := ℝ) |>.mpr h, le_abs_self (x-b)]
  · have e : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith [neg_le_abs (x-b)]

private theorem lower (s k : ℕ) (q p d : ℝ)
    (hp : p = 4*s+3) (hq : q = 8*k) (pos : 0 < q)
    (hd : p*d = s+1/2+(2*k-q*d)/2)
    (lo : 1/5 < d) (hi : d < 1/4)
    (cop : Nat.Coprime (4*s+3) (8*k)) : ∃ t, Wins q p d t := by
  let P := 4*s+3
  let Q := 8*k
  let m : ℤ := 2*(s : ℤ)+1+2*k
  let a := -m * P.gcdA Q
  let b := m * P.gcdB Q
  let t := ((a : ℝ)+2*d)/q
  have x : q*t = a+2*d := mul_div_cancel₀ _ pos.ne'
  have y : p*t = b-d := by
    have bez := Nat.gcd_eq_gcd_ab P Q
    rw [show P.gcd Q = 1 from cop] at bez
    have e : (P : ℤ)*a + m = Q*b := by
      unfold a b
      push_cast at bez
      have h := congrArg (fun u : ℤ => m*u) bez
      linarith
    have f : p*(a : ℝ) + (2*s+1+2*k : ℝ) = q*b := by
      rw [hp,hq]
      unfold P Q m at e
      exact_mod_cast e
    apply mul_left_cancel₀ pos.ne'
    have h := congrArg (fun u : ℝ => p*u) x
    linarith
  refine ⟨t, cell _ _ a ?_ ?_, cell _ _ (b-a-1) ?_ ?_,
    cell _ _ (b-1) ?_ ?_, cell _ _ (b+a) ?_ ?_⟩ <;> push_cast <;> linarith


/-- Vary the step as well as the central speed. -/
theorem family (s k : ℕ) (hk : 0 < k) (lt : 8*k < 4*s+3)
    (cop : Nat.Coprime (4*s+3) (8*k)) :
    Exact (8*k) (4*s+3) ((2*(s+k)+1)/(8*(s+k)+6)) := by
  let p : ℝ := 4*s+3
  let q : ℝ := 8*k
  let d : ℝ := (2*(s+k)+1)/(8*(s+k)+6)
  have pos : 0 < q := by unfold q; exact_mod_cast (show 0 < 8*k by omega)
  have large : q < p := by unfold p q; exact_mod_cast lt
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
  have den : 0 < (8*(s+k)+6 : ℝ) := by linarith
  have eq : d * (8*(s+k)+6) = 2*(s+k)+1 := div_mul_cancel₀ _ den.ne'
  have hd : p*d = s+1/2+(2*k-q*d)/2 := by unfold p q; linarith
  have lo : 1/5 < d := (lt_div_iff₀ den).mpr (by linarith)
  have hi : d < 1/4 := (div_lt_iff₀ den).mpr (by linarith)
  have w₁ : 0 < 2*k-q*d := by
    have h := mul_lt_mul_of_pos_left hi pos
    unfold q at *
    linarith
  have w₂ : 2*k-q*d < 1/4 := by
    have h := mul_lt_mul_of_pos_right large (sub_pos.mpr hi)
    unfold p q at *
    linarith
  exact ⟨lower s k q p d rfl rfl pos hd lo hi cop,
    upper s k q p d rfl rfl large pos hd w₁ w₂ lo hi⟩

theorem fanSun (s : ℕ) :
    Exact 8 (4*s+11) ((2*s+7)/(8*s+30)) := by
  have h : Nat.Coprime (4*(s+2)+3) 2 := Nat.coprime_two_right.mpr ⟨2*(s+2)+1, by omega⟩
  have f := family (s+2) 1 (by decide) (by omega) (h.pow_right 3)
  push_cast at f
  convert f using 1 <;> ring

def Spectrum (d : ℝ) : Prop := 1/4 ≤ d ∨ ∃ m : ℕ, d = m/(4*m+1)

theorem offSpectrum (s : ℕ) : ¬ Spectrum ((2*s+7)/(8*s+30)) := by
  have pos : 0 < (8*s+30 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  rintro (h | ⟨m,h⟩)
  · linarith [(le_div_iff₀ pos).mp h]
  · have pm : 0 < (4*m+1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have e := (div_eq_div_iff pos.ne' pm.ne').mp h
    have bad : 2*s+7 = 2*m := by
      exact_mod_cast (show 2*(s : ℝ)+7 = 2*m by linarith)
    omega

theorem atlasFamily (s : ℕ) : ∃ t, Wins 8 (4*s+11) (1/5) t := by
  obtain ⟨t,f,g,i,j⟩ := (fanSun s).1
  have pos : 0 < (8*s+30 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have h : (1:ℝ)/5 ≤ (2*s+7)/(8*s+30) :=
    (le_div_iff₀ pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) s])
  exact ⟨t, fun a => h.trans (f a), fun a => h.trans (g a),
    fun a => h.trans (i a), fun a => h.trans (j a)⟩

theorem counterexample :
    Exact 8 11 (7/30) ∧ ¬ Spectrum (7/30) := by
  simpa using And.intro (fanSun 0) (offSpectrum 0)

theorem familyCounterexamples (s k : ℕ) (hk : 0 < k) (lt : 8*k < 4*s+3)
    (cop : Nat.Coprime (4*s+3) (8*k)) :
    ∃ d : ℝ, 1/5 < d ∧ Exact (8*k) (4*s+3) d ∧ ¬ Spectrum d := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, s+k = j+3 := ⟨s+k-3, by omega⟩
  have e : (s : ℝ)+k = j+3 := by exact_mod_cast hj
  have f := family s k hk lt cop
  rw [e, show 2*((j : ℝ)+3)+1 = 2*j+7 by ring,
    show 8*((j : ℝ)+3)+6 = 8*j+30 by ring] at f
  refine ⟨_, ?_, f, offSpectrum j⟩
  have hn := Nat.cast_nonneg (α := ℝ) j
  exact (lt_div_iff₀ (by linarith : 0 < (8*j+30 : ℝ))).mpr (by linarith)

/-- The three possible active denominators for odd parameters. -/
def Eligible (P Q L : ℕ) : Prop :=
  (L = 2*P+Q ∨ L = P+2*Q ∨ L = 2*P-Q) ∧ L % 4 = 1

private theorem barrier (z c : ℤ) (odd : c % 2 = 1)
    (lo : (c : ℝ)-3 < 4*z) (hi : 4*(z : ℝ) < c+1)
    (tight : c % 4 = 1 → (c : ℝ)-1 < 4*z) : False := by
  have a : c-3 < 4*z := by exact_mod_cast lo
  have b : 4*z < c+1 := by exact_mod_cast hi
  have h : c % 4 = 1 := by omega
  have e : c-1 < 4*z := by exact_mod_cast tight h
  omega

private theorem oddTrap (P Q L : ℕ) (op : P % 2 = 1) (oq : Q % 2 = 1)
    (lt : Q < P) (big : 2*P-Q ≤ L) (best : ∀ n, Eligible P Q n → n ≤ L)
    (p q d x y : ℝ) (hp : p = P) (hq : q = Q)
    (eq : (L : ℝ)*(1-4*d) = 1) (hd : 0 < 1-4*d)
    (hx : d < x) (hy : d < y) (ux : x ≤ 1/2) (uy : y ≤ 1/2)
    (sep : d < |x-y|) (z : ℤ)
    (hz : (z : ℝ) = p*x+q*y ∨ (z : ℝ) = p*x-q*y) : False := by
  have pos : 0 < q := by rw [hq]; exact_mod_cast (show 0 < Q by omega)
  have pq : q < p := by rw [hp,hq]; exact_mod_cast lt
  have bound (a : ℝ) (h : a ≤ L) : a*(1-4*d) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h hd.le).trans_eq eq
  have be := bound (2*p-q) (by
    apply sub_le_iff_le_add.mpr
    rw [hp,hq]
    exact_mod_cast (show 2*P ≤ L+Q by omega))
  have pe := mul_lt_mul_of_pos_right (sub_pos.mpr pq) hd
  have qe := mul_lt_mul_of_pos_right pos hd
  have A : (2*p+q)*(1-4*d) ≤ 3 := by linarith
  have B : (p+2*q)*(1-4*d) ≤ 3 := by linarith
  have px := mul_lt_mul_of_pos_left hx (pos.trans pq)
  have qy := mul_lt_mul_of_pos_left hy pos
  have qu := mul_le_mul_of_nonneg_left uy pos.le
  have pu := mul_le_mul_of_nonneg_left ux (pos.trans pq).le
  rcases lt_or_ge x y with h | h
  · rw [abs_of_neg (by linarith : x-y < 0)] at sep
    have a := mul_lt_mul_of_pos_left (show x < 1/2-d by linarith) (pos.trans pq)
    have b := mul_lt_mul_of_pos_left (show 2*d < y by linarith) pos
    rcases hz with hz | hz
    · apply barrier z ((P : ℤ)+2*Q) (by omega)
      · push_cast; rw [← hp, ← hq]; linarith
      · push_cast; rw [← hp, ← hq]; linarith
      · intro r
        have t := best (P+2*Q) ⟨Or.inr (Or.inl rfl), by omega⟩
        have v := bound (p+2*q) (by rw [hp,hq]; exact_mod_cast t)
        push_cast; rw [← hp, ← hq]; linarith
    · have c := mul_lt_mul_of_pos_left (show x < y-d by linarith) (pos.trans pq)
      have e := mul_le_mul_of_nonneg_left uy (sub_nonneg.mpr pq.le)
      apply barrier z ((P : ℤ)-2*Q) (by omega)
      · push_cast; rw [← hp, ← hq]; linarith
      · push_cast; rw [← hp, ← hq]; linarith
      · intro; push_cast; rw [← hp, ← hq]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at sep
    have a := mul_lt_mul_of_pos_left (show 2*d < x by linarith) (pos.trans pq)
    have b := mul_lt_mul_of_pos_left (show y < 1/2-d by linarith) pos
    rcases hz with hz | hz
    · apply barrier z (2*(P : ℤ)+Q) (by omega)
      · push_cast; rw [← hp, ← hq]; linarith
      · push_cast; rw [← hp, ← hq]; linarith
      · intro r
        have t := best (2*P+Q) ⟨Or.inl rfl, by omega⟩
        have v := bound (2*p+q) (by rw [hp,hq]; exact_mod_cast t)
        push_cast; rw [← hp, ← hq]; linarith
    · have c := mul_lt_mul_of_pos_left (show y+d < x by linarith) (pos.trans pq)
      have e := mul_lt_mul_of_pos_left hy (sub_pos.mpr pq)
      apply barrier z (2*(P : ℤ)-Q) (by omega)
      · push_cast; rw [← hp, ← hq]; linarith
      · push_cast; rw [← hp, ← hq]; linarith
      · intro; push_cast; rw [← hp, ← hq]; linarith

private theorem liftPhases (P Q m : ℕ) (cop : Nat.Coprime P Q) (pos : 0 < (Q : ℝ))
    (x y : ℝ) (rel : P*x-Q*y = m) :
    ∃ (t : ℝ) (a b : ℤ), Q*t = a+x ∧ P*t = b+y := by
  let a := -(m : ℤ) * P.gcdA Q
  let b := (m : ℤ) * P.gcdB Q
  let t := ((a : ℝ)+x)/Q
  have u : (Q : ℝ)*t = a+x := mul_div_cancel₀ _ pos.ne'
  refine ⟨t,a,b,u,?_⟩
  have bez := Nat.gcd_eq_gcd_ab P Q
  rw [show P.gcd Q = 1 from cop] at bez
  have e : (P : ℤ)*a + m = Q*b := by
    unfold a b
    push_cast at bez
    have h := congrArg (fun v : ℤ => (m : ℤ)*v) bez
    linarith
  have f : (P : ℝ)*a + m = Q*b := by exact_mod_cast e
  apply mul_left_cancel₀ pos.ne'
  have h := congrArg (fun v : ℝ => (P : ℝ)*v) u
  linarith

/-- The largest eligible denominator gives the exact real-time optimum. -/
theorem oddExact (P Q L : ℕ) (op : P % 2 = 1) (oq : Q % 2 = 1)
    (lt : Q < P) (cop : Nat.Coprime P Q) (ok : Eligible P Q L)
    (best : ∀ n, Eligible P Q n → n ≤ L) :
    Exact Q P (((L/4 : ℕ) : ℝ)/L) := by
  have big : 2*P-Q ≤ L := by
    by_cases h : (2*P-Q)%4 = 1
    · exact best _ ⟨Or.inr (Or.inr rfl), h⟩
    · have t := best (2*P+Q) ⟨Or.inl rfl, by omega⟩
      omega
  obtain ⟨choices,res⟩ := ok
  let m := L/4
  let d : ℝ := (m : ℝ)/L
  have pos : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have pl : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have f : (L : ℝ) = 4*m+1 := by exact_mod_cast (show L = 4*m+1 by unfold m; omega)
  have e : (L : ℝ)*d = m := mul_div_cancel₀ _ pl.ne'
  have eq : (L : ℝ)*(1-4*d) = 1 := by linarith
  have hd : 0 < 1-4*d := pos_of_mul_pos_right (show 0 < (L : ℝ)*(1-4*d) by linarith) pl.le
  have dn : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) pl.le
  change Exact Q P d
  constructor
  · rcases choices with h | h | h
    · rw [h] at e
      push_cast at e
      obtain ⟨t,a,b,x,y⟩ := liftPhases P Q m cop pos (2*d) (-d) (by linarith)
      refine ⟨t, cell _ _ a ?_ ?_, cell _ _ (b-a-1) ?_ ?_,
        cell _ _ (b-1) ?_ ?_, cell _ _ (b+a) ?_ ?_⟩ <;> push_cast <;> linarith
    · rw [h] at e
      push_cast at e
      obtain ⟨t,a,b,x,y⟩ := liftPhases P Q m cop pos d (-2*d) (by linarith)
      refine ⟨t, cell _ _ a ?_ ?_, cell _ _ (b-a-1) ?_ ?_,
        cell _ _ (b-1) ?_ ?_, cell _ _ (b+a-1) ?_ ?_⟩ <;> push_cast <;> linarith
    · rw [h, Nat.cast_sub (by omega : Q ≤ 2*P)] at e
      push_cast at e
      obtain ⟨t,a,b,x,y⟩ := liftPhases P Q m cop pos (2*d) d (by linarith)
      refine ⟨t, cell _ _ a ?_ ?_, cell _ _ (b-a-1) ?_ ?_,
        cell _ _ b ?_ ?_, cell _ _ (b+a) ?_ ?_⟩ <;> push_cast <;> linarith
  · intro r t w
    by_contra! h
    obtain ⟨a, ha⟩ := folded (Q*t)
    obtain ⟨b, hb⟩ := folded (P*t)
    obtain ⟨u,g,i,j⟩ := w
    have hm := h.trans_le (g (b-a))
    have hu := h.trans_le (j (b+a))
    push_cast at hm hu
    rw [show (P-Q : ℝ)*t-(b-a : ℝ) = (P*t-b)-(Q*t-a) by ring] at hm
    rw [show (P+Q : ℝ)*t-(b+a : ℝ) = (P*t-b)+(Q*t-a) by ring] at hu
    obtain ⟨sep,z,hz⟩ := signs _ _ Q P d ((Q : ℤ)*b-(P : ℤ)*a)
      (by push_cast; ring) hm hu
    exact oddTrap P Q L op oq lt big best P Q d _ _ rfl rfl eq hd
      (h.trans_le (u a)) (h.trans_le (i b)) ha hb sep z hz

theorem oddSpectrum (P Q : ℕ) (op : P % 2 = 1) (oq : Q % 2 = 1)
    (lt : Q < P) (cop : Nat.Coprime P Q) :
    ∃ L, Eligible P Q L ∧ (∀ n, Eligible P Q n → n ≤ L) ∧
      Exact Q P (((L/4 : ℕ) : ℝ)/L) := by
  have ex : ∃ L, Eligible P Q L ∧ (∀ n, Eligible P Q n → n ≤ L) := by
    by_cases a : (2*P+Q)%4 = 1
    · exact ⟨2*P+Q, ⟨Or.inl rfl,a⟩, by unfold Eligible; intro n h; omega⟩
    by_cases b : (P+2*Q)%4 = 1 ∧ 2*P-Q ≤ P+2*Q
    · exact ⟨P+2*Q, ⟨Or.inr (Or.inl rfl),b.1⟩, by unfold Eligible; intro n h; omega⟩
    exact ⟨2*P-Q, ⟨Or.inr (Or.inr rfl),by omega⟩, by unfold Eligible; intro n h; omega⟩
  obtain ⟨L,h,k⟩ := ex
  exact ⟨L,h,k,oddExact P Q L op oq lt cop h k⟩

private theorem active (P Q L : ℕ) (op : P % 2 = 1) (oq : Q % 2 = 1)
    (lt : Q < P) (ok : Eligible P Q L) (best : ∀ n, Eligible P Q n → n ≤ L) :
    (Q % 4 = 3 ∧ L = 2*P+Q) ∨
    (Q % 4 = 1 ∧ P % 4 = 3 ∧ P ≤ 3*Q ∧ L = P+2*Q) ∨
    (Q % 4 = 1 ∧ (P % 4 = 1 ∨ 3*Q ≤ P) ∧ L = 2*P-Q) := by
  have a (h : (2*P+Q)%4 = 1) := best _ ⟨Or.inl rfl,h⟩
  have b (h : (P+2*Q)%4 = 1) := best _ ⟨Or.inr (Or.inl rfl),h⟩
  have c (h : (2*P-Q)%4 = 1) := best _ ⟨Or.inr (Or.inr rfl),h⟩
  unfold Eligible at ok
  by_cases h : Q % 4 = 3
  · have u := a (by omega)
    omega
  have v := c (by omega)
  by_cases k : P % 4 = 3
  · have u := b (by omega)
    omega
  omega

private theorem uniqueValue {q p d e : ℝ} (a : Exact q p d) (b : Exact q p e) : d = e := by
  obtain ⟨t,h⟩ := a.1
  obtain ⟨s,k⟩ := b.1
  exact le_antisymm (b.2 d t h) (a.2 e s k)

private theorem recover (L M : ℕ) (l : L%4 = 1) (m : M%4 = 1)
    (eq : ((L/4 : ℕ) : ℝ)/L = ((M/4 : ℕ) : ℝ)/M) : L = M := by
  have lp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have mp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have a : (L : ℝ) = 4*((L/4 : ℕ) : ℝ)+1 := by exact_mod_cast (show L = 4*(L/4)+1 by omega)
  have b : (M : ℝ) = 4*((M/4 : ℕ) : ℝ)+1 := by exact_mod_cast (show M = 4*(M/4)+1 by omega)
  have c := (div_eq_div_iff lp.ne' mp.ne').mp eq
  have e : (L : ℝ) = M := by
    linarith [congrArg (fun x : ℝ => x*M) a, congrArg (fun x : ℝ => x*L) b]
  exact_mod_cast e

/-- Inverse spectrum at a fixed centre. The larger step determines the smaller. -/
theorem oddCollision (P Q R : ℕ) (op : P % 2 = 1) (oq : Q % 2 = 1) (or' : R % 2 = 1)
    (qr : Q < R) (rp : R < P) (cq : Nat.Coprime P Q) (cr : Nat.Coprime P R) :
    (∃ d, Exact Q P d ∧ Exact R P d) ↔
      P % 4 = 3 ∧ R % 4 = 1 ∧ (Q+P = 2*R ∨ Q+2*R = P) := by
  obtain ⟨L,h,k,u⟩ := oddSpectrum P Q op oq (qr.trans rp) cq
  obtain ⟨M,i,j,v⟩ := oddSpectrum P R op or' rp cr
  have a := active P Q L op oq (qr.trans rp) h k
  have b := active P R M op or' rp i j
  constructor
  · rintro ⟨d,x,y⟩
    have e := recover L M h.2 i.2 ((uniqueValue u x).trans (uniqueValue y v))
    omega
  · intro s
    have e : L = M := by omega
    subst M
    exact ⟨_,u,v⟩

/-- Every fibre in the primitive odd family has at most two steps. -/
theorem noThree (P Q R S : ℕ) (op : P % 2 = 1) (oq : Q % 2 = 1)
    (hr : R % 2 = 1) (hs : S % 2 = 1) (qr : Q < R) (rs : R < S) (sp : S < P)
    (cq : Nat.Coprime P Q) (cr : Nat.Coprime P R) (cs : Nat.Coprime P S) :
    ¬ ∃ d, Exact Q P d ∧ Exact R P d ∧ Exact S P d := by
  rintro ⟨d,a,b,c⟩
  have u := (oddCollision P Q S op oq hs (qr.trans rs) sp cq cs).mp ⟨d,a,c⟩
  have v := (oddCollision P R S op hr hs rs sp cr cs).mp ⟨d,b,c⟩
  omega

theorem sharpTwo : Exact 3 7 (4/17) ∧ Exact 5 7 (4/17) := by
  have h := oddExact 7 5 17 (by decide) (by decide) (by decide) (by decide)
    (by unfold Eligible; omega) (by unfold Eligible; intro n hn; omega)
  obtain ⟨d,a,b⟩ := (oddCollision 7 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mpr (by decide)
  rw [uniqueValue b h] at a
  norm_num at a h ⊢
  exact ⟨a,h⟩

end Runner
