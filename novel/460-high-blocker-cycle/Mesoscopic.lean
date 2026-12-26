import HighBlockerCycle

/-! # Mesoscopic high-label four-cycle exclusion

The fixed cofactor ceiling is unnecessary: the integral separation needs
only twice each opposite cofactor product times the shell width to be below
the translated endpoint. In the actual incidence graph this holds whenever
162 n ≤ X³ and 2X² ≤ n. The previous product-root rigidity is reused after
the opposite coefficient products have cancelled.
-/

namespace HighBlockerCycle

private theorem pair_product_scale {X p q : ℕ} (hp : High X p) (hq : High X q) :
    X*X < 9*(p*q) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hp.2 (show 0 < 3*q by have := hq.1.pos; omega)
  have h₂ := Nat.mul_le_mul_left X (Nat.le_of_lt hq.2)
  nlinarith only [h₁,h₂]

private theorem shell_below_endpoint {X n a : ℕ} (hX : 1300 ≤ X)
    (hn : 2*X*X ≤ n) (ha : Shell X a) : a < n := by
  have := Nat.mul_le_mul_left (2*X) (show 2 ≤ X by omega)
  unfold Shell at ha
  omega

/-- Actual prime products have a cofactor budget depending on the endpoint
and shell size, not on a hardcoded maximum cofactor. -/
theorem cofactor_scale {X n a p q : ℕ} (hX : 1300 ≤ X)
    (hn : 2*X*X ≤ n) (ha : Shell X a)
    (hp : High X p) (hq : High X q) (hpq : p ≠ q)
    (hdp : p ∣ n-a) (hdq : q ∣ n-a) :
    ∃ k : ℕ, 1 ≤ k ∧ k*X*X < 9*n ∧ n-a=k*p*q := by
  have hna := shell_below_endpoint hX hn ha
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes hp.1 hq.1).2 hpq).mul_dvd_of_dvd_of_dvd hdp hdq
  have hk1 : 1 ≤ k := by
    by_contra! h
    have : k=0 := by omega
    simp [this] at hk
    omega
  have hprod := pair_product_scale hp hq
  have hbound : p*q*k ≤ n := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hprod (show 0 < k by omega)
  exact ⟨k,hk1,by nlinarith only [hm,hbound],by simpa [mul_comm,mul_left_comm,mul_assoc] using hk⟩

/-- No third distinct high label can divide an actual translate anywhere
in the wider mesoscopic band. -/
theorem triple_labels_mesoscopic {X n a p q r : ℕ} (hX : 1300 ≤ X)
    (hn : 2*X*X ≤ n) (hscale : 162*n ≤ X*X*X)
    (ha : Shell X a) (hp : High X p) (hq : High X q) (hr : High X r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hdp : p ∣ n-a) (hdq : q ∣ n-a) (hdr : r ∣ n-a) : False := by
  have hna := shell_below_endpoint hX hn ha
  have hcop : (p*q).Coprime r := Nat.coprime_mul_iff_left.2
    ⟨(Nat.coprime_primes hp.1 hr.1).2 hpr, (Nat.coprime_primes hq.1 hr.1).2 hqr⟩
  have hd : p*q*r ∣ n-a := hcop.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes hp.1 hq.1).2 hpq |>.mul_dvd_of_dvd_of_dvd hdp hdq) hdr
  have hle := Nat.le_of_dvd (show 0 < n-a by omega) hd
  have hpair := pair_product_scale hp hq
  have h₁ := Nat.mul_lt_mul_of_pos_right hpair (show 0 < 3*r by have := hr.1.pos; omega)
  have h₂ := Nat.mul_le_mul_left (X*X) (Nat.le_of_lt hr.2)
  have h₃ : p*q*r ≤ n := le_trans hle (Nat.sub_le ..)
  nlinarith only [h₁,h₂,h₃,hscale,Nat.zero_le n]

/-- Exact integral coefficient separation at the dynamic width tariff.
Each of the two individual coefficient products pays its own width. -/
theorem dynamic_coefficient_eq {N W A B P Q : ℤ}
    (hN : 0 < N)
    (hA : 1 ≤ A ∧ 2*A*W < N) (hB : 1 ≤ B ∧ 2*B*W < N)
    (hP : (N-W)^2 ≤ P ∧ P ≤ N^2)
    (hQ : (N-W)^2 ≤ Q ∧ Q ≤ N^2) (he : B*P=A*Q) : A=B := by
  have forbid (a b p q : ℤ) (ha : 1 ≤ a ∧ 2*a*W < N) (hb : 1 ≤ b)
      (hp : p ≤ N^2) (hq : (N-W)^2 ≤ q)
      (he : b*p=a*q) (hab : b<a) : False := by
    have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ b by omega)
    have h₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ a by omega)
    have h₃ := mul_le_mul_of_nonneg_right (show b ≤ a-1 by omega) (sq_nonneg N)
    have h₄ := mul_pos hN (sub_pos.mpr ha.2)
    have h₅ := mul_nonneg (show 0 ≤ a by omega) (sq_nonneg W)
    nlinarith only [h₁,h₂,h₃,h₄,h₅,he]
  rcases lt_trichotomy A B with h | h | h
  · exact False.elim (forbid B A Q P hB hA.1 hQ.2 hP.1 he.symm h)
  · exact h
  · exact False.elim (forbid A B P Q hA hB.1 hP.2 hQ.1 he h)

/-- Two actual cofactor bounds suffice to pay the width tariff.
The constant 162 is only a sufficient scale, not claimed optimal. -/
theorem dynamic_cofactor_tariff {X n u v : ℤ}
    (hX : 1 < X) (hn : X^2 ≤ n) (hscale : 162*n ≤ X^3)
    (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hu' : u*X*X < 9*n) (hv' : v*X*X < 9*n) :
    2*(u*v)*(X-1) < n-X := by
  have hnx : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hpos : 0 < v*X*X := by positivity
  have hprod : (u*X*X)*(v*X*X) < (9*n)*(9*n) :=
    calc
      _ < (9*n)*(v*X*X) := mul_lt_mul_of_pos_right hu' hpos
      _ < _ := mul_lt_mul_of_pos_left hv' (by omega)
  have hscale' := mul_le_mul_of_nonneg_left hscale (show 0 ≤ n by omega)
  have hcancel : (2*u*v*X)*(X^3) < n*(X^3) := by nlinarith only [hprod,hscale']
  have hux : 2*u*v*X < n := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h (show 0 ≤ X^3 by positivity))) hcancel
  have hm := mul_lt_mul_of_pos_right hux (show 0 < X-1 by omega)
  have hlim : n*(X-1) ≤ (n-X)*X := by nlinarith only [hn]
  have hc : (2*(u*v)*(X-1))*X < (n-X)*X := by nlinarith only [hm,hlim]
  by_contra! h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h (show 0 ≤ X by omega))) hc

/-- Dynamic coefficient separation followed by the previously certified
short-window product rigidity with both normalized coefficients equal to one. -/
theorem dynamic_opposite_product_rigidity {N W b₁ b₂ b₃ b₄ A B : ℤ}
    (hW : 0 ≤ W) (hN : 2592*W < N) (hN' : W^2 < N)
    (h₁ : 0 ≤ b₁ ∧ b₁ ≤ W) (h₂ : 0 ≤ b₂ ∧ b₂ ≤ W)
    (h₃ : 0 ≤ b₃ ∧ b₃ ≤ W) (h₄ : 0 ≤ b₄ ∧ b₄ ≤ W)
    (hA : 1 ≤ A ∧ 2*A*W < N) (hB : 1 ≤ B ∧ 2*B*W < N)
    (he : B*((N-b₁)*(N-b₃))=A*((N-b₂)*(N-b₄))) :
    b₁=b₂ ∨ b₁=b₄ := by
  have hNW : 0 ≤ N-W := by linarith
  have hbnd (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ W) (hy : 0 ≤ y ∧ y ≤ W) :
      (N-W)^2 ≤ (N-x)*(N-y) ∧ (N-x)*(N-y) ≤ N^2 := by
    constructor
    · calc
        (N-W)^2 = (N-W)*(N-W) := by ring
        _ ≤ (N-x)*(N-y) := mul_le_mul (by linarith) (by linarith) hNW (by linarith)
    · calc
        (N-x)*(N-y) ≤ N*N := mul_le_mul (by linarith [hx.1]) (by linarith [hy.1]) (by linarith) (by linarith)
        _ = N^2 := by ring
  have hab := dynamic_coefficient_eq (by linarith) hA hB (hbnd _ _ h₁ h₃) (hbnd _ _ h₂ h₄) he
  have hp : (N-b₁)*(N-b₃)=(N-b₂)*(N-b₄) := by
    rw [← hab] at he
    exact mul_left_cancel₀ (show A ≠ 0 by omega) he
  exact opposite_product_rigidity hW hN hN' h₁ h₂ h₃ h₄
    (A := 1) (B := 1) (by norm_num) (by norm_num) (by simpa using hp)

/-- Every endpoint in the original square-scale band is in the wider band. -/
theorem old_band_embeds {X n : ℕ} (hX : 1300 ≤ X) (hn : n ≤ 4*X*X) :
    162*n ≤ X*X*X := by
  have hm := Nat.mul_le_mul_left (X*X) (show 648 ≤ X by omega)
  nlinarith only [hn,hm]

/-- No simple four-cycle in the actual high-prime divisibility graph
in the wider mesoscopic band, including any subgraph of greedy owner edges. -/
theorem no_four_cycle_mesoscopic {X n p₁ p₂ p₃ p₄ : ℕ}
    (hX : 1300 ≤ X) (hn : 2*X*X ≤ n) (hscale : 162*n ≤ X*X*X)
    (hp₁ : High X p₁) (hp₂ : High X p₂) (hp₃ : High X p₃) (hp₄ : High X p₄)
    (h13 : p₁ ≠ p₃) (h24 : p₂ ≠ p₄)
    (e12 : Edge X n p₁ p₂) (e23 : Edge X n p₂ p₃)
    (e34 : Edge X n p₃ p₄) (e41 : Edge X n p₄ p₁) : False := by
  obtain ⟨h12,a₁,ha₁,d11,d12⟩ := e12
  obtain ⟨h23,a₂,ha₂,d22,d23⟩ := e23
  obtain ⟨h34,a₃,ha₃,d33,d34⟩ := e34
  obtain ⟨h41,a₄,ha₄,d44,d41⟩ := e41
  obtain ⟨k₁,u₁,v₁,w₁⟩ := cofactor_scale hX hn ha₁ hp₁ hp₂ h12 d11 d12
  obtain ⟨k₂,u₂,v₂,w₂⟩ := cofactor_scale hX hn ha₂ hp₂ hp₃ h23 d22 d23
  obtain ⟨k₃,u₃,v₃,w₃⟩ := cofactor_scale hX hn ha₃ hp₃ hp₄ h34 d33 d34
  obtain ⟨k₄,u₄,v₄,w₄⟩ := cofactor_scale hX hn ha₄ hp₄ hp₁ h41 d44 d41
  have hab (a : ℕ) (ha : Shell X a) : a ≤ n := by
    have := Nat.mul_le_mul_left (2*X) (show 2 ≤ X by omega)
    unfold Shell at ha
    omega
  have facts (a k p q : ℕ) (ha : Shell X a) (hk : n-a=k*p*q) :
      (n:ℤ)-(a:ℤ)=(k:ℤ)*p*q := by
    have hnat : n = a+k*p*q := by have := hab a ha; omega
    have hint : (n:ℤ) = (a:ℤ)+(k:ℤ)*p*q := by exact_mod_cast hnat
    linarith
  have h₁ := facts _ _ _ _ ha₁ w₁
  have h₂ := facts _ _ _ _ ha₂ w₂
  have h₃ := facts _ _ _ _ ha₃ w₃
  have h₄ := facts _ _ _ _ ha₄ w₄
  let N : ℤ := (n:ℤ)-X
  let W : ℤ := (X:ℤ)-1
  let A : ℤ := (k₁:ℤ)*k₃
  let B : ℤ := (k₂:ℤ)*k₄
  have hx : (1300:ℤ) ≤ X := by exact_mod_cast hX
  have hnlo : 2*(X:ℤ)*X ≤ n := by exact_mod_cast hn
  have hW : 0 ≤ W := by dsimp [W]; omega
  have hN : 2592*W < N := by
    dsimp [W,N]
    nlinarith only [hnlo,mul_nonneg (show 0 ≤ (X:ℤ) by omega) (show 0 ≤ 2*(X:ℤ)-2600 by omega),hx]
  have hN' : W^2 < N := by
    dsimp [W,N]
    nlinarith only [hnlo,hx,sq_nonneg (X:ℤ)]
  have hsc : 162*(n:ℤ) ≤ (X:ℤ)^3 := by
    rw [pow_succ,pow_two]
    exact_mod_cast hscale
  have hnx : (X:ℤ)^2 ≤ n := by nlinarith only [hnlo,sq_nonneg (X:ℤ)]
  have krange (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v)
      (hu' : u*X*X < 9*n) (hv' : v*X*X < 9*n) :
      (1:ℤ) ≤ (u:ℤ)*v ∧ 2*((u:ℤ)*v)*W < N := by
    have hmul : 1*1 ≤ u*v := Nat.mul_le_mul hu hv
    constructor
    · exact_mod_cast (show 1 ≤ u*v by omega)
    · exact dynamic_cofactor_tariff (show 1 < (X:ℤ) by omega) hnx hsc
        (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hu') (by exact_mod_cast hv')
  have hb (a : ℕ) (ha : Shell X a) : 0 ≤ (a:ℤ)-X ∧ (a:ℤ)-X ≤ W := by
    have h₅ : (X:ℤ) ≤ a := by exact_mod_cast ha.1
    have h₆ : (a:ℤ) < 2*(X:ℤ) := by exact_mod_cast ha.2
    dsimp [W]
    omega
  have he : B*((N-((a₁:ℤ)-X))*(N-((a₃:ℤ)-X))) =
      A*((N-((a₂:ℤ)-X))*(N-((a₄:ℤ)-X))) := by
    dsimp [A,B,N]
    have h (a : ℤ) : (n:ℤ)-X-(a-X)=(n:ℤ)-a := by ring
    rw [h,h,h,h,h₁,h₂,h₃,h₄]
    ring
  rcases dynamic_opposite_product_rigidity hW hN hN' (hb _ ha₁) (hb _ ha₂) (hb _ ha₃) (hb _ ha₄)
      (krange _ _ u₁ u₃ v₁ v₃) (krange _ _ u₂ u₄ v₂ v₄) he with h | h
  · have eq : a₁=a₂ := by omega
    rw [← eq] at d23
    exact triple_labels_mesoscopic hX hn hscale ha₁ hp₁ hp₂ hp₃ h12 h13 h23 d11 d12 d23
  · have eq : a₁=a₄ := by omega
    rw [← eq] at d44
    exact triple_labels_mesoscopic hX hn hscale ha₁ hp₁ hp₂ hp₄ h12 (Ne.symm h41) h24 d11 d12 d44


set_option maxRecDepth 10000 in
/-- A genuine triangle outside even the looser 324-scale band,
but inside the wider certified 162-scale band. -/
theorem mesoscopic_triangle_control :
    1300 ≤ (2448:ℕ) ∧ 2*2448*2448 ≤ (46456880:ℕ) ∧
    4*2448*2448 < 46456880 ∧ 2448*2448*2448 < 324*46456880 ∧
    162*46456880 ≤ 2448*2448*2448 ∧
    High 2448 1151 ∧ High 2448 1187 ∧ High 2448 1223 ∧
    Edge 2448 46456880 1151 1187 ∧ Edge 2448 46456880 1187 1223 ∧
    Edge 2448 46456880 1223 1151 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,
    by norm_num [High],by norm_num [High],by norm_num [High],
    ⟨by decide,4822,by decide,by decide,by decide⟩,
    ⟨by decide,2448,by decide,by decide,by decide⟩,
    ⟨by decide,3671,by decide,by decide,by decide⟩⟩

end HighBlockerCycle

#print axioms HighBlockerCycle.cofactor_scale
#print axioms HighBlockerCycle.triple_labels_mesoscopic
#print axioms HighBlockerCycle.dynamic_coefficient_eq
#print axioms HighBlockerCycle.dynamic_cofactor_tariff
#print axioms HighBlockerCycle.dynamic_opposite_product_rigidity
#print axioms HighBlockerCycle.old_band_embeds
#print axioms HighBlockerCycle.no_four_cycle_mesoscopic
#print axioms HighBlockerCycle.mesoscopic_triangle_control
