import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! # High-label four-cycle exclusion in the square-scale blocker graph

The graph records genuine prime divisibilities of translates, not greedily
selected owners. A square-scale window forces small integral cofactors.
Opposite products of a hypothetical four-cycle cancel all four prime labels;
the short window forces the cofactor products, and then offset pairs, to agree.
This does not imply acyclicity or pointwise divergence.
-/
namespace HighBlockerCycle

abbrev Shell (X a : ℕ) : Prop := X ≤ a ∧ a < 2*X
abbrev High (X p : ℕ) : Prop := p.Prime ∧ X < 3*p
def Edge (X n p q : ℕ) : Prop :=
  p ≠ q ∧ ∃ a, Shell X a ∧ p ∣ n-a ∧ q ∣ n-a

private theorem pair_product_large {X p q : ℕ} (hp : High X p) (hq : High X q) :
    X*X < 9*(p*q) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hp.2 (show 0 < 3*q by have := hq.1.pos; omega)
  have h₂ := Nat.mul_le_mul_left X (Nat.le_of_lt hq.2)
  nlinarith only [h₁,h₂]

theorem pair_offset_unique {X n p q a b : ℕ} (hX : 1300 ≤ X)
    (hn : 2*X*X ≤ n) (hp : High X p) (hq : High X q)
    (ha : Shell X a) (hb : Shell X b) (h : p*q ∣ n-a) (h' : p*q ∣ n-b) : a=b := by
  have hlarge : X < p*q := by
    have h := pair_product_large hp hq
    nlinarith only [h, hX, Nat.zero_le (p*q), Nat.zero_le X, Nat.mul_le_mul_right X (show 9 ≤ X by omega)]
  have hna : a < n := by
    have := Nat.mul_le_mul_left (2*X) (show 2 ≤ X by omega)
    unfold Shell at ha
    omega
  have hnb : b < n := by
    have := Nat.mul_le_mul_left (2*X) (show 2 ≤ X by omega)
    unfold Shell at hb
    omega
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  have e₁ : n = a + p*q*u := by omega
  have e₂ : n = b + p*q*v := by omega
  unfold Shell at ha hb
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hm := Nat.mul_le_mul_left (p*q) (show u+1 ≤ v by omega)
    nlinarith only [hm,e₁,e₂,ha.1,ha.2,hb.1,hb.2,hlarge]
  · omega
  · have hm := Nat.mul_le_mul_left (p*q) (show v+1 ≤ u by omega)
    nlinarith only [hm,e₁,e₂,ha.1,ha.2,hb.1,hb.2,hlarge]

theorem triple_labels_impossible {X n a p q r : ℕ} (hX : 1300 ≤ X)
    (hn : 2*X*X ≤ n ∧ n ≤ 4*X*X)
    (ha : Shell X a) (hp : High X p) (hq : High X q) (hr : High X r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hdp : p ∣ n-a) (hdq : q ∣ n-a) (hdr : r ∣ n-a) : False := by
  have hna : a < n := by
    have := Nat.mul_le_mul_left (2*X) (show 2 ≤ X by omega)
    unfold Shell at ha
    omega
  have hcop : (p*q).Coprime r := Nat.coprime_mul_iff_left.2
    ⟨(Nat.coprime_primes hp.1 hr.1).2 hpr, (Nat.coprime_primes hq.1 hr.1).2 hqr⟩
  have hd : p*q*r ∣ n-a := hcop.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes hp.1 hq.1).2 hpq |>.mul_dvd_of_dvd_of_dvd hdp hdq) hdr
  have hle := Nat.le_of_dvd (show 0 < n-a by omega) hd
  have hpair := pair_product_large hp hq
  have h₁ := Nat.mul_lt_mul_of_pos_right hpair (show 0 < 3*r by have := hr.1.pos; omega)
  have h₂ := Nat.mul_le_mul_left (X*X) (Nat.le_of_lt hr.2)
  have h₃ := Nat.mul_le_mul_left (X*X) (show 109 ≤ X by omega)
  have h₄ : p*q*r ≤ 4*X*X := le_trans hle (le_trans (Nat.sub_le ..) hn.2)
  nlinarith only [h₁,h₂,h₃,h₄, Nat.mul_pos (show 0 < X by omega) (show 0 < X by omega)]

theorem small_cofactor {X n a p q : ℕ} (hX : 1300 ≤ X)
    (hn : 2*X*X ≤ n ∧ n ≤ 4*X*X)
    (ha : Shell X a) (hp : High X p) (hq : High X q) (hpq : p ≠ q)
    (hdp : p ∣ n-a) (hdq : q ∣ n-a) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 36 ∧ n-a=k*p*q := by
  have hna : a < n := by
    have := Nat.mul_le_mul_left (2*X) (show 2 ≤ X by omega)
    unfold Shell at ha
    omega
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes hp.1 hq.1).2 hpq).mul_dvd_of_dvd_of_dvd hdp hdq
  have hk1 : 1 ≤ k := by
    by_contra! h
    have : k=0 := by omega
    simp [this] at hk
    omega
  have hprod := pair_product_large hp hq
  have hbound : p*q*k ≤ 4*X*X := by omega
  have hk36 : k ≤ 36 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (p*q) (show 36 ≤ k by omega)
    nlinarith only [hm,hbound,hprod]
  exact ⟨k,hk1,hk36,by simpa [mul_comm,mul_left_comm,mul_assoc] using hk⟩

/-- Integral coefficient separation, with all short-window slack exposed. -/
private theorem coefficient_eq {N W A B P Q : ℤ}
    (hW : 0 ≤ W) (hN : 2592*W < N)
    (hA : 1 ≤ A ∧ A ≤ 1296) (hB : 1 ≤ B ∧ B ≤ 1296)
    (hP : (N-W)^2 ≤ P ∧ P ≤ N^2)
    (hQ : (N-W)^2 ≤ Q ∧ Q ≤ N^2) (he : B*P=A*Q) : A=B := by
  have hNpos : 0 < N := by linarith
  have hsmall : 1296*(2*N*W) < N^2 := by
    nlinarith only [mul_pos hNpos (sub_pos.mpr hN)]
  have forbid (a b p q : ℤ) (ha : 1 ≤ a ∧ a ≤ 1296) (hb : 1 ≤ b)
      (hp : p ≤ N^2) (hq : (N-W)^2 ≤ q)
      (he : b*p=a*q) (hab : b<a) : False := by
    have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ b by omega)
    have h₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ a by omega)
    have h₃ := mul_le_mul_of_nonneg_right (show b ≤ a-1 by omega) (sq_nonneg N)
    have h₄ := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ 2*N*W by positivity)
    have h₅ := mul_nonneg (show 0 ≤ a by omega) (sq_nonneg W)
    nlinarith only [h₁,h₂,h₃,h₄,h₅,hsmall,he]
  rcases lt_trichotomy A B with h | h | h
  · exact False.elim (forbid B A Q P hB hA.1 hQ.2 hP.1 he.symm h)
  · exact h
  · exact False.elim (forbid A B P Q hA hB.1 hP.2 hQ.1 he h)

/-- The arithmetic spine: equal prime-product cancellation cannot support
four distinct offsets when the cofactor products are bounded by 1296. -/
theorem opposite_product_rigidity {N W b₁ b₂ b₃ b₄ A B : ℤ}
    (hW : 0 ≤ W) (hN : 2592*W < N) (hN' : W^2 < N)
    (h₁ : 0 ≤ b₁ ∧ b₁ ≤ W) (h₂ : 0 ≤ b₂ ∧ b₂ ≤ W)
    (h₃ : 0 ≤ b₃ ∧ b₃ ≤ W) (h₄ : 0 ≤ b₄ ∧ b₄ ≤ W)
    (hA : 1 ≤ A ∧ A ≤ 1296) (hB : 1 ≤ B ∧ B ≤ 1296)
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
  have hab := coefficient_eq hW hN hA hB (hbnd _ _ h₁ h₃) (hbnd _ _ h₂ h₄) he
  have hp : (N-b₁)*(N-b₃)=(N-b₂)*(N-b₄) := by
    rw [← hab] at he
    exact mul_left_cancel₀ (show A ≠ 0 by omega) he
  have hbprod (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ W) (hy : 0 ≤ y ∧ y ≤ W) :
      0 ≤ x*y ∧ x*y ≤ W^2 := ⟨mul_nonneg hx.1 hy.1,by simpa [pow_two] using mul_le_mul hx.2 hy.2 hy.1 hW⟩
  have h13 := hbprod _ _ h₁ h₃
  have h24 := hbprod _ _ h₂ h₄
  have hsum : b₁+b₃=b₂+b₄ := by
    rcases lt_trichotomy (b₁+b₃) (b₂+b₄) with h | h | h
    · have hm := mul_le_mul_of_nonneg_left (show b₁+b₃+1 ≤ b₂+b₄ by omega) (show 0 ≤ N by linarith)
      exfalso
      nlinarith only [hp,hm,h13.1,h13.2,h24.1,h24.2,hN']
    · exact h
    · have hm := mul_le_mul_of_nonneg_left (show b₂+b₄+1 ≤ b₁+b₃ by omega) (show 0 ≤ N by linarith)
      exfalso
      nlinarith only [hp,hm,h13.1,h13.2,h24.1,h24.2,hN']
  have hm := congrArg (fun z : ℤ => N*z) hsum
  have hprod : b₁*b₃=b₂*b₄ := by nlinarith only [hp,hm]
  have hm' := congrArg (fun z : ℤ => b₁*z) hsum
  have hz : (b₁-b₂)*(b₁-b₄)=0 := by nlinarith only [hprod,hm']
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- No simple four-cycle in the actual high-prime divisibility graph
in any square-scale shell, including any subgraph of greedy owner edges. -/
theorem no_four_cycle {X n p₁ p₂ p₃ p₄ : ℕ}
    (hX : 1300 ≤ X) (hn : 2*X*X ≤ n ∧ n ≤ 4*X*X)
    (hp₁ : High X p₁) (hp₂ : High X p₂) (hp₃ : High X p₃) (hp₄ : High X p₄)
    (h13 : p₁ ≠ p₃) (h24 : p₂ ≠ p₄)
    (e12 : Edge X n p₁ p₂) (e23 : Edge X n p₂ p₃)
    (e34 : Edge X n p₃ p₄) (e41 : Edge X n p₄ p₁) : False := by
  obtain ⟨h12,a₁,ha₁,d11,d12⟩ := e12
  obtain ⟨h23,a₂,ha₂,d22,d23⟩ := e23
  obtain ⟨h34,a₃,ha₃,d33,d34⟩ := e34
  obtain ⟨h41,a₄,ha₄,d44,d41⟩ := e41
  obtain ⟨k₁,u₁,v₁,w₁⟩ := small_cofactor hX hn ha₁ hp₁ hp₂ h12 d11 d12
  obtain ⟨k₂,u₂,v₂,w₂⟩ := small_cofactor hX hn ha₂ hp₂ hp₃ h23 d22 d23
  obtain ⟨k₃,u₃,v₃,w₃⟩ := small_cofactor hX hn ha₃ hp₃ hp₄ h34 d33 d34
  obtain ⟨k₄,u₄,v₄,w₄⟩ := small_cofactor hX hn ha₄ hp₄ hp₁ h41 d44 d41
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
  have hnlo : 2*(X:ℤ)*X ≤ n := by exact_mod_cast hn.1
  have hW : 0 ≤ W := by dsimp [W]; omega
  have hN : 2592*W < N := by
    dsimp [W,N]
    nlinarith only [hnlo,mul_nonneg (show 0 ≤ (X:ℤ) by omega) (show 0 ≤ 2*(X:ℤ)-2600 by omega),hx]
  have hN' : W^2 < N := by
    dsimp [W,N]
    nlinarith only [hnlo,hx,sq_nonneg (X:ℤ)]
  have krange (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ 36) (hv' : v ≤ 36) :
      (1:ℤ) ≤ (u:ℤ)*v ∧ (u:ℤ)*v ≤ 1296 := by
    have hmul : 1*1 ≤ u*v := Nat.mul_le_mul hu hv
    have hmul' : u*v ≤ 36*36 := Nat.mul_le_mul hu' hv'
    exact_mod_cast (show 1 ≤ u*v ∧ u*v ≤ 1296 by omega)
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
  rcases opposite_product_rigidity hW hN hN' (hb _ ha₁) (hb _ ha₂) (hb _ ha₃) (hb _ ha₄)
      (krange _ _ u₁ u₃ v₁ v₃) (krange _ _ u₂ u₄ v₂ v₄) he with h | h
  · have eq : a₁=a₂ := by omega
    rw [← eq] at d23
    exact triple_labels_impossible hX hn ha₁ hp₁ hp₂ hp₃ h12 h13 h23 d11 d12 d23
  · have eq : a₁=a₄ := by omega
    rw [← eq] at d44
    exact triple_labels_impossible hX hn ha₁ hp₁ hp₂ hp₄ h12 (Ne.symm h41) h24 d11 d12 d44

/-- A genuine four-cycle outside the square-scale endpoint band. The
same high-prime threshold and width do not by themselves exclude it. -/
set_option maxRecDepth 10000 in
theorem outside_band_control :
    High 1300 463 ∧ High 1300 439 ∧ High 1300 467 ∧ High 1300 443 ∧
    Edge 1300 10512453340 463 439 ∧ Edge 1300 10512453340 439 467 ∧
    Edge 1300 10512453340 467 443 ∧ Edge 1300 10512453340 443 463 ∧
    10512453340 > 4*1300*1300 := by
  refine ⟨by norm_num [High],by norm_num [High],by norm_num [High],by norm_num [High],⟨by decide,1300,by decide,by decide,by decide⟩,
    ⟨by decide,1739,by decide,by decide,by decide⟩,⟨by decide,2206,by decide,by decide,by decide⟩,⟨by decide,1763,by decide,by decide,by decide⟩,by decide⟩

/-- Actual triangles can occur even inside the square-scale band. In particular,
the no-four-cycle result is not a general forest theorem. -/
set_option maxRecDepth 10000 in
theorem in_band_triangle_control :
    1300 ≤ (1440:ℕ) ∧ 2*1440*1440 ≤ (4739650:ℕ) ∧ 4739650 ≤ 4*1440*1440 ∧
    High 1440 599 ∧ High 1440 659 ∧ High 1440 719 ∧
    Edge 1440 4739650 599 659 ∧ Edge 1440 4739650 659 719 ∧
    Edge 1440 4739650 719 599 := by
  refine ⟨by decide,by decide,by decide,by norm_num [High],by norm_num [High],
    by norm_num [High],⟨by decide,2758,by decide,by decide,by decide⟩,
    ⟨by decide,1440,by decide,by decide,by decide⟩,
    ⟨by decide,2159,by decide,by decide,by decide⟩⟩

/-- Two triangles sharing an edge would have a four-cycle on their other
four edges, so distinct triangles cannot share an edge. -/
theorem triangles_edge_disjoint {X n p q r s : ℕ}
    (hX : 1300 ≤ X) (hn : 2*X*X ≤ n ∧ n ≤ 4*X*X)
    (hp : High X p) (hq : High X q) (hr : High X r) (hs : High X s)
    (hpq : p ≠ q)
    (epr : Edge X n p r) (erq : Edge X n r q)
    (eqs : Edge X n q s) (esp : Edge X n s p) : r=s := by
  by_contra hrs
  exact no_four_cycle hX hn hp hr hq hs hpq hrs epr erq eqs esp

end HighBlockerCycle

#print axioms HighBlockerCycle.pair_offset_unique
#print axioms HighBlockerCycle.triple_labels_impossible
#print axioms HighBlockerCycle.small_cofactor
#print axioms HighBlockerCycle.opposite_product_rigidity
#print axioms HighBlockerCycle.no_four_cycle
#print axioms HighBlockerCycle.outside_band_control

#print axioms HighBlockerCycle.in_band_triangle_control
#print axioms HighBlockerCycle.triangles_edge_disjoint
