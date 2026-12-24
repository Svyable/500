module

public import Erdos589Midpoint

/-! Excluding all positive integral gap ratios of bounded height at once. -/

@[expose] public section
open Finset Real EuclideanGeometry
open scoped Classical
namespace Erdos589

/-- Distinct points satisfying p a + q c = (p+q) b are forbidden. -/
def RatioFree {V : Type} [AddCommMonoid V] (H : ℕ) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ p q : ℕ, 0 < p → 0 < q → p + q ≤ H →
    p • a + q • c = (p+q) • b → a = b

variable {H d k j : ℕ}

lemma weighted_square {x y z p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : p*x + q*z = (p+q)*y) :
    (p+q)*y^2 ≤ p*x^2 + q*z^2 ∧ ((p+q)*y^2 = p*x^2 + q*z^2 → x = y) := by
  have he' : (p : ℤ)*x + q*z = (p+(q : ℤ))*y := by exact_mod_cast he
  have hid : (p : ℤ)*x^2 + q*z^2 = (p+(q : ℤ))*y^2 +
      p*((x : ℤ)-y)^2 + q*((z : ℤ)-y)^2 := by
    linear_combination 2*(y : ℤ) * he'
  have h0 : 0 ≤ (q : ℤ)*((z : ℤ)-y)^2 := by positivity
  constructor
  · have hh : ((p : ℤ)+q)*y^2 ≤ (p : ℤ)*x^2 + q*z^2 := by
      rw [hid]
      have : 0 ≤ (p : ℤ)*((x : ℤ)-y)^2 := by positivity
      linarith
    exact_mod_cast hh
  · intro h
    by_contra hn
    have hne : (x : ℤ)-y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    have hh : ((p : ℤ)+q)*y^2 = (p : ℤ)*x^2 + q*z^2 := by exact_mod_cast h
    have h1 : 0 < (p : ℤ)*((x : ℤ)-y)^2 := by positivity
    linarith

lemma sphere_free : RatioFree H (Behrend.sphere d k j : Set (Fin d → ℕ)) := by
  intro a ha b hb c hc p q hp hq _ he
  have hl (i : Fin d) := weighted_square (x := a i) (y := b i) (z := c i) hp hq
    (by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun he i)
  have hs : ∑ i, (p+q)*b i^2 = ∑ i, (p*a i^2 + q*c i^2) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, (mem_filter.mp ha).2,
      (mem_filter.mp hb).2, (mem_filter.mp hc).2, add_mul]
  funext i
  exact (hl i).2 ((sum_eq_sum_iff_of_le (fun i _ => (hl i).1)).mp hs i (mem_univ _))

lemma digit_bound {B : ℕ} {a : Fin d → ℕ} (ha : ∀ i, a i < B) :
    Behrend.map B a < B^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := ih (a := a ∘ Fin.succ) (fun i => ha _)
    rw [Behrend.map_succ', pow_succ]
    have hh := Nat.mul_le_mul_right B h
    rw [Nat.succ_mul] at hh
    have := ha 0
    omega

lemma digit_set (hH : 0 < H) (hd : 0 < d) (hk : 0 < k) :
    ∃ B ⊆ range ((H*k)^d), k^d ≤ B.card * (d*k^2) ∧ RatioFree H (B : Set ℕ) := by
  obtain ⟨j,hj⟩ := Behrend.exists_large_sphere d k
  let A := Behrend.sphere d k j
  let F : (Fin d → ℕ) →+ ℕ := Behrend.map (H*k)
  have hsmall : ∀ a ∈ A, ∀ i, a i < k :=
    fun _ h => Behrend.mem_box.mp (Behrend.sphere_subset_box h)
  have hle : k ≤ H*k := Nat.le_mul_of_pos_left k hH
  have hf : Set.InjOn F (A : Set (Fin d → ℕ)) := by
    intro a ha b hb he
    exact Behrend.map_injOn (d := H*k) (fun i => (hsmall a ha i).trans_le hle)
      (fun i => (hsmall b hb i).trans_le hle) he
  refine ⟨A.image F, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (digit_bound (fun i => (hsmall a ha i).trans_le hle))
  · rw [card_image_of_injOn hf]
    have h := (div_le_iff₀ (by positivity : 0 < ((d*k^2 : ℕ) : ℝ))).mp hj
    exact_mod_cast h
  · intro x hx y hy z hz p q hp hq hsum he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    apply congrArg F
    apply sphere_free (H := H) a ha b hb c hc p q hp hq hsum
    apply Behrend.map_injOn (d := H*k)
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (add_lt_add (Nat.mul_lt_mul_of_pos_left (hsmall a ha i) hp)
        (Nat.mul_lt_mul_of_pos_left (hsmall c hc i) hq)).trans_le
          (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hsum)
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (Nat.mul_lt_mul_of_pos_left (hsmall b hb i) (by omega : 0 < p+q)).trans_le
        (Nat.mul_le_mul_right _ hsum)
    · rw [map_add, map_nsmul, map_nsmul, map_nsmul]
      exact he

lemma ratio_round {x y z : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : (p : ℝ) * x + q * z = (p+(q : ℝ))*y) :
    -((p : ℤ)+q) < (p : ℤ)*⌊x⌋ + q*⌊z⌋ - (p+(q : ℤ))*⌊y⌋ ∧
    (p : ℤ)*⌊x⌋ + q*⌊z⌋ - (p+(q : ℤ))*⌊y⌋ < p + (q : ℤ) := by
  have hp' : (0 : ℝ) < p := by positivity
  have hq' : (0 : ℝ) < q := by positivity
  have ha := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) hp'
  have hb := mul_lt_mul_of_pos_left (Int.lt_floor_add_one z) hq'
  have hc := mul_le_mul_of_nonneg_left (Int.floor_le y) (add_pos hp' hq').le
  have hd := mul_le_mul_of_nonneg_left (Int.floor_le x) hp'.le
  have hf := mul_le_mul_of_nonneg_left (Int.floor_le z) hq'.le
  have hg := mul_lt_mul_of_pos_left (Int.lt_floor_add_one y) (add_pos hp' hq')
  constructor
  ·
    exact_mod_cast (show -((p : ℝ)+q) < (p : ℝ)*⌊x⌋ + q*⌊z⌋ - (p+(q : ℝ))*⌊y⌋ by linarith)
  · exact_mod_cast (show (p : ℝ)*⌊x⌋ + q*⌊z⌋ - (p+(q : ℝ))*⌊y⌋ < p + (q : ℝ) by linarith)

lemma ratio_decode {n K a b c p q : ℕ} {x y z : ℝ} {r : ℤ}
    (hH : 0 < H) (hn : H^2 * K ≤ n) (ha : a < K) (hb : b < K) (hc : c < K)
    (hp : 0 < p) (hq : 0 < q) (hs : p+q ≤ H)
    (hx : ⌊x⌋ ≡ r + H * (a : ℤ) [ZMOD 4 * (n : ℤ)])
    (hy : ⌊y⌋ ≡ r + H * (b : ℤ) [ZMOD 4 * (n : ℤ)])
    (hz : ⌊z⌋ ≡ r + H * (c : ℤ) [ZMOD 4 * (n : ℤ)])
    (he : (p : ℝ)*x + q*z = (p+(q : ℝ))*y) :
    p*a + q*c = (p+q)*b := by
  have h0 : H ≤ n := le_trans (by nlinarith : H ≤ H^2)
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < K)).trans hn)
  have bound (u v : ℕ) (hu : u < K) (hv : v < K) :
      (H : ℤ)*(p*(u : ℤ)+q*(v : ℤ)) < n := by
    have hl : p*u + q*v < H*K :=
      (add_lt_add (Nat.mul_lt_mul_of_pos_left hu hp) (Nat.mul_lt_mul_of_pos_left hv hq)).trans_le
        (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hs)
    have hh := Nat.mul_lt_mul_of_pos_left hl hH
    rw [← mul_assoc H H, ← sq] at hh
    exact_mod_cast hh.trans_le hn
  have h1 := bound a c ha hc
  have h2 := bound b b hb hb
  rw [← add_mul] at h2
  have h3 := ratio_round hp hq he
  have h4 := ((hx.mul_left p).add (hz.mul_left q)).sub (hy.mul_left (p+(q : ℤ)))
  rw [show (p : ℤ)*(r + H*(a : ℤ)) + q*(r + H*(c : ℤ)) -
      (p+(q : ℤ))*(r + H*(b : ℤ)) =
      H*(p*(a : ℤ)+q*(c : ℤ)) - H*((p+(q : ℤ))*b) by ring] at h4
  have h5 : 0 ≤ (H : ℤ)*(p*(a : ℤ)+q*(c : ℤ)) := by positivity
  have h6 : 0 ≤ (H : ℤ)*((p+(q : ℤ))*b) := by positivity
  have heq := small_residue (by omega) (by omega) (by omega) (by omega) (h4.add_left n)
  have hlt : - (H : ℤ) < H*((p : ℤ)*a+q*c-(p+q)*b) ∧
      H*((p : ℤ)*a+q*c-(p+q)*b) < H := by rw [mul_sub]; constructor <;> omega
  have hpos : (0:ℤ) < H := by positivity
  have hlow := lt_of_mul_lt_mul_left (show (H : ℤ)*(-1) < H*((p : ℤ)*a+q*c-(p+q)*b)
    by simpa using hlt.1) hpos.le
  have hhigh := lt_of_mul_lt_mul_left (show H*((p : ℤ)*a+q*c-(p+q)*b) < (H : ℤ)*1
    by simpa using hlt.2) hpos.le
  exact_mod_cast (show (p : ℤ)*a+q*c=(p+q)*b by omega)

variable {W : Type} [Fintype W] [Nonempty W]

/-- Spacing by H absorbs rounding, while the entire weighted sum fits
inside one period. Thus one translate transfers all ratios simultaneously. -/
lemma ratio_transfer {K : ℕ} {B : Finset ℕ} (hb : B ⊆ range K)
    (hfree : RatioFree H (B : Set ℕ)) (hH : 0 < H)
    (hK : H^2*K ≤ Fintype.card W) {f : W → ℝ} (hf : Function.Injective f) :
    ∃ T : Finset W, 3 * B.card ≤ 16 * T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ p q : ℕ, 0 < p → 0 < q → p+q ≤ H →
        (p : ℝ)*f a + q*f c = (p+(q : ℝ))*f b → a = b := by
  let n := Fintype.card W
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨t, S, hs, hinj⟩ := compress hf
  let m : ℤ := 4 * n
  have hm : 0 < m := by unfold m; positivity
  let L := fun a => ⌊t * f a⌋
  let g := fun p : W × ℕ => (L p.1 - (H : ℤ) * p.2) % m
  obtain ⟨r, hr⟩ := large_fiber (S ×ˢ B) (Ico 0 m) g (nonempty_Ico.mpr hm)
    (fun _ _ => mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩)
  let U := (S ×ˢ B).filter (fun p => g p = r)
  have label : ∀ p ∈ U, p.1 ∈ S ∧ p.2 ∈ B ∧ L p.1 ≡ r + (H : ℤ) * p.2 [ZMOD m] := by
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    refine ⟨(mem_product.mp hp').1, (mem_product.mp hp').2, ?_⟩
    have hl : L p.1 - (H : ℤ) * p.2 ≡ r [ZMOD m] := by
      rw [← he]
      unfold g Int.ModEq
      rw [Int.emod_emod]
    simpa using hl.add_right ((H : ℤ) * p.2)
  have small : ∀ b ∈ B, 0 ≤ (H : ℤ) * b ∧ (H : ℤ)*b < m := by
    intro b h
    have hl := Nat.mul_lt_mul_of_pos_left (mem_range.mp (hb h)) hH
    have hh : H*K ≤ n := (Nat.mul_le_mul_right K (by nlinarith : H ≤ H^2)).trans hK
    have : (H : ℤ)*b < n := by exact_mod_cast hl.trans_le hh
    unfold m
    exact ⟨by positivity, by omega⟩
  have inj : Set.InjOn Prod.fst (U : Set (W × ℕ)) := by
    intro p hp q hq he
    obtain ⟨_, hbp, h1⟩ := label p hp
    obtain ⟨_, hbq, h2⟩ := label q hq
    rw [he] at h1
    have heq := Int.ModEq.add_left_cancel' r (h1.symm.trans h2)
    obtain ⟨h3,h4⟩ := small _ hbp
    obtain ⟨h5,h6⟩ := small _ hbq
    have hsame := mul_left_cancel₀ (by positivity : (H : ℤ) ≠ 0)
      (small_residue h3 h4 h5 h6 heq)
    exact Prod.ext he (by exact_mod_cast hsame)
  refine ⟨U.image Prod.fst, ?_, ?_⟩
  · rw [card_image_of_injOn inj]
    have hc : (Ico 0 m).card = 4 * n := by rw [Int.card_Ico]; unfold m; omega
    rw [card_product, hc] at hr
    change 3 * n ≤ _ at hs
    apply Nat.le_of_mul_le_mul_left _ hn
    change S.card * B.card ≤ 4 * n * U.card at hr
    nlinarith [Nat.mul_le_mul_right (B.card) hs]
  · intro a ha b hB c hc u v hu hv huv he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hB
    obtain ⟨s, hS, rfl⟩ := mem_image.mp hc
    obtain ⟨hpa, hpb, h1⟩ := label p hp
    obtain ⟨hqa, hqb, h2⟩ := label q hq
    obtain ⟨_, hsb, h3⟩ := label s hS
    have heq := ratio_decode hH hK (mem_range.mp (hb hpb)) (mem_range.mp (hb hqb))
      (mem_range.mp (hb hsb)) hu hv huv (x := t * f p.1) (y := t * f q.1)
      (z := t * f s.1) h1 h2 h3 (by linear_combination t * he)
    have hsame := hfree _ hpb _ hqb _ hsb u v hu hv huv (by simpa only [smul_eq_mul] using heq)
    rw [hsame] at h1
    exact hinj _ hpa _ hqa (h1.trans h2.symm)

/-- Arbitrary real planar coordinates. No restriction on dimension of
a prior grid, sparsity, or realization of other collinearities. -/
theorem ratio_extraction (S : Finset ℝ²) (hH : 0 < H) (hd : 0 < d) (hk : 0 < k)
    (hn : H^2 * (H*k)^d ≤ S.card) :
    ∃ T ⊆ S, RatioFree H (T : Set ℝ²) ∧ 3 * k^d ≤ 16 * T.card * (d*k^2) := by
  have hs : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hn)
  let : Nonempty ↥S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  let v := fun a : ↥S => fun i => a.val i
  have hi : Function.Injective v := by
    intro a b h
    exact Subtype.ext (by ext i; exact congrFun h i)
  obtain ⟨x,hx,_⟩ := separate (univ.image (fun p : ↥S × ↥S => v p.1 - v p.2))
  have hf : Function.Injective (fun a => x (v a)) := by
    intro a b h
    apply hi
    apply sub_eq_zero.mp
    exact hx _ (mem_image.mpr ⟨(a,b), mem_univ _, rfl⟩)
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
  obtain ⟨B, hb, hsize, hfree⟩ := digit_set hH hd hk
  obtain ⟨U,hu,he⟩ := ratio_transfer hb hfree hH (by simpa using hn) hf
  refine ⟨U.image Subtype.val, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    exact p.property
  · intro a ha b hB c hc p q hp hq hsum h
    obtain ⟨u,hu',rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hB
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    apply congrArg Subtype.val
    apply he u hu' w hw z hz p q hp hq hsum
    have hv : p • v u + q • v z = (p+q) • v w := by
      funext i
      exact congrArg (fun y : ℝ² => y i) h
    have hv' := congrArg x hv
    rw [map_add, map_nsmul, map_nsmul, map_nsmul] at hv'
    simpa only [nsmul_eq_mul, Nat.cast_add] using hv'
  · rw [card_image_of_injective _ Subtype.val_injective]
    exact (Nat.mul_le_mul_left 3 hsize).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hu)

#print axioms ratio_extraction

open Filter

/-- A power-size cutoff for the denominators costs an arbitrarily small
power of density. All ratios up to the cutoff are excluded on the same set. -/
theorem ratio_growth {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ², S.card = n →
      ∃ T ⊆ S, RatioFree ⌊(n : ℝ)^δ⌋₊ (T : Set ℝ²) ∧
        (n : ℝ)^(1-η) ≤ T.card := by
  obtain ⟨d,hd⟩ := exists_nat_gt (7 / η)
  have hd0 : 0 < d := by
    exact_mod_cast (show (0 : ℝ) < d by exact (by positivity : (0 : ℝ) < 7 / η).trans hd)
  let t : ℝ := 1 / (d + 2 : ℝ)
  let δ : ℝ := t / (d + 2 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have ht1 : t * (d + 2 : ℝ) = 1 := div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ * (d + 2 : ℝ) = t := div_mul_cancel₀ _ (by positivity)
  have hsmall : 7*t < η := by
    unfold t
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hη).mp hd]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (eventually_ge_atTop (16 * (d : ℝ)))]
    with n hn hl
  intro S hs
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have h2 : 2 ≤ (n : ℝ)^δ := by linarith
  let K := ⌈(n : ℝ)^t⌉₊
  let L := ⌊(n : ℝ)^δ⌋₊
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hL : 0 < L := Nat.floor_pos.mpr (by linarith)
  have hKup : (K : ℝ) ≤ (n : ℝ)^(t+δ) := by
    rw [Real.rpow_add h0]
    have h := Real.one_le_rpow h1 ht.le
    unfold K
    nlinarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (n : ℝ)^t)]
  have hLup : (L : ℝ) ≤ (n : ℝ)^δ := Nat.floor_le (by positivity)
  have hfit : L^2 * (L*K)^d ≤ S.card := by
    rw [hs]
    suffices (L : ℝ)^2 * ((L : ℝ)*K)^d ≤ n by exact_mod_cast this
    calc
      _ ≤ ((n : ℝ)^δ)^2 * ((n : ℝ)^δ * (n : ℝ)^(t+δ))^d := by gcongr
      _ = (n : ℝ)^(δ + δ + (δ + (t + δ)) * d) := by
        rw [sq, ← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_natCast,
          ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
      _ ≤ (n : ℝ)^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = n := Real.rpow_one _
  obtain ⟨T,hT,hf,hsize⟩ := ratio_extraction S hL hd0 hK hfit
  refine ⟨T,hT,hf,?_⟩
  have hsize' : 3 * (K : ℝ)^d ≤ 16 * T.card * ((d : ℝ)*K^2) := by exact_mod_cast hsize
  have hlow : (n : ℝ)^(t*d) ≤ (K : ℝ)^d := by
    rw [Real.rpow_mul h0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hup : 16 * (d : ℝ) * (K : ℝ)^2 ≤ (n : ℝ)^(δ + ((t+δ)+(t+δ))) := by
    rw [Real.rpow_add h0, Real.rpow_add h0, sq]
    exact mul_le_mul hl (mul_le_mul hKup hKup (by positivity) (by positivity))
      (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 16 * (d : ℝ) * (K : ℝ)^2 by positivity)
  calc
    _ ≤ (n : ℝ)^(1-η) * (n : ℝ)^(δ + ((t+δ)+(t+δ))) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    _ ≤ (n : ℝ)^(t*d) := by
      rw [← Real.rpow_add h0]
      apply Real.rpow_le_rpow_of_exponent_le h1
      nlinarith
    _ ≤ _ := by nlinarith [show 0 ≤ (K : ℝ)^d by positivity]

#print axioms ratio_growth

/-- The ratio obstruction to polynomial upper bounds in Erdős 589.
Every example with cap n^a has an induced subset avoiding all ratios of
height up to n^δ, still containing more than n^(3-2a-ε) non-midpoint
collinear triples. There is no no-four hypothesis. -/
theorem ratio_pressure {a ε : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ², S.card = n →
      (∀ I ⊆ S, NonCollinearFor 3 (I : Set ℝ²) → (I.card : ℝ) ≤ (n : ℝ)^a) →
      ∃ T ⊆ S, RatioFree ⌊(n : ℝ)^δ⌋₊ (T : Set ℝ²) ∧
        (n : ℝ)^(1-ε) ≤ T.card ∧ (n : ℝ)^(3-2*a-ε) < (skew T).card := by
  let η := min ((1-a)/8) (ε/8)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hsmall : η ≤ (1-a)/8 := min_le_left _ _
  have he : η ≤ ε/8 := min_le_right _ _
  obtain ⟨δ, hδ, hext⟩ := ratio_growth hη
  obtain ⟨N,hN⟩ := eventually_atTop.mp (skew_exponent
    (by linarith : a + 2*η < 1) hη)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^(1-η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-η)).comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hext, hlim.eventually (eventually_ge_atTop (N : ℝ)),
    eventually_ge_atTop 1] with n hn hlarge hn1
  intro S hs hcap
  obtain ⟨T, ht, hf, hsize⟩ := hn S hs
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have htN : N ≤ T.card := by exact_mod_cast hlarge.trans hsize
  have hpow (b : ℝ) (hb : 0 ≤ b) : (n : ℝ)^((1-η)*b) ≤ (T.card : ℝ)^b := by
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hsize hb
  have hcap' : ∀ I ⊆ T, NonCollinearFor 3 (I : Set ℝ²) →
      (I.card : ℝ) ≤ (T.card : ℝ)^(a + 2*η) := by
    intro I hi h
    refine (hcap I (hi.trans ht) h).trans (le_trans ?_ (hpow _ (by positivity)))
    apply Real.rpow_le_rpow_of_exponent_le h1
    nlinarith
  refine ⟨T,ht,hf,(Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans hsize,?_⟩
  have h := hN T.card htN T rfl hcap'
  apply lt_of_le_of_lt _ h
  apply le_trans _ (hpow _ (by linarith))
  apply Real.rpow_le_rpow_of_exponent_le h1
  nlinarith

#print axioms ratio_pressure

/-- A bounded integral parametrization of three points on a line
supplies a forbidden ratio after sorting the parameters. -/
lemma ordered_digits {T : Finset ℝ²} (hf : RatioFree H (T : Set ℝ²))
    (u v : ℝ²) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c ≤ H)
    (haT : (a : ℝ) • u + v ∈ T) (hbT : (b : ℝ) • u + v ∈ T)
    (hcT : (c : ℝ) • u + v ∈ T) :
    (a : ℝ) • u + v = (b : ℝ) • u + v := by
  apply hf _ haT _ hbT _ hcT (c-b) (b-a) (by omega) (by omega) (by omega)
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_sub hab.le, Nat.cast_sub hbc.le]
  module

def Faithful {d k : ℕ} (F : (Fin d → Fin k) → ℝ²) : Prop :=
  ∀ a b c, a ≠ b → ∀ t : ℝ, t • (F b - F a) + F a = F c →
    ∀ i, t * ((b i).val - ((a i).val : ℝ)) + (a i).val = (c i).val

lemma grid_free {F : (Fin d → Fin k) → ℝ²} (hr : Faithful F)
    {T : Finset ℝ²} (hs : (T : Set ℝ²) ⊆ Set.range F)
    (hk : k ≤ H) (hf : RatioFree H (T : Set ℝ²)) :
    NonCollinearFor 3 (T : Set ℝ²) := by
  intro A hA hfin h3 hcol
  rw [Set.ncard_eq_toFinset_card A hfin] at h3
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp h3
  have hx : x ∈ A := hfin.mem_toFinset.mp (by rw [he]; simp)
  have hy : y ∈ A := hfin.mem_toFinset.mp (by rw [he]; simp)
  have hz : z ∈ A := hfin.mem_toFinset.mp (by rw [he]; simp)
  obtain ⟨a,rfl⟩ := hs (hA hx)
  obtain ⟨b,rfl⟩ := hs (hA hy)
  obtain ⟨c,rfl⟩ := hs (hA hz)
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (hcol.mem_affineSpan_of_mem_of_ne hx hy hz hxy)
  rw [AffineMap.lineMap_apply_module'] at ht
  have hab : a ≠ b := fun h => hxy (congrArg F h)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  let X := (a i).val
  let Y := (b i).val
  let Z := (c i).val
  have hd : (Y : ℝ) - X ≠ 0 :=
    sub_ne_zero.mpr (fun h => hi (Fin.ext (by exact_mod_cast h.symm)))
  let u := ((Y : ℝ)-X)⁻¹ • (F b - F a)
  let v := F a - (X : ℝ) • u
  have hdir : ((Y : ℝ)-X) • u = F b - F a := smul_inv_smul₀ hd _
  have ex : (X : ℝ) • u + v = F a := by unfold v; abel
  have ey : (Y : ℝ) • u + v = F b := by
    rw [sub_smul] at hdir
    unfold v
    rw [add_sub_left_comm, hdir]
    abel
  have ez : (Z : ℝ) • u + v = F c := by
    have h : (Z : ℝ) = t * ((Y : ℝ)-X) + X := (hr _ _ _ hab t ht i).symm
    rw [h, add_smul, mul_smul, hdir, add_assoc, ex, ht]
  have hxt : (X : ℝ) • u + v ∈ T := ex.symm ▸ hA hx
  have hyt : (Y : ℝ) • u + v ∈ T := ey.symm ▸ hA hy
  have hzt : (Z : ℝ) • u + v ∈ T := ez.symm ▸ hA hz
  have h₁ : X ≠ Y := fun h => hxy (ex.symm.trans (h ▸ ey))
  have h₂ : X ≠ Z := fun h => hxz (ex.symm.trans (h ▸ ez))
  have h₃ : Y ≠ Z := fun h => hyz (ey.symm.trans (h ▸ ez))
  have hxH : X ≤ H := (a i).isLt.le.trans hk
  have hyH : Y ≤ H := (b i).isLt.le.trans hk
  have hzH : Z ≤ H := (c i).isLt.le.trans hk
  have hcases : X < Y ∧ Y < Z ∨ X < Z ∧ Z < Y ∨ Y < X ∧ X < Z ∨
      Y < Z ∧ Z < X ∨ Z < X ∧ X < Y ∨ Z < Y ∧ Y < X := by omega
  rcases hcases with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
  · exact hxy (ex.symm.trans ((ordered_digits hf u v h j hzH hxt hyt hzt).trans ey))
  · exact hxz (ex.symm.trans ((ordered_digits hf u v h j hyH hxt hzt hyt).trans ez))
  · exact hxy.symm (ey.symm.trans ((ordered_digits hf u v h j hzH hyt hxt hzt).trans ex))
  · exact hyz (ey.symm.trans ((ordered_digits hf u v h j hxH hyt hzt hxt).trans ez))
  · exact hxz.symm (ez.symm.trans ((ordered_digits hf u v h j hyH hzt hxt hyt).trans ex))
  · exact hyz.symm (ez.symm.trans ((ordered_digits hf u v h j hxH hzt hyt hxt).trans ey))

/-- Any power saving requires polynomial alphabet growth in a faithful
grid construction, even after arbitrary thinning and projection. -/
theorem grid_barrier {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ d k : ℕ, (k : ℝ) ≤ (n : ℝ)^δ →
      ∀ F : (Fin d → Fin k) → ℝ², Faithful F →
      ∀ S : Finset ℝ², S.card = n → (S : Set ℝ²) ⊆ Set.range F →
      ∃ T ⊆ S, NonCollinearFor 3 (T : Set ℝ²) ∧ (n : ℝ)^(1-η) ≤ T.card := by
  obtain ⟨δ, hd, h⟩ := ratio_growth hη
  refine ⟨δ, hd, ?_⟩
  filter_upwards [h] with n hn
  intro d k hk F hr S hs hsub
  obtain ⟨T,hT,hf,hcard⟩ := hn S hs
  exact ⟨T,hT,grid_free hr ((coe_subset.mpr hT).trans hsub) (Nat.le_floor hk) hf,hcard⟩

#print axioms grid_barrier

end Erdos589
