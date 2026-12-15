import Overlap
noncomputable section
open Filter Topology Finset Real
namespace Overlap

def base : ℝ := 1162579 / 1000000
def improved : ℝ := 116257900393 / 100000000000
def mass : ℝ := 43589145600^6 / 9^53
theorem strict : base < improved := by norm_num [base,improved]
theorem pos : 0 < improved := by norm_num [improved]
theorem headroom : improved^124 ≤ mass := by norm_num [improved,mass]

theorem slack :
    124 * log improved < 124 * log base + 84 / 100000 ∧
    248 * log improved < 248 * log base + 84 / 100000000 := by
  have a : 0 < base := by norm_num [base]
  have h := log_le_sub_one_of_pos (div_pos pos a)
  rw [log_div pos.ne' a.ne'] at h
  unfold improved base at *
  constructor <;> linarith

def bound (d a : ℕ) (ε : ℝ) (k : ℕ) :=
  (84*(k : ℝ)+1)^d * exp ((k : ℝ)* (-(a : ℝ)*log base - 84*ε))

theorem decay (d a : ℕ) (ε : ℝ)
    (h : a * log improved < a * log base + 84*ε) :
    ∀ᶠ k : ℕ in atTop, bound d a ε k * improved^(a*k) ≤ 1/4 := by
  let r := exp (-(a : ℝ)*log base - 84*ε + a*log improved)
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d (exp_pos _).le hr).const_mul ((85:ℝ)^d)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
    eventually_ge_atTop 1] with k hk hk'
  have hb : (84*(k : ℝ)+1)^d ≤ (85*(k : ℝ))^d :=
    pow_le_pow_left₀ (by positivity) (by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk'
      linarith) d
  have he : exp ((k : ℝ)* (-(a : ℝ)*log base - 84*ε)) * improved^(a*k) = r^k := by
    unfold r
    rw [← exp_nat_mul, mul_add, exp_add, mul_left_comm (k:ℝ) (a:ℝ),
      exp_nat_mul, exp_nat_mul, exp_nat_mul, exp_log pos, ← pow_mul, Nat.mul_comm k a]
  unfold bound
  rw [mul_assoc,he]
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg (exp_pos _).le k)).trans
  rw [mul_pow,mul_assoc]
  exact le_of_lt hk

/-- External inputs. The counts are totals over the finite sample space,
with no division or implicit independence assumptions. -/
def Counts (k : ℕ) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (_ni : Nonempty I) (t : I → Trial (124*k)),
    (Fintype.card I : ℝ)*mass^k ≤ ∑ i, ((t i).V.card : ℝ) ∧
    (∑ i, ((t i).P.card : ℝ)) ≤ Fintype.card I*(mass^k)^2 * bound 2 124 (1/100000) k ∧
    (∑ i, ((t i).T.card : ℝ)) ≤ Fintype.card I*(mass^k)^3 * bound 6 248 (1/100000000) k

theorem blocks (hc : ∀ᶠ k in atTop, Counts k) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset (Word (124*k)), Good S ∧ improved^(124*k)/2 ≤ S.card := by
  filter_upwards [hc,decay 2 124 (1/100000) (by norm_num; linarith [slack.1]),
    decay 6 248 (1/100000000) (by norm_num; linarith [slack.2])] with k h hp ht
  obtain ⟨I,fi,ni,t,h0,h2,h3⟩ := h
  have hr := pow_pos pos (124*k)
  have hm : improved^(124*k) ≤ mass^k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos pos _).le headroom _
  have hm' := hr.trans_le hm
  apply ensemble t hr hm h0
  · apply (mul_le_mul_of_nonneg_right h2 hr.le).trans
    rw [mul_assoc]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (Fintype.card I : ℝ)*(mass^k)^2 by positivity)
  · apply (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans
    rw [mul_assoc, ← pow_mul improved, show 124*k*2 = 248*k by omega]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht
      (show 0 ≤ (Fintype.card I : ℝ)*(mass^k)^3 by positivity)

theorem pad {n m : ℕ} (h : n ≤ m) (S : Finset (Word n)) (hs : Good S) :
    ∃ T : Finset (Word m), Good T ∧ T.card = S.card := by
  let f : Word n → Word m := fun x i => if hi : i.val < n then x ⟨i.val,hi⟩ else 0
  have at_i (x : Word n) (i : Fin n) : f x (i.castLE h) = x i := by simp [f]
  have inj : Function.Injective f := by
    intro x y eq
    funext i
    rw [← at_i x i,← at_i y i,eq]
  refine ⟨S.image f,?_,Finset.card_image_of_injective _ inj⟩
  intro x hx y hy z hz a b c
  obtain ⟨x,hxs,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hys,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hzs,rfl⟩ := mem_image.mp hz
  obtain ⟨i,hi⟩ := hs x hxs y hys z hzs (mt (congrArg f) a) (mt (congrArg f) b) (mt (congrArg f) c)
  exact ⟨i.castLE h,by simpa only [at_i] using hi⟩

def Achievable (g : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Word n), Good S ∧ c*g^n ≤ S.card

theorem transfer (hc : ∀ᶠ k in atTop, Counts k) : Achievable improved := by
  have h := pos
  refine ⟨1/(2*improved^123),by positivity,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 (blocks hc)
  filter_upwards [eventually_ge_atTop (124*K)] with n hn
  obtain ⟨S,hs,hsize⟩ := hK (n/124) (by omega)
  obtain ⟨T,ht,hcard⟩ := pad (m := n) (by omega) S hs
  refine ⟨T,ht,?_⟩
  rw [hcard]
  apply le_trans _ hsize
  have hp : improved^n ≤ improved^(124*(n/124)+123) :=
    pow_le_pow_right₀ (by norm_num [improved]) (by omega)
  rw [pow_add] at hp
  field_simp
  simpa only [mul_comm] using hp

#print axioms strict
#print axioms headroom
#print axioms slack
#print axioms decay
#print axioms transfer
end Overlap
