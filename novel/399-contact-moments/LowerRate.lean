module

public import Alteration

@[expose] public section

/-! Spend the certified margins of Bhandari–Khetan, Appendix A.3.
The probabilistic construction's counts are explicit hypotheses here. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical

variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

noncomputable def avg (w : Ω → ℚ) (f : Ω → ℚ) : ℚ := ∑ i, w i * f i

theorem random_pool (w : Ω → ℚ) (hw : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (r : ℕ) (pool : Ω → Finset (W n)) {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ i, ∃ B ⊆ pool i, Trifferent B ∧ Separated r B ∧
      p * avg w (fun i => (pool i).card) -
      p^2 * avg w (fun i => (close r (pool i)).card) -
      p^3 * avg w (fun i => (bad r (pool i)).card) ≤ B.card := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => yieldAt r p (pool i)) univ_nonempty
  obtain ⟨B,sub,good,sep,gain⟩ := alteration r (pool i) hp hp'
  refine ⟨i,B,sub,good,sep,le_trans ?_ gain⟩
  have h := sum_le_sum (s := univ) fun j m => mul_le_mul_of_nonneg_left (hi j m) (hw j)
  rw [← sum_mul,unit,one_mul] at h
  apply le_trans _ h
  unfold avg yieldAt
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  exact le_of_eq (by ring)

namespace Margins

def g : ℚ := 1162579 / 1000000
def target : ℚ := 11625790039 / 10000000000
def slack : ℚ := 1 + 1 / 200000000
def pairBase : ℚ := g^124 * (1 + 84 / 100000)
def tripleBase : ℚ := g^248 * (1 + 84 / 100000000)
def poolBase : ℚ := 43589145600^6 / 9^53

set_option maxHeartbeats 2000000 in
theorem reserve :
    g < target ∧ target^124 ≤ poolBase ∧
    target^124 * slack ≤ pairBase ∧ (target^124)^2 * slack ≤ tripleBase := by
  unfold target slack pairBase tripleBase g poolBase
  decide +kernel

theorem compound (m : ℕ) : 1 + (m:ℚ)/200000000 ≤ slack^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    have e := mul_le_mul_of_nonneg_right ih (by unfold slack; norm_num : 0 ≤ slack)
    unfold slack at *
    linarith [Nat.cast_nonneg (α := ℚ) m]

def poly (k : ℕ) : ℚ := 84 * k + 1

theorem tail (k : ℕ) (hk : 100000000000 ≤ k) :
    4 * poly k ^ 6 ≤ slack^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have e : (2:ℚ) ≤ slack^200000000 := by
      have := compound 200000000
      norm_num at this
      exact this
    rw [show 100000000000 = (200000000:ℕ) * 500 by decide,pow_mul]
    exact le_trans (by unfold poly; norm_num; decide +kernel) (pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) e 500)
  | succ k hk ih =>
    have big : (100000000000:ℚ) ≤ k := by exact_mod_cast hk
    have nn : 0 ≤ poly k := by unfold poly; linarith
    have step : poly (k+1) ≤ (1 + 1/2000000000) * poly k := by
      unfold poly; rw [Nat.cast_add,Nat.cast_one]; linarith
    have p : 0 ≤ poly (k+1) := by unfold poly; rw [Nat.cast_add,Nat.cast_one]; linarith
    have q := pow_le_pow_left₀ p step 6
    rw [mul_pow] at q
    have growth : (1 + 1/2000000000:ℚ)^6 ≤ slack := by unfold slack; norm_num
    have t := mul_le_mul_of_nonneg_right growth (pow_nonneg nn 6)
    have b := mul_le_mul_of_nonneg_right ih (by unfold slack; norm_num : 0 ≤ slack)
    rw [pow_succ slack]
    linarith only [q,t,b]

theorem quarter {k : ℕ} (hk : 100000000000 ≤ k)
    {a b u v : ℚ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (price : a * slack ≤ b) (budget : u * b^k ≤ v * poly k ^ 6) :
    4 * u * a^k ≤ v := by
  have hδ : 0 < slack := by unfold slack; norm_num
  have t := pow_le_pow_left₀ (mul_nonneg ha hδ.le) price k
  rw [mul_pow] at t
  have e := (mul_le_mul_of_nonneg_left t hu).trans budget
  have pos : 0 < poly k := by unfold poly; linarith [Nat.cast_nonneg (α := ℚ) k]
  apply (mul_le_mul_iff_left₀ (pow_pos pos 6)).mp
  linarith only [e,mul_le_mul_of_nonneg_left (tail k hk) (mul_nonneg hu (pow_nonneg ha k))]

/-- The only input from outside this project is the following three counting
estimates for the encoded random sets. Pair and triple counts are unordered. -/
def Counts (k : ℕ) (N P T : ℚ) : Prop :=
  poolBase^k ≤ N ∧ P * pairBase^k ≤ N^2 * poly k ^ 2 ∧
    T * tripleBase^k ≤ N^3 * poly k ^ 6

theorem thinning_budget {k : ℕ} (hk : 100000000000 ≤ k)
    {N P T : ℚ} (hp : 0 ≤ P) (ht : 0 ≤ T) (counts : Counts k N P T) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ target^(124*k) ≤ 2 * (p*N - p^2*P - p^3*T) := by
  obtain ⟨size,pairs,triples⟩ := counts
  obtain ⟨_,room,price2,price3⟩ := reserve
  have tg : 0 < target := by unfold target; norm_num
  let M := target^(124*k)
  have hm : 0 < M := pow_pos tg _
  have le : M ≤ N := by
    unfold M
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_pos tg 124).le room k).trans size
  have nn := hm.trans_le le
  have hpoly : 1 ≤ poly k := by unfold poly; linarith [Nat.cast_nonneg (α := ℚ) k]
  have p2 : 4 * P * M ≤ N^2 := by
    have cap := pairs.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hpoly (by decide : 2 ≤ 6)) (sq_nonneg _))
    unfold M
    rw [pow_mul]
    exact quarter hk (pow_pos tg _).le hp price2 cap
  have p3 : 4 * T * M^2 ≤ N^3 := by
    unfold M
    rw [pow_mul,← pow_mul,mul_comm k 2,pow_mul]
    exact quarter hk (sq_nonneg _) ht price3 triples
  let p := M / N
  have ep : p * N = M := div_mul_cancel₀ _ nn.ne'
  have pn : 0 ≤ p := div_nonneg hm.le nn.le
  refine ⟨p,pn,(mul_le_mul_iff_left₀ nn).mp (by rw [ep,one_mul]; exact le),?_⟩
  have aa : 4 * P * p ≤ N := by
    apply (mul_le_mul_iff_left₀ nn).mp
    rw [mul_assoc,ep,← sq]
    exact p2
  have bb : 4 * T * p^2 ≤ N := by
    apply (mul_le_mul_iff_left₀ (pow_pos nn 2)).mp
    rw [mul_assoc,← mul_pow,ep]
    linarith only [p3]
  change M ≤ _
  linarith only [ep,mul_le_mul_of_nonneg_right aa pn,mul_le_mul_of_nonneg_right bb pn]

/-- Finite transfer at length 124k. The probabilistic count certificate is
a premise, independent of all the verified deletion and margin arithmetic. -/
theorem lower_transfer {k : ℕ} (hk : 100000000000 ≤ k)
    (w : Ω → ℚ) (hw : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (pool : Ω → Finset (W (124*k))) (r : ℕ)
    (counts : Counts k (avg w fun i => (pool i).card)
      (avg w fun i => (close r (pool i)).card) (avg w fun i => (bad r (pool i)).card)) :
    ∃ i, ∃ B ⊆ pool i, Trifferent B ∧ Separated r B ∧ target^(124*k) ≤ 2 * B.card := by
  obtain ⟨p,hn,hu,y⟩ := thinning_budget hk
    (sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)) counts
  obtain ⟨i,B,sub,good,sep,h⟩ := random_pool w hw unit r pool hn hu
  exact ⟨i,B,sub,good,sep,y.trans (mul_le_mul_of_nonneg_left h (by norm_num))⟩

end Margins
end Contact399
