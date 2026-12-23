import Parity
import Four
import Scalar

namespace Both
open Joint UPhase
noncomputable section
set_option maxHeartbeats 1500000

-- b₀ and b₁ are the blue probabilities in the two reference parity classes.
def clipped (r : ℝ) := min r 1

theorem clip_error (r s : ℝ) (hs : s ≤ 567/1000) :
    0 ≤ r-clipped r ∧ 866/1000*(r-clipped r) ≤ (r-s)^2-(clipped r-s)^2 := by
  unfold clipped
  rcases le_total r 1 with h|h
  · rw [min_eq_left h]; simp
  rw [min_eq_right h]
  have hprod := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs)
  exact ⟨by linarith, by linarith only [sq_nonneg (r-1), hprod]⟩

def table (b₀ b₁ : Mat) (h₀ : ∀ i j, 0 ≤ b₀ i j ∧ b₀ i j ≤ 1)
    (h₁ : ∀ i j, 0 ≤ b₁ i j ∧ b₁ i j ≤ 1) : Cell where
  x i j := clipped (b₀ i j + b₁ i j)
  y i j := b₀ i j - b₁ i j
  unit i j := ⟨le_min (add_nonneg (h₀ i j).1 (h₁ i j).1) zero_le_one, min_le_right _ _⟩
  cap i j := by
    have h : |b₀ i j - b₁ i j| ≤ clipped (b₀ i j + b₁ i j) := by
      apply le_min <;> rw [abs_le] <;> constructor <;> linarith [h₀ i j,h₁ i j]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem polar (a : ℝ) (x : Fin 7 → ℝ) :
    -(3*a^2 + (∑ i, (x i)^2)/3) ≤
      ((∑ i, x i)^2 - ∑ i, (x i)^2)/3 - 2*a*(∑ i, x i) := by
  linarith only [sq_nonneg (3*a-∑ i, x i)]

def tailSlope (s : ℝ) :=
  4*1462763520*s^3+5*65667072*s^4+6*86507520*s^5+8*1966080*s^7+9*1310720*s^8

theorem tail_cap (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 567/1000) :
    tailSlope s ≤ 1200000000 := by
  have p := pow_le_pow_left₀ lo hi
  unfold tailSlope
  linarith only [p 3,p 4,p 5,p 7,p 8]

structure Square where
  f : Cell
  g : Cell
  h : Cell
  l : Cell

def Square.spread (z : Square) (s : ℝ) :=
  dev s z.f.x+dev s z.g.x+dev s z.h.x+dev s z.l.x

def Square.loss (z : Square) := 45/12*(charge z.f+charge z.g+charge z.h+charge z.l -
    336*(red z.f.y z.g.y z.h.y z.l.y-red z.f.x z.g.x z.h.x z.l.x))

theorem phase_budget (z : Fin 192 → Square) (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100) :
    (∑ i, (z i).loss) ≤ 83250*(∑ i, (z i).spread s) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => parity_face s hs cap (z i).f (z i).g (z i).h (z i).l

/-- Reference polynomial contributions under the external orbit and
projection calculation. The field clip is the mean amount removed. -/
structure Ledger (e : Energy) where
  clip : ℝ
  hp : 0 ≤ clip
  repeated : ℝ
  wedge : ℝ
  opposite : ℝ
  across : ℝ
  cubic : ℝ
  powers : ℝ
  other : ℝ
  hr : 41964011520*(e.m+e.u/2) + 158104289280/7*(e.u/2+e.d) ≤ repeated
  hw : -(60445163520/3)*(e.m-e.a+e.u/2) ≤ wedge
  ho : -(2312110080+1134/1000*660602880)*(e.m+e.d/7) ≤ opposite
  hc : -(13872660480+13377208320+1134/1000*1981808640)*(e.V+2*e.a)/7 ≤ across
  ht : -(9/10)*11560550400*e.V ≤ cubic
  hpow : 112/100*1604321280*e.m ≤ powers
  hother : -(63/10*165150720+16/10*(55050240+82575360+78643200)+
    19/10*(41287680+23592960))*e.V ≤ other

def Ledger.residual {e : Energy} (c : Ledger e) :=
  c.repeated+c.wedge+c.opposite+c.across+c.cubic+c.powers+c.other

theorem reference_bound {e : Energy} (c : Ledger e) : 4400000000*e.V ≤ c.residual := by
  have t := c.ht
  have u := c.hother
  have v := c.hc
  unfold Ledger.residual
  unfold Energy.V at t u v ⊢
  linarith only [t,u,v,c.hr,c.hw,c.ho,c.hpow,e.ha,e.hm,e.hu,e.hb,e.hd]

/-- Both parity probabilities are free. The assignment-count identities
and energy hypotheses are external. -/
theorem comparison :
    ∃ q ∈ Set.Icc (433/1000:ℝ) (434/1000), slope q = 0 ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, P q + 131971153920*(x-q)^2 ≤ P x) ∧
      (∀ (e : Energy) (c : Ledger e) (z : Fin 192 → Square) (D m : ℝ),
        (∑ i, (z i).spread (1-q)) ≤ 3*16384*(e.V-866/1000*c.clip) →
        P q+slope q*(m-q)+c.residual-D ≤ (∑ i, (z i).loss)+tailSlope (1-q)*c.clip →
        P q+308096000*e.V+2300000000*c.clip ≤ D) := by
  obtain ⟨q,hq,h,minimum,_⟩ := continuous_comparison
  refine ⟨q,hq,h,minimum,?_⟩
  intro e c z D m inc count
  have hs : 0 ≤ 1-q := by linarith [hq.2]
  have cap : 1-q ≤ 567/1000 := by linarith [hq.1]
  rw [h] at count
  linarith only [inc,count,reference_bound c,phase_budget z (1-q) hs (by linarith),
    mul_le_mul_of_nonneg_right (tail_cap (1-q) hs cap) c.hp,c.hp]

#print axioms clip_error
#print axioms table
#print axioms polar
#print axioms tail_cap
#print axioms phase_budget
#print axioms comparison
end
end Both
