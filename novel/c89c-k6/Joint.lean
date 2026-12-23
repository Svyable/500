import Weighted

namespace Joint
open Finset
noncomputable section
set_option maxHeartbeats 1600000

/- Each special block has one constant mode and seven difference modes.
The off-diagonal coefficient on the latter belongs to [-1/3,1]. -/
theorem layer_block (a c : ℝ) (x : Fin 7 → ℝ) (lo : -(1:ℝ)/3 ≤ c) (hi : c ≤ 1) :
    -(6*a^2 + 19/6*(∑ i, (x i)^2)) ≤
      c*((∑ i, x i)^2 - ∑ i, (x i)^2) - 2*a*(∑ i, x i) := by
  let b := ∑ i, x i
  have h := sum_nonneg (s := univ) fun i => fun _ => sq_nonneg (7*x i-b)
  simp only [sub_sq,mul_pow,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold b at h
  have r : 0 ≤ 7*(∑ i, (x i)^2) - (∑ i, x i)^2 := by linarith only [h]
  have v : 0 ≤ ∑ i, (x i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [sq_nonneg (6*a-∑ i, x i),r,
    mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg (∑ i, x i)),
    mul_nonneg (sub_nonneg.mpr hi) r, mul_nonneg (sub_nonneg.mpr hi) v,
    mul_nonneg (sub_nonneg.mpr lo) r]

/-- Mean, one-endpoint and two-endpoint squared norms. The two subenergies
are the exceptional polar character in the mean and difference spaces. -/
structure Energy where
  m : ℝ
  u : ℝ
  d : ℝ
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hm : a ≤ m
  hu : 0 ≤ u
  hb : 0 ≤ b
  hd : b ≤ d

def Energy.V (e : Energy) := e.m + e.u + e.d
def Energy.cross (e : Energy) := (e.V + 5*e.a + 13/6*e.b)/7

/-- Contributions after subtracting the scalar tangent, in units of 2⁻⁵⁵.
These hypotheses are supplied by the external enumeration and projection argument. -/
structure Counts (e : Energy) where
  repeated : ℝ
  wedge : ℝ
  opposite : ℝ
  across : ℝ
  star : ℝ
  path : ℝ
  three : ℝ
  powers : ℝ
  higher : ℝ
  hp : 41964011520*(e.m+e.u/2) + 158104289280/7*(e.u/2+e.d) ≤ repeated
  hw : -(60445163520/3)*(e.m-e.a+e.u/2) ≤ wedge
  ho : -(2312110080+1134/1000*660602880)*(e.m+e.d/7) ≤ opposite
  hc : -(13872660480+13377208320+1134/1000*1981808640)*e.cross ≤ across
  hs : -(308/1000)*3*4624220160*(e.m+e.u/2) ≤ star
  ht : -6936330240*((308/1000)*(e.V+2*e.m+e.u)+(e.u/2+e.d)/7) ≤ path
  h3 : -(17/8)*165150720*e.V ≤ three
  hpow : (112/100*1604321280+94/100*1246494720)*e.m ≤ powers
  h4 : -(16/10*(165150720+55050240+82575360+78643200)+
    19/10*(41287680+23592960))*e.V ≤ higher

def Counts.residual {e : Energy} (c : Counts e) :=
  c.repeated+c.wedge+c.opposite+c.across+c.star+c.path+c.three+c.powers+c.higher

theorem reference {e : Energy} (c : Counts e) : 4500000000*e.V ≤ c.residual := by
  have h := c.hc
  have t := c.ht
  have r := c.h3
  have z := c.h4
  unfold Energy.cross at h
  unfold Counts.residual
  unfold Energy.V at h t r z ⊢
  linarith only [h,t,r,z,c.hp,c.hw,c.ho,c.hs,c.hpow,e.ha,e.hm,e.hu,e.hb,e.hd]

structure Face where
  f : Side
  g : Side
  h : Side
  l : Side

def Face.variance (z : Face) (s : ℝ) := dev s z.f+dev s z.g+dev s z.h+dev s z.l
def Face.saving (z : Face) := (45/12)*(bill z.f+bill z.g+bill z.h+bill z.l -
    336*(T z.f z.g z.h z.l - A z.f z.g z.h z.l))

/-- The phase comparison requires no incidence or consistency assumptions. -/
theorem all_faces (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100) (z : Fin 192 → Face) :
    (∑ i, (z i).saving) ≤ 86250 * ∑ i, (z i).variance s := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold Face.saving Face.variance
  linarith only [weighted_face s hs cap (z i).f (z i).g (z i).h (z i).l]

/-- Lower bound in the counted model. The graphon-to-counts bridge is written. -/
theorem rigidity {e : Energy} (c : Counts e) (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100)
    (z : Fin 192 → Face) (inc : (∑ i, (z i).variance s) = 3*16384*e.V)
    (density tangent : ℝ) (count : tangent+c.residual-density ≤ ∑ i, (z i).saving) :
    tangent + 260640000*e.V ≤ density := by
  linarith only [all_faces s hs cap z,inc,count,reference c]

#print axioms layer_block
#print axioms reference
#print axioms all_faces
#print axioms rigidity
end
end Joint
