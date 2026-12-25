module
public import OptimizedCorner
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B A T U : ℤ}

/-- Exact count-defect tariff: the two inequalities below price n<k
by Young and n>k by a cardinal-dependent Cauchy bound. -/
def tightErr (S B : ℤ) (Y w : Idx k → ℤ) (y : ℤ) :=
  B * gap S Y w y + 2*(k:ℤ)*variance Y w B y

theorem tight_signed_sum (L : Sweep X Y w S) (hs : 0 ≤ S)
    (_sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : S = k*B+A) (ha : 0 ≤ A) (hb : 16*A ≤ B) (bp : 0 < B)
    (hk : 0 < k) (y : ℤ) :
    |(∑ x ∈ board S, fieldAt X Y w B x y) - B*A| ≤ tightErr S B Y w y := by
  let n := ((line Y w y).card:ℤ)
  let g := gap S Y w y
  let V := variation Y w B y
  let v := variance Y w B y
  have gn : 0 ≤ g := gap_nonneg L hs y
  have vp : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have kp : (1:ℤ) ≤ k := by omega
  have he := mul_le_mul_of_nonneg_right kp vp
  have bg := mul_nonneg bp.le gn
  have v0 : 0 ≤ V := sum_nonneg fun _ _ => abs_nonneg _
  have hi := integrate L (fun x => x) rfl B y
  rw [hi]
  have hv := sq_sum_le_card_mul_sum_sq (s := line Y w y) (f := fun i => |w i-B|)
  simp only [sq_abs] at hv
  change V^2 ≤ n*v at hv
  have va : |∑ i ∈ line Y w y, (w i-B)| ≤ V := abs_sum_le_sum_abs _ _
  rw [abs_le] at va
  have gd : (∑ i ∈ line Y w y, (w i-B)) = k*B+A-g-n*B := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold g n gap
    rw [hS]
    ring
  rw [gd] at va
  have eq : (∑ i ∈ line Y w y, w i*(w i-B)) - B*A =
      v - B*g - B^2*(n-(k:ℤ)) := by
    simp_rw [show ∀ t : ℤ, t*(t-B) = B*(t-B)+(t-B)^2 by intro t; ring]
    rw [sum_add_distrib,← mul_sum,gd]
    unfold v variance
    ring
  rw [eq,abs_le]
  change -(B*g+2*(k:ℤ)*v) ≤ v-B*g-B^2*(n-(k:ℤ)) ∧
    v-B*g-B^2*(n-(k:ℤ)) ≤ B*g+2*(k:ℤ)*v
  rcases lt_trichotomy n (k:ℤ) with h|h|h
  · let q := (k:ℤ)-n
    have qp : 1 ≤ q := by unfold q; omega
    have qb : q*B ≤ g+V := by unfold q; linarith only [va.2,ha]
    have bill : q*B^2 ≤ 2*B*g+V^2 := by
      linarith only [mul_le_mul_of_nonneg_right qb bp.le,
        sq_nonneg (B-V),mul_le_mul_of_nonneg_right qp (sq_nonneg B)]
    have nv : (n+1)*v ≤ (k:ℤ)*v := mul_le_mul_of_nonneg_right (by omega) vp
    have pos : 0 ≤ q*B^2 := by positivity
    unfold q at bill pos
    constructor <;> linarith only [bill,hv,nv,he,vp,bg,pos]
  · rw [h]
    constructor <;> linarith only [he,vp,bg]
  · let q := n-(k:ℤ)
    have qp : 1 ≤ q := by unfold q; omega
    have qB : q*B ≤ A+V := by unfold q; linarith only [va.1,gn]
    have sep : 15*q*B ≤ 16*V := by
      linarith only [qB,hb,mul_le_mul_of_nonneg_right qp bp.le]
    have sq := pow_le_pow_left₀ (show 0 ≤ 15*q*B by positivity) sep 2
    have coef : 256*n ≤ 225*q*(2*(k:ℤ)+1) := by
      have p := mul_le_mul_of_nonneg_right qp (show 0 ≤ (k:ℤ) by omega)
      have r := mul_le_mul_of_nonneg_left kp (show 0 ≤ q by omega)
      have nz : 0 ≤ q*(k:ℤ) := by positivity
      unfold q at p r nz ⊢
      linarith only [p,r,nz]
    have bill : q*B^2 ≤ (2*(k:ℤ)+1)*v := by
      apply le_of_mul_le_mul_left _ (show 0 < 225*q by positivity)
      linarith only [sq,hv,mul_le_mul_of_nonneg_right coef vp]
    have pos : 0 ≤ q*B^2 := by positivity
    unfold q at bill pos
    constructor <;> linarith only [bill,he,vp,bg,pos]

theorem tight_err_bound (L : Sweep X Y w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B) (_bp : 0 < B) :
    ∑ y ∈ board S, tightErr S B Y w y ≤
      B*holes w S + 4*(k:ℤ)*B*energy w B := by
  unfold tightErr variance
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_gap L hs,sum_lines L]
  have h : ∑ i, w i*(w i-B)^2 ≤ 2*B*energy w B := by
    unfold energy
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sz i).2 (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(k:ℤ) by positivity)]

theorem tight_err_pos (L : Sweep X Y w S) (hs : 0 ≤ S) (bp : 0 < B) (y) :
    B*gap S Y w y ≤ tightErr S B Y w y := by
  have h := mul_nonneg bp.le (gap_nonneg L hs y)
  have v : 0 ≤ variance Y w B y := sum_nonneg fun _ _ => sq_nonneg _
  unfold tightErr
  linarith only [h,mul_nonneg (Int.natCast_nonneg k) v]

theorem tight_compare_row (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : S = k*B+A) (ha : 0 ≤ A) (hb : 16*A ≤ B) (bp : 0 < B)
    (hk : 0 < k) (ht : 6*U < B) (hu : A ≤ U)
    {z} (good : Good Y w S B U z) (y : ℤ) :
    B*variation Y w B z ≤
      4*(∑ x ∈ board S, polarity (fieldAt X Y w B x z)*fieldAt X Y w B x y)
      + 12*tightErr S B Y w y + 12*B*gap S Y w z := by
  let f := fieldAt X Y w B
  let d := fun x => miss X Y w S B x y + miss X Y w S B x z
  have dp (x) : 0 ≤ d x := by
    unfold d miss
    split_ifs <;> omega
  have dm : ∑ x ∈ board S, d x = gap S Y w y*B + gap S Y w z*B := by
    unfold d
    rw [sum_add_distrib,miss_sum L hs,miss_sum L hs]
  have mass : B*variation Y w B z ≤ 2*∑ x ∈ board S, |f x z| := by
    unfold f variation
    rw [integrate L (fun t => |t|) (abs_zero) B z,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_right (sz i).1 (abs_nonneg (w i-B))]
  have gn := mul_nonneg bp.le (gap_nonneg L hs z)
  have ref : |(∑ x ∈ board S, f x z)-B*A| ≤ B*gap S Y w z + U*variation Y w B z := by
    have hn := good_size L hs (B := B) (T := U) (by omega) ht (by omega) good
    have eq : (∑ x ∈ board S, f x z) = B*(A-gap S Y w z)+variance Y w B z := by
      unfold f
      rw [integrate L (fun t => t) rfl B z]
      simp_rw [show ∀ t : ℤ, t*(t-B) = B*(t-B)+(t-B)^2 by intro t; ring]
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hn]
      unfold gap variance
      rw [hS]
      ring
    have v0 : 0 ≤ variance Y w B z := sum_nonneg fun _ _ => sq_nonneg _
    have v1 : variance Y w B z ≤ U*variation Y w B z := by
      unfold variance variation
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h := tile_bound good hi
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr (by omega)) (abs_nonneg _)
    rw [eq,abs_le]
    constructor <;> linarith
  have tar := tight_signed_sum L hs sz hS ha hb bp hk y
  rw [abs_le] at ref tar
  have tv := tight_err_pos L hs bp y
  have gy := mul_nonneg bp.le (gap_nonneg L hs y)
  have vp : 0 ≤ variation Y w B z := sum_nonneg fun _ _ => abs_nonneg _
  have uv := mul_le_mul_of_nonneg_right ht.le vp
  change B*variation Y w B z ≤ 4*(∑ x ∈ board S, polarity (f x z)*f x y) + 12*tightErr S B Y w y
    + 12*B*gap S Y w z
  change _ ≤ (∑ x ∈ board S, f x y)-B*A ∧ (∑ x ∈ board S, f x y)-B*A ≤ _ at tar
  rcases le_total y z with h|h
  · have p (x) (hx : x ∈ board S) : |f x z| ≤ polarity (f x z)*f x y +
        (f x y-f x z) + 2*d x := directed (dp x) (transport bp L M sz hx h)
    have t := sum_le_sum p
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,dm] at t
    linarith only [t,mass,tar,ref,tv,gy,gn,uv,mul_nonneg bp.le vp]
  · have p (x) (hx : x ∈ board S) : |f x z| ≤ polarity (f x z)*f x y +
        (f x z-f x y) + 2*d x := by
      apply reverse_directed (dp x)
      unfold d
      rw [add_comm (miss _ _ _ _ _ _ _)]
      exact transport bp L M sz hx h
    have t := sum_le_sum p
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,dm] at t
    linarith only [t,mass,tar,ref,tv,gy,gn,uv,mul_nonneg bp.le vp]

/-- Dualize the variation of a single regular slice against its signs.
After swapping sums the entire perpendicular family pays just its signed error. -/
theorem tight_collective (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : S = k*B+A) (ha : 0 ≤ A) (hb : 16*A ≤ B) (bp : 0 < B)
    (hk : 0 < k) (ht : 6*U < B) (hu : A ≤ U)
    {z} (good : Good Y w S B U z) :
    S*(B*variation Y w B z) ≤ S*(4*B*A+12*B*gap S Y w z) +
      16*(B*holes w S + 4*(k:ℤ)*B*energy w B) := by
  have row := sum_le_sum (s := board S) fun y _ =>
    tight_compare_row L M hs sz hS ha hb bp hk ht hu good y
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,← mul_sum,← mul_sum,
    nsmul_eq_mul,nsmul_eq_mul,board_size hs,sum_comm] at row
  have p (x) (_ : x ∈ board S) :
      (∑ y ∈ board S, polarity (fieldAt X Y w B x z)*fieldAt X Y w B x y)
        ≤ B*A+tightErr S B X w x := by
    rw [← mul_sum]
    simp_rw [swap_field X Y w B x]
    have h := tight_signed_sum M hs sz hS ha hb bp hk x
    rw [abs_le] at h
    unfold polarity
    split <;> linarith only [h,mul_nonneg bp.le ha]
  have q := sum_le_sum p
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,board_size hs] at q
  linarith only [row,q,tight_err_bound L hs sz bp,tight_err_bound M hs sz bp]

/-- The integer count of tiles on every coarse line is at most 2k,
not 4k: the extra width U is strictly less than half a base. -/
theorem tight_line_card (L : Sweep X Y w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hU : k*B ≤ S ∧ S ≤ k*B+U) (h6 : 6*U < B) (up : 0 < U) (y : ℤ) :
    ((line Y w y).card:ℤ) ≤ 2*k := by
  have bp : 0 < B := by omega
  have gn := gap_nonneg L hs y
  unfold gap at gn
  have h := sum_le_sum (s := line Y w y) (fun i _ => (sz i).1)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  by_contra! bad
  have hh := mul_le_mul_of_nonneg_right
    (show 2*(k:ℤ)+1 ≤ (line Y w y).card by omega) bp.le
  linarith only [h,hh,gn,hU.2,h6,up]

theorem tight_bad_budget (L : Sweep X Y w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hU : k*B ≤ S ∧ S ≤ k*B+U) (h6 : 6*U < B) (up : 0 < U)
    (hm : B ≤ 9*U) (u : Finset ℤ) (hu : u ⊆ board S)
    (bad : ∀ y ∈ u, ¬Good Y w S B U y) :
    (u.card:ℤ)*B ≤ 9*holes w S + 324*k*energy w B := by
  have bp : 0 < B := by omega
  have p (y) (hy : y ∈ u) : U^2 ≤ U*gap S Y w y+2*(k:ℤ)*variance Y w B y := by
    have gn := gap_nonneg L hs y
    have vp : 0 ≤ variance Y w B y := sum_nonneg fun _ _ => sq_nonneg _
    have kg := mul_nonneg (show 0 ≤ 2*(k:ℤ) by positivity) vp
    by_cases gg : gap S Y w y ≤ U
    · have v : U < variation Y w B y := lt_of_not_ge fun h => bad y hy ⟨gg,h⟩
      have c := tight_line_card L hs sz hU h6 up y
      have hv := sq_sum_le_card_mul_sum_sq (s := line Y w y) (f := fun i => |w i-B|)
      simp only [sq_abs] at hv
      change variation Y w B y^2 ≤ ((line Y w y).card:ℤ)*variance Y w B y at hv
      have vv := hv.trans (mul_le_mul_of_nonneg_right c vp)
      have sq := pow_le_pow_left₀ up.le v.le 2
      linarith only [sq,vv,mul_nonneg up.le gn]
    · linarith only [kg,mul_le_mul_of_nonneg_left (le_of_not_ge gg) up.le]
  have sum := sum_le_sum p
  rw [sum_const,nsmul_eq_mul] at sum
  have cost := sum.trans (sum_le_sum_of_subset_of_nonneg hu (by
    intro y _ _
    have gn := gap_nonneg L hs y
    have vp : 0 ≤ variance Y w B y := sum_nonneg fun _ _ => sq_nonneg _
    positivity))
  unfold variance at cost
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_gap L hs,sum_lines L] at cost
  have bound : ∑ i, w i*(w i-B)^2 ≤ 2*B*energy w B := by
    unfold energy
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sz i).2 (sq_nonneg _)
  have H0 : 0 ≤ holes w S := by rw [←sum_gap L hs]; exact sum_nonneg fun y _ => gap_nonneg L hs y
  have E0 : 0 ≤ energy w B := sum_nonneg fun _ _ => sq_nonneg _
  have c1 : (u.card:ℤ)*U^2 ≤ U*holes w S + 4*k*B*energy w B := by
    linarith only [cost,mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(k:ℤ) by positivity)]
  have sq := pow_le_pow_left₀ bp.le hm 2
  apply le_of_mul_le_mul_left _ (show 0 < U^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right c1 bp.le,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ U*holes w S by positivity),
    mul_le_mul_of_nonneg_right sq (show 0 ≤ 4*(k:ℤ)*energy w B by positivity)]

theorem tight_half_rows (hk : 0 < k) (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (hU : k*B ≤ S ∧ S ≤ k*B+U) (h6 : 6*U < B) (hp : 0 < U)
    (hm : B ≤ 9*U) (refineLine : Refines Y w S B U T) :
    ∃ u ⊆ core k B T, ∃ v ⊆ board S, (∀ y ∈ v, Good Y w S B T y) ∧
      (k*(B-4*T)-(u.card:ℤ))*B ≤ 9*holes w S + 324*k*energy w B ∧
      2*tax k B T u.card ≤ (∑ y ∈ u, gap S Y w y) + ∑ y ∈ v, gap S Y w y := by
  classical
  let u := (core k B T).filter (Good Y w S B U)
  let v := u.filter (Good Y w S B T)
  have sub : u ⊆ core k B T := filter_subset _ _
  have sv : v ⊆ u := filter_subset _ _
  have good : ∀ y ∈ v, Good Y w S B T y := fun _ h => (mem_filter.mp h).2
  obtain ⟨hc,he⟩ := core_size hS ht ht0.le
  refine ⟨u,sub,v,sv.trans (sub.trans hc),good,?_,?_⟩
  · have h := tight_bad_budget L hs sz hU h6 hp hm (core k B T \ u)
      (sdiff_subset.trans hc) (by
        intro y hy hg
        exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hg⟩))
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),he] at h
    exact h
  · have h := bin_count hk _ v (gap_nonneg L hs) (by omega : 0 < B+T)
      (fun _ hy _ hz => gap_step hk L M hs hS ht ht0.le (good _ hy) (good _ hz))
    have p (y) (hy : y ∈ u \ v) : 2*(k:ℤ)^2 ≤ gap S Y w y := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      exact le_of_not_gt fun lt => b (mem_filter.mpr ⟨a,refineLine y (mem_filter.mp a).2 lt.le⟩)
    have q := sum_le_sum p
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sv,Nat.cast_sub (card_le_card sv)] at q
    unfold tax
    linarith only [h,q,sum_sdiff sv (f := gap S Y w)]

theorem tight_half_loss (hk : 0 < k) (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (hU : k*B ≤ S ∧ S ≤ k*B+U) (h6 : 6*U < B) (hp : 0 < U)
    (hm : B ≤ 9*U) (a : Refines Y w S B U T) (b : Refines X w S B U T) :
    B*k*k*((k:ℤ)-1)*B ≤ (B+18*(k:ℤ)^2)*holes w S +
      648*(k:ℤ)^3*energy w B + 10*(k:ℤ)^3*T*B := by
  obtain ⟨u,hu,v,hv,gv,bu,tu⟩ := tight_half_rows hk L M hs sz hS ht ht0 hU h6 hp hm a
  obtain ⟨r,hr,s,hs',gs,br,tr⟩ := tight_half_rows hk M L hs sz hS ht ht0 hU h6 hp hm b
  have j := joint L M hs hS ht ht0.le u s hu hs' gs
  have j' := joint M L hs hS ht ht0.le r v hr hv gv
  have both : tax k B T u.card + tax k B T r.card ≤ holes w S := by
    linarith only [tu,tr,j,j']
  unfold tax at both
  have eq := congrArg (fun t : ℤ => t*((B+T)*k*B)) (twice hk)
  have hpos := mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega)
    (show 0 ≤ (k:ℤ)^2*T*B by
      have : 0 < B := by omega
      positivity)
  linarith only [mul_le_mul_of_nonneg_right both (show 0 ≤ B by omega),
    mul_le_mul_of_nonneg_left (add_le_add bu br) (sq_nonneg (k:ℤ)),eq,hpos]

end Piles.Slice
namespace Piles.Slice
variable {K B A S H E T V G : ℤ}

def tightFine (K B E : ℤ) := 128*(K^2+E/B+1)

theorem tight_fine_bounds (hk : 1 ≤ K) (big : 4096*K^3 ≤ B)
    (ep : 0 ≤ E) (ub : E ≤ 3*B*K^3) :
    2*K^2 ≤ tightFine K B E ∧ 6*tightFine K B E < B ∧
      tightFine K B E*B ≤ 128*(2*B*K^2+E) ∧
      128*(B*K^2+E) ≤ tightFine K B E*B := by
  have kp : 0 < K := by omega
  have bp : 0 < B := by linarith only [big,show 0 < K^3 by positivity]
  have h1 : 1 ≤ K^2 := by nlinarith
  have h2 : K^2 ≤ K^3 := by linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg K)]
  have lo := Int.ediv_nonneg ep bp.le
  have hi : E/B ≤ 3*K^3 := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [ub,Int.emod_add_mul_ediv E B,Int.emod_nonneg E bp.ne']
  unfold tightFine
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith only [mul_le_mul_of_nonneg_left h1 bp.le,Int.emod_add_mul_ediv E B,
      Int.emod_nonneg E bp.ne']
  · linarith only [Int.emod_add_mul_ediv E B,Int.emod_lt_of_pos E bp]

theorem tight_refine_estimate (hk : 1 ≤ K) (bp : 0 < B)
    (hs : S = K*B+A) (ha : 0 ≤ A) (ak : A ≤ K^2) (hg : G ≤ 2*K^2)
    (ub : H ≤ 3*B*K^3) (ep : 0 ≤ E)
    (tl : 128*(B*K^2+E) ≤ T*B)
    (cost : S*(B*V) ≤ S*(4*B*A+12*B*G) + 16*(B*H+4*K*B*E)) :
    V ≤ T := by
  have kp : 0 < K := by omega
  have sp : 0 < S := by rw [hs]; positivity
  have sb : K*B ≤ S := by omega
  apply le_of_mul_le_mul_left _ (show 0 < S*B by positivity)
  linarith only [cost,mul_le_mul_of_nonneg_left tl sp.le,
    mul_le_mul_of_nonneg_left ak (show 0 ≤ S*B by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ S*B by positivity),
    mul_le_mul_of_nonneg_left ub bp.le,
    mul_le_mul_of_nonneg_right sb (show 0 ≤ B*K^2 by positivity),
    mul_le_mul_of_nonneg_right sb ep,mul_nonneg sp.le ep,show 0 ≤ S*B*K^2 by positivity]

theorem tight_cubic_absorb (hk : 1 ≤ K) (big : 4096*K^3 ≤ B)
    (bp : 0 < B) (ep : 0 ≤ E) (ub : H ≤ 3*B*K^3)
    (total : H+E ≤ B*K*K*(K-1)+3*B*K^2)
    (tu : T*B ≤ 128*(2*B*K^2+E))
    (cost : B*K*K*(K-1)*B ≤ (B+18*K^2)*H+648*K^3*E+10*K^3*T*B)
    (long : B^2 ≤ 8*K*E) : False := by
  have kp : 0 < K := by omega
  have small : E ≤ 8*B*K^2 := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [cost,mul_le_mul_of_nonneg_right total bp.le,
      mul_le_mul_of_nonneg_left ub (sq_nonneg K),
      mul_le_mul_of_nonneg_left tu (show 0 ≤ K^3 by positivity),
      mul_le_mul_of_nonneg_right big ep,
      mul_le_mul_of_nonneg_right big (show 0 ≤ B*K^2 by positivity),
      show 0 ≤ B*K^5 by positivity, show 0 ≤ K^3*E by positivity]
  linarith only [long,mul_le_mul_of_nonneg_left small kp.le,
    mul_le_mul_of_nonneg_right big bp.le,show 0 < B*K^3 by positivity]

end Piles.Slice
namespace Piles.Slice

theorem tight_cubic_short {k : ℕ} {B A : ℤ} (hk : 0 < k)
    (big : 4096*(k:ℤ)^3 ≤ B)
    (ha : 0 ≤ A) (ha' : A ≤ tri k+k)
    (w : Idx k → ℤ) (hw : ∀ i, 0 ≤ w i) (mass : (k:ℤ)*k*B ≤ ∑ i, w i)
    (cap : Cap w (k*B+A)) : ¬ LongWord w := by
  intro hl
  let S : ℤ := k*B+A
  let T := tightFine k B (energy w B)
  let U := B/8
  have kp : (1:ℤ) ≤ k := by omega
  have h1 : 1 ≤ (k:ℤ)^2 := by nlinarith
  have h2 : (k:ℤ)^2 ≤ (k:ℤ)^3 := by linarith only [mul_le_mul_of_nonneg_right kp (sq_nonneg (k:ℤ))]
  have ha2 : A ≤ (k:ℤ)^2 := by nlinarith [twice hk]
  have bp : 0 < B := by omega
  have hs : 0 ≤ S := by unfold S; positivity
  have total := total_budget hk (by omega) ha ha' (show S = k*B+A from rfl) mass
  have hH : 0 ≤ holes w S := nonnegative hw hs cap
  have hE : 0 ≤ energy w B := sum_nonneg fun _ _ => sq_nonneg _
  have both : holes w S + energy w B ≤ 3*B*(k:ℤ)^3 := by
    linarith only [total,mul_le_mul_of_nonneg_left h2 bp.le]
  have ub : holes w S ≤ 3*B*(k:ℤ)^3 := by omega
  have small : 4*energy w B < B^2 := by
    linarith only [both,hH,mul_le_mul_of_nonneg_left big bp.le,show 0 < B*(k:ℤ)^3 by positivity]
  have sz := all_close w bp small
  have pos (i) : 0 < w i := by have := sz i; omega
  obtain ⟨X,Y,L,M⟩ := packing w pos cap
  obtain ⟨tlo,ht,tu,tl⟩ := tight_fine_bounds kp big hE (by omega)
  have tp : 2*(k:ℤ)^2 ≤ T := tlo
  have hU : k*B ≤ S ∧ S ≤ k*B+U := by unfold S U; omega
  have hT : k*B ≤ S ∧ S ≤ k*B+T := by unfold S; omega
  have h6 : 6*U < B := by unfold U; omega
  have step (P Q : Idx k → ℤ) (l : Sweep P Q w S) (m : Sweep Q P w S) :
      Refines Q w S B U T := by
    intro y good gy
    have c := tight_collective l m hs sz (show S = k*B+A from rfl) ha (by omega) bp hk h6
      (by unfold U; omega) good
    exact ⟨by omega,tight_refine_estimate kp bp rfl ha ha2 gy ub hE tl c⟩
  have cost := tight_half_loss hk L M hs sz hT ht (by omega) hU h6
    (by unfold U; omega) (by unfold U; omega) (step X Y L M) (step Y X M L)
  have long := long_energy (S := S) hk (by omega : 2*A ≤ B) bp.le rfl cap hl
  exact tight_cubic_absorb kp big bp hE ub total tu cost long

end Piles.Slice
namespace Piles

theorem tight_cubic_uniform (k : ℕ) (hk : 2 ≤ k) : Uniform k (4096*(k:ℤ)^3) := by
  have kp : (1:ℤ) ≤ k := by omega
  have h2 : (k:ℤ) ≤ (k:ℤ)^3 := by
    have hh : 1 ≤ (k:ℤ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg k)]
  have base : (k:ℤ) ≤ 4096*(k:ℤ)^3 := by omega
  rw [uniform_iff k (by omega) _ base]
  intro B big r hr _ w hw hwN long cap
  have hs : rootCeil r ≤ k := by
    unfold rootCeil; split
    · omega
    · exact Nat.sqrt_lt.mpr (by omega)
  have htri : 1 ≤ tri k := by
    rw [tri_eq]
    have := Nat.mul_le_mul_left k (show 1 ≤ k-1 by omega)
    omega
  let A : ℤ := tri k+rootCeil r-1
  have hcap : Cap w (k*B+A) := by
    simpa [A,sub_eq_add_neg,add_assoc] using cap
  exact Slice.tight_cubic_short (by omega) big (by unfold A; omega) (by unfold A; omega)
    w hw (by rw [hwN]; omega) hcap long

/-- The least uniform integer threshold now has simultaneously a tighter
constructive lower side and a much smaller universal cubic upper bound. -/
theorem tight_cubic_bracket (k : ℕ) (hk : 131 ≤ k) :
    ∃ b : ℤ, IsLeast {a : ℤ | Uniform k a} b ∧
      cornerMass (k-1) ((k-3)/2) / (k:ℤ)^2 < b ∧
      (k:ℤ)^3 < 9*((k:ℤ)-1-2*((k-3)/2:ℕ))*b ∧
      b ≤ 4096*(k:ℤ)^3 := by
  obtain ⟨b,hb,hlo,hnum,_⟩ := optimized_cubic_bracket k hk
  exact ⟨b,hb,hlo,hnum,hb.2 (tight_cubic_uniform k (by omega))⟩

#print axioms Slice.tight_signed_sum
#print axioms Slice.tight_line_card
#print axioms Slice.tight_bad_budget
#print axioms Slice.tight_half_loss
#print axioms Slice.tight_collective
#print axioms Slice.tight_cubic_short
#print axioms tight_cubic_uniform
#print axioms tight_cubic_bracket
end Piles
