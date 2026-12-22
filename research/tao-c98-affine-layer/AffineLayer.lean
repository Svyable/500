import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace AffineLayer

abbrev Point := ℤ × ℤ

def area (p q r : Point) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

def GeneralPosition (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → area p q r ≠ 0

theorem short_direction (n k a : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hsize : n ≤ k * k) :
    ∃ u v : ℤ, u ≠ 0 ∧ |u| ≤ (k : ℤ) ∧ |v| ≤ (k : ℤ) ∧
      (n : ℤ) ∣ u * (a : ℤ) - v := by
  let residue (i : ℕ) := (a * i) % n
  let bucket (i : ℕ) := residue i / k
  have hmaps : Set.MapsTo bucket (↑(Finset.range (k+1)) : Set ℕ)
      (↑(Finset.range k) : Set ℕ) := by
    intro i _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hk).2
    exact (Nat.mod_lt _ hn).trans_le hsize
  have hcards : (Finset.range k).card < (Finset.range (k+1)).card := by simp
  obtain ⟨i, hi, j, hj, hij, hb⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcards hmaps
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  change residue i / k = residue j / k at hb
  have h₁ := Nat.mod_add_div (residue i) k
  have h₂ := Nat.mod_add_div (residue j) k
  rw [hb] at h₁
  have hri := Nat.mod_lt (residue i) hk
  have hrj := Nat.mod_lt (residue j) hk
  refine ⟨(i : ℤ) - j, (residue i : ℤ) - residue j, by omega, ?_, ?_, ?_⟩
  · apply abs_le.mpr
    omega
  · apply abs_le.mpr
    omega
  · refine ⟨((a * i / n : ℕ) : ℤ) - ((a * j / n : ℕ) : ℤ), ?_⟩
    have ei := Nat.mod_add_div (a * i) n
    have ej := Nat.mod_add_div (a * j) n
    have ei' : (residue i : ℤ) + (n : ℤ) * ((a * i / n : ℕ) : ℤ) =
        (a : ℤ) * (i : ℤ) := by exact_mod_cast ei
    have ej' : (residue j : ℤ) + (n : ℤ) * ((a * j / n : ℕ) : ℤ) =
        (a : ℤ) * (j : ℤ) := by exact_mod_cast ej
    linear_combination ej' - ei'

theorem stripe_bound (S : Finset Point) (n u v r : ℤ) (hn : 0 < n) (hu : u ≠ 0)
    (hbox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n)
    (hg : GeneralPosition S)
    (hstripe : ∀ p ∈ S, ∃ z : ℤ, u * p.2 - v * p.1 = r + n * z) :
    S.card ≤ 2 * (|u| + |v|).toNat := by
  classical
  let f (p : Point) : ℤ := if h : p ∈ S then Classical.choose (hstripe p h) else 0
  have hf : ∀ p ∈ S, u * p.2 - v * p.1 = r + n * f p := by
    intro p hp
    simpa [f, hp] using Classical.choose_spec (hstripe p hp)
  by_cases hS : S.Nonempty
  · let I := S.image f
    have hI : I.Nonempty := hS.image f
    let m := I.min' hI
    have hm : m ∈ I := Finset.min'_mem I hI
    obtain ⟨s, hs, hfs⟩ := Finset.mem_image.mp (show m ∈ S.image f from hm)
    let d := |u| + |v|
    have hd : 0 < d := add_pos_of_pos_of_nonneg (abs_pos.mpr hu) (abs_nonneg _)
    have hmaps : ∀ p ∈ S, f p ∈ Finset.Ico m (m + d) := by
      intro p hp
      have hmin : m ≤ f p := Finset.min'_le I _ (Finset.mem_image_of_mem f hp)
      have hpbox := hbox p hp
      have hsbox := hbox s hs
      have hx : |p.1 - s.1| ≤ n - 1 := abs_le.mpr ⟨by omega, by omega⟩
      have hy : |p.2 - s.2| ≤ n - 1 := abs_le.mpr ⟨by omega, by omega⟩
      have ha : u * (p.2 - s.2) ≤ |u| * (n - 1) :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      have hb : v * (s.1 - p.1) ≤ |v| * (n - 1) :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_sub_comm s.1 p.1]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      have he : n * (f p - m) = u * (p.2 - s.2) + v * (s.1 - p.1) := by
        rw [← hfs]
        linear_combination (hf s hs) - (hf p hp)
      have hlt : f p - m < d := by
        apply lt_of_mul_lt_mul_left _ (le_of_lt hn)
        have hsum := add_le_add ha hb
        dsimp [d] at *
        nlinarith
      exact Finset.mem_Ico.mpr ⟨hmin, by linarith⟩
    have H : S.card ≤ 2 * (Finset.Ico m (m+d)).card := by
      apply Finset.card_le_mul_card_image_of_maps_to hmaps
      intro z _
      by_contra hz
      obtain ⟨p,q,s,hp,hq,hs,hpq,hps,hqs⟩ :=
        Finset.two_lt_card_iff.mp (by omega : 2 < (S.filter fun p => f p = z).card)
      obtain ⟨hp',hpz⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq',hqz⟩ := Finset.mem_filter.mp hq
      obtain ⟨hs',hsz⟩ := Finset.mem_filter.mp hs
      have hA := hf p hp'
      have hB := hf q hq'
      have hC := hf s hs'
      rw [hpz] at hA
      rw [hqz] at hB
      rw [hsz] at hC
      have heq : u * area p q s = 0 := by
        unfold area
        linear_combination (q.1 - p.1) * hC - (q.1 - p.1) * hA -
          (s.1 - p.1) * hB + (s.1 - p.1) * hA
      exact hg p hp' q hq' s hs' hpq hps hqs ((mul_eq_zero.mp heq).resolve_left hu)
    simpa only [Int.card_Ico, add_sub_cancel_left] using H
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Every single affine congruence layer contains at most 4k points in general
position in the n-square, whenever n ≤ k². No coprimality of the slope is needed. -/
theorem affine_layer_card (S : Finset Point) (n k a : ℕ) (b : ℤ)
    (hn : 0 < n) (hk : 0 < k) (hsize : n ≤ k*k)
    (hbox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (n : ℤ))
    (hg : GeneralPosition S)
    (hgraph : ∀ p ∈ S, (n : ℤ) ∣ p.2 - (a : ℤ) * p.1 - b) :
    S.card ≤ 4*k := by
  obtain ⟨u,v,hu,hub,hvb,t,ht⟩ := short_direction n k a hn hk hsize
  have h := stripe_bound S (n : ℤ) u v (u*b) (by exact_mod_cast hn) hu hbox hg (by
    intro p hp
    obtain ⟨z,hz⟩ := hgraph p hp
    refine ⟨u*z+t*p.1, ?_⟩
    linear_combination u * hz + p.1 * ht)
  have hd : |u| + |v| ≤ ((2*k : ℕ) : ℤ) := by push_cast; linarith
  have hnat : (|u| + |v|).toNat ≤ 2*k := by omega
  omega


/-- Two parity classes in the rotated lattice square form the diamond. -/
def parityBox (t e : ℕ) : Finset Point :=
  ((Finset.range (t+1-e)) ×ˢ (Finset.range (t+1-e))).image
    (fun ij => ((ij.1 : ℤ) + ij.2 - t + e, (ij.1 : ℤ) - ij.2))

theorem parityBox_card (t e : ℕ) :
    (parityBox t e).card = (t+1-e)^2 := by
  unfold parityBox
  rw [Finset.card_image_of_injective]
  · simp [pow_two]
  · intro p q h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp at h₁ h₂
    exact Prod.ext (by omega) (by omega)

def diamond (t : ℕ) : Finset Point := parityBox t 0 ∪ parityBox t 1

theorem diamond_card (t : ℕ) : (diamond t).card = (t+1)^2 + t^2 := by
  unfold diamond
  have hdis : Disjoint (parityBox t 0) (parityBox t 1) := by
    apply Finset.disjoint_left.mpr
    intro p h0 h1
    obtain ⟨ij, _, eq₀⟩ := Finset.mem_image.mp (show p ∈ parityBox t 0 from h0)
    obtain ⟨kl, _, eq₁⟩ := Finset.mem_image.mp (show p ∈ parityBox t 1 from h1)
    have h := congrArg (fun z : Point => z.1 + z.2) (eq₀.trans eq₁.symm)
    dsimp at h
    omega
  rw [Finset.card_union_of_disjoint hdis, parityBox_card, parityBox_card]
  simp

theorem diamond_coords (t : ℕ) (p : Point) (hp : p ∈ diamond t) :
    -(t : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ t ∧
    -(t : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ t := by
  have inside : ∀ e : ℕ, e ≤ 1 → p ∈ parityBox t e →
      -(t : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ t ∧
      -(t : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ t := by
    intro e he hm
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp (show p ∈ parityBox t e from hm)
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    dsimp
    omega
  rcases Finset.mem_union.mp hp with hp | hp
  · exact inside 0 (by omega) hp
  · exact inside 1 (by omega) hp

theorem diamond_direction (n t a : ℕ) (hn : 0 < n)
    (hn' : 2*t < n) (hsmall : n < (t+1)^2+t^2) :
    ∃ u v : ℤ, u ≠ 0 ∧ |u| + |v| ≤ 2*(t : ℤ) ∧
      (n : ℤ) ∣ u * (a : ℤ) - v := by
  let key (p : Point) := (p.2 - (a : ℤ) * p.1) % (n : ℤ)
  have hm : Set.MapsTo key (↑(diamond t) : Set Point)
      (↑(Finset.Ico (0 : ℤ) n) : Set ℤ) := by
    intro p _
    apply Finset.mem_Ico.mpr
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hc : (Finset.Ico (0 : ℤ) n).card < (diamond t).card := by
    rw [diamond_card, Int.card_Ico]
    simpa using hsmall
  obtain ⟨p,hp,q,hq,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  let u := p.1-q.1
  let v := p.2-q.2
  have hp' := diamond_coords t p hp
  have hq' := diamond_coords t q hq
  have habs : |u|+|v| ≤ 2*(t : ℤ) := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv]; dsimp [u,v]; omega
    · rw [abs_of_nonneg hu, abs_of_nonpos hv]; dsimp [u,v]; omega
    · rw [abs_of_nonpos hu, abs_of_nonneg hv]; dsimp [u,v]; omega
    · rw [abs_of_nonpos hu, abs_of_nonpos hv]; dsimp [u,v]; omega
  let P := p.2 - (a : ℤ) * p.1
  let Q := q.2 - (a : ℤ) * q.1
  have hrem : P % (n : ℤ) = Q % (n : ℤ) := he
  have hpdiv := Int.emod_add_mul_ediv P (n : ℤ)
  have hqdiv := Int.emod_add_mul_ediv Q (n : ℤ)
  have hdiv : u * (a : ℤ)-v = (n : ℤ) * (Q / n - P / n) := by
    rw [hrem] at hpdiv
    dsimp [u,v,P,Q] at *
    linear_combination hpdiv - hqdiv
  refine ⟨u,v,?_,habs,⟨_,hdiv⟩⟩
  intro hu
  have hnr : (2 : ℤ) * t < n := by exact_mod_cast hn'
  have hv : -(n : ℤ) < v ∧ v < n := by
    have ha := abs_le.mp (show |v| ≤ 2*(t : ℤ) by linarith [abs_nonneg u])
    omega
  have he' : -v = (n : ℤ) * (Q / n - P / n) := by simpa [hu] using hdiv
  have hv0 : v = 0 := by
    rcases lt_trichotomy (Q / n - P / n) 0 with h | h | h
    · have hm := mul_le_mul_of_nonneg_left (show Q / n - P / n ≤ -1 by omega)
          (show (0 : ℤ) ≤ n by omega)
      nlinarith
    · simp [h] at he'; omega
    · have hm := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ Q / n - P / n by omega)
          (show (0 : ℤ) ≤ n by omega)
      nlinarith
  exact hne (Prod.ext (by dsimp [u] at hu; omega) (by dsimp [v] at hv0; omega))

/-- The rotated pigeonhole reduces the leading factor to 2√2. -/
theorem affine_layer_diamond (S : Finset Point) (n t a : ℕ) (b : ℤ)
    (hn : 0 < n) (hn' : 2*t < n) (hsmall : n < (t+1)^2+t^2)
    (hbox : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < (n : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (n : ℤ))
    (hg : GeneralPosition S)
    (hgraph : ∀ p ∈ S, (n : ℤ) ∣ p.2 - (a : ℤ) * p.1 - b) :
    S.card ≤ 4*t := by
  obtain ⟨u,v,hu,hub,c,hc⟩ := diamond_direction n t a hn hn' hsmall
  have h := stripe_bound S (n : ℤ) u v (u*b) (by exact_mod_cast hn) hu hbox hg (by
    intro p hp
    obtain ⟨z,hz⟩ := hgraph p hp
    refine ⟨u*z+c*p.1, ?_⟩
    linear_combination u * hz + p.1 * hc)
  omega


/-- Mixed-radix coordinates straighten the entire residue layer. -/
def unroll (s t : ℤ) (p : Point) : Point := (p.1 + s * p.2, t * p.1)

def InBox (s t : ℤ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 < s ∧ 0 ≤ p.2 ∧ p.2 < t

def InLayer (s t : ℤ) (p : Point) : Prop :=
  InBox (s*t) (s*t) p ∧ (s*t) ∣ p.2 - t*p.1

theorem unroll_injective {s t : ℤ} (hs : 0 < s) (ht : 0 < t) :
    Function.Injective (unroll s t) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change p.1 + s*p.2 = q.1 + s*q.2 at h₁
  change t*p.1 = t*q.1 at h₂
  have e := mul_left_cancel₀ ht.ne' h₂
  rw [e] at h₁
  exact Prod.ext e (mul_left_cancel₀ hs.ne' (add_left_cancel h₁))

theorem unroll_area (s t : ℤ) (p q r : Point) :
    area (unroll s t p) (unroll s t q) (unroll s t r) = -(s*t) * area p q r := by
  unfold area unroll
  dsimp
  ring

theorem unroll_mem {s t : ℤ} (hs : 0 < s) (ht : 0 < t) (p : Point)
    (hp : InBox s t p) : InLayer s t (unroll s t p) := by
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := hp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨-p.2, ?_⟩⟩
  · change 0 ≤ p.1+s*p.2
    exact add_nonneg hx₀ (mul_nonneg hs.le hy₀)
  · change p.1+s*p.2 < s*t
    have hy := mul_le_mul_of_nonneg_left (show p.2 ≤ t-1 by omega) hs.le
    nlinarith
  · exact mul_nonneg ht.le hx₀
  · simpa [unroll, mul_comm t s] using mul_lt_mul_of_pos_left hx₁ ht
  · change t*p.1-t*(p.1+s*p.2)=s*t*(-p.2)
    ring

theorem unroll_surjective_on {s t : ℤ} (hs : 0 < s) (ht : 0 < t) (p : Point)
    (hp : InLayer s t p) : ∃ q : Point, InBox s t q ∧ unroll s t q = p := by
  obtain ⟨⟨hx₀,hx₁,hy₀,hy₁⟩,k,hk⟩ := hp
  let i := p.1+s*k
  let j := -k
  have hi : t*i=p.2 := by dsimp [i]; linear_combination -hk
  have hj : i+s*j=p.1 := by dsimp [i,j]; ring
  have hi₀ : 0 ≤ i := by
    by_contra h
    have hl := mul_lt_mul_of_pos_left (show i < 0 by omega) ht
    linarith
  have hi₁ : i < s := by
    by_contra h
    have hl := mul_le_mul_of_nonneg_left (show s ≤ i by omega) ht.le
    nlinarith
  have hj₀ : 0 ≤ j := by
    by_contra h
    have hl := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hs.le
    linarith
  have hj₁ : j < t := by
    by_contra h
    have hl := mul_le_mul_of_nonneg_left (show t ≤ j by omega) hs.le
    linarith
  exact ⟨(i,j), ⟨hi₀,hi₁,hj₀,hj₁⟩, Prod.ext hj hi⟩

theorem unroll_general_position_iff {s t : ℤ} (hs : 0 < s) (ht : 0 < t)
    (S : Finset Point) : GeneralPosition (S.image (unroll s t)) ↔ GeneralPosition S := by
  constructor
  · intro h p hp q hq r hr hpq hpr hqr hbad
    have inj := unroll_injective hs ht
    apply h (unroll s t p) (Finset.mem_image_of_mem _ hp)
      (unroll s t q) (Finset.mem_image_of_mem _ hq)
      (unroll s t r) (Finset.mem_image_of_mem _ hr)
      (fun e => hpq (inj e)) (fun e => hpr (inj e)) (fun e => hqr (inj e))
    rw [unroll_area, hbad, mul_zero]
  · intro h x hx y hy z hz hxy hxz hyz hbad
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    apply h p hp q hq r hr (fun e => hxy (congrArg _ e))
      (fun e => hxz (congrArg _ e)) (fun e => hyz (congrArg _ e))
    rw [unroll_area] at hbad
    exact (mul_eq_zero.mp hbad).resolve_left (neg_ne_zero.mpr (mul_ne_zero hs.ne' ht.ne'))

/-- Every feasible cardinality agrees, not merely the extremal cardinality. -/
theorem rectangle_spectrum_eq_layer (s t : ℤ) (hs : 0 < s) (ht : 0 < t) (N : ℕ) :
    (∃ S : Finset Point, (∀ p ∈ S, InBox s t p) ∧ GeneralPosition S ∧ S.card = N) ↔
    (∃ T : Finset Point, (∀ p ∈ T, InLayer s t p) ∧ GeneralPosition T ∧ T.card = N) := by
  classical
  constructor
  · rintro ⟨S,hbox,hg,hcard⟩
    refine ⟨S.image (unroll s t), ?_, (unroll_general_position_iff hs ht S).2 hg, ?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact unroll_mem hs ht q (hbox q hq)
    · rw [Finset.card_image_of_injective _ (unroll_injective hs ht), hcard]
  · rintro ⟨T,hbox,hg,hcard⟩
    let U := (Finset.Ico 0 s) ×ˢ (Finset.Ico 0 t)
    let S := U.filter (fun p => unroll s t p ∈ T)
    have hU : ∀ p : Point, p ∈ U ↔ InBox s t p := by
      intro p
      simp [U, InBox, Finset.mem_product, Finset.mem_Ico, and_assoc]
    have hEq : S.image (unroll s t) = T := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hq).2
      · intro hp
        obtain ⟨q,hq,hqp⟩ := unroll_surjective_on hs ht p (hbox p hp)
        exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨(hU q).2 hq, by simpa only [hqp] using hp⟩,hqp⟩
    refine ⟨S,fun p hp => (hU p).1 (Finset.mem_filter.mp hp).1,
      (unroll_general_position_iff hs ht S).1 (hEq.symm ▸ hg), ?_⟩
    rw [← Finset.card_image_of_injective _ (unroll_injective hs ht), hEq, hcard]


def liftParabola (p : ℕ) (x : ZMod p) : Point :=
  ((x.val : ℤ), ((x^2).val : ℤ))

/-- The classical modular parabola, on a prime by prime integer grid. -/
theorem prime_box_lower (p : ℕ) (hp : Nat.Prime p) :
    ∃ T : Finset Point, (∀ x ∈ T, InBox (p : ℤ) (p : ℤ) x) ∧
      GeneralPosition T ∧ T.card = p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let S := (Finset.univ : Finset (ZMod p)).image (liftParabola p)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ (a.val : ℤ) ∧ (a.val : ℤ) < (p : ℤ) ∧
      0 ≤ ((a ^ (2 : ℕ)).val : ℤ) ∧ ((a ^ (2 : ℕ)).val : ℤ) < (p : ℤ)
    exact ⟨by omega, by exact_mod_cast ZMod.val_lt a,
      by omega, by exact_mod_cast ZMod.val_lt (a ^ (2 : ℕ))⟩
  · intro x hx y hy z hz hxy hxz hyz hbad
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    have hab : a ≠ b := fun e => hxy (congrArg _ e)
    have hac : a ≠ c := fun e => hxz (congrArg _ e)
    have hbc : b ≠ c := fun e => hyz (congrArg _ e)
    have H := congrArg (fun z : ℤ => (z : ZMod p)) hbad
    simp only [area, liftParabola, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, Int.cast_zero] at H
    have H' : (b-a)*(c-a)*(c-b) = 0 := by linear_combination H
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm)
      (sub_ne_zero.mpr hac.symm)) (sub_ne_zero.mpr hbc.symm)) H'
  · unfold S
    rw [Finset.card_image_of_injective]
    · exact (Finset.card_univ).trans (ZMod.card p)
    · intro a b e
      apply ZMod.val_injective p
      have he : (a.val : ℤ) = (b.val : ℤ) := congrArg Prod.fst e
      exact_mod_cast he


/-- Explicit attainment of at least √n/2 in one affine layer for every
square n=m² with m≥2, not just along a subsequence. -/
theorem square_layer_lower (m : ℕ) (hm : 2 ≤ m) :
    ∃ T : Finset Point, (∀ x ∈ T, InLayer (m : ℤ) (m : ℤ) x) ∧
      GeneralPosition T ∧ m ≤ 2*T.card := by
  obtain ⟨p,hpprime,hpl,hpu⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  have hpm : p ≤ m := by omega
  obtain ⟨S,hS,hg,hcard⟩ := prime_box_lower p hpprime
  have hb : ∀ x ∈ S, InBox (m : ℤ) (m : ℤ) x := by
    intro x hx
    obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := hS x hx
    have hp' : (p : ℤ) ≤ (m : ℤ) := by exact_mod_cast hpm
    exact ⟨hx₀,hx₁.trans_le hp',hy₀,hy₁.trans_le hp'⟩
  have hm' : (0 : ℤ) < (m : ℤ) := by omega
  obtain ⟨T,hT,hTg,hTp⟩ :=
    (rectangle_spectrum_eq_layer (m : ℤ) m hm' hm' p).1 ⟨S,hb,hg,hcard⟩
  exact ⟨T,hT,hTg,by omega⟩

theorem prime_square_layer_lower (p : ℕ) (hp : Nat.Prime p) :
    ∃ T : Finset Point, (∀ x ∈ T, InLayer (p : ℤ) (p : ℤ) x) ∧
      GeneralPosition T ∧ T.card = p :=
  (rectangle_spectrum_eq_layer (p : ℤ) p (by exact_mod_cast hp.pos)
    (by exact_mod_cast hp.pos) p).1 (prime_box_lower p hp)

end AffineLayer

#print axioms AffineLayer.short_direction
#print axioms AffineLayer.stripe_bound
#print axioms AffineLayer.affine_layer_card

#print axioms AffineLayer.parityBox_card
#print axioms AffineLayer.diamond_card
#print axioms AffineLayer.diamond_coords
#print axioms AffineLayer.diamond_direction
#print axioms AffineLayer.affine_layer_diamond

#print axioms AffineLayer.rectangle_spectrum_eq_layer
#print axioms AffineLayer.prime_square_layer_lower

#print axioms AffineLayer.prime_box_lower
#print axioms AffineLayer.square_layer_lower
