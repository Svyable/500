module

public import Erdos589Sample

/-! Four-point lines in a three-dimensional digit grid. -/

@[expose] public section
open Finset EuclideanGeometry
open scoped Classical
namespace Erdos589.Grid

abbrev Word (k : ℕ) := Fin 3 → Fin k

def point {k : ℕ} (a : Word k) : Fin 3 → ℝ := fun i => (a i).val

lemma point_inj {k : ℕ} : Function.Injective (point (k := k)) := by
  intro a b h
  funext i
  exact Fin.ext (Nat.cast_injective (R := ℝ) (congrFun h i))

/-- Project the lattice on a line onto one nonconstant coordinate.
The resulting subgroup of the integers has a single generator. -/
lemma primitive (D : Fin 3 → ℝ) (i : Fin 3) (hi : D i ≠ 0) :
    ∃ u : Fin 3 → ℤ, ∀ t : ℝ, (∀ j, ∃ z : ℤ, t * D j = z) →
      ∃ m : ℤ, ∀ j, t * D j = ↑(m * u j) := by
  let H : AddSubgroup ℤ := {
    carrier := {n | ∃ t : ℝ, t * D i = n ∧ ∀ j, ∃ z : ℤ, t * D j = z}
    zero_mem' := ⟨0, by simp, fun j => ⟨0,by simp⟩⟩
    add_mem' := by
      rintro a b ⟨r,hr,hr'⟩ ⟨s,hs,hs'⟩
      refine ⟨r+s, by rw [add_mul,hr,hs,Int.cast_add], ?_⟩
      intro j
      obtain ⟨x,hx⟩ := hr' j
      obtain ⟨y,hy⟩ := hs' j
      exact ⟨x+y, by rw [add_mul,hx,hy,Int.cast_add]⟩
    neg_mem' := by
      rintro a ⟨r,hr,hr'⟩
      refine ⟨-r, by rw [neg_mul,hr,Int.cast_neg], ?_⟩
      intro j
      obtain ⟨x,hx⟩ := hr' j
      exact ⟨-x, by rw [neg_mul,hx,Int.cast_neg]⟩ }
  obtain ⟨g,hg⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp (inferInstance : IsAddCyclic H)
  have hmem : g ∈ H := by rw [← hg]; exact AddSubgroup.mem_zmultiples g
  obtain ⟨r,hr,hr'⟩ := hmem
  choose u hu using hr'
  refine ⟨u, ?_⟩
  intro t ht
  obtain ⟨z,hz⟩ := ht i
  have h : z ∈ H := ⟨t,hz,ht⟩
  rw [← hg, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨m,hm⟩ := h
  simp only [zsmul_eq_mul, Int.cast_id] at hm
  have he : t = (m : ℝ)*r := by
    apply mul_right_cancel₀ hi
    rw [hz,← hm,Int.cast_mul,mul_assoc,hr]
  exact ⟨m,fun j => by rw [he,mul_assoc,hu,Int.cast_mul]⟩

def readInt {s : ℕ} (i : Fin (2*s+1)) : ℤ := (i.val : ℤ) - s

lemma encode {s : ℕ} {z : ℤ} (h : z.natAbs ≤ s) :
    ∃ i : Fin (2*s+1), readInt (s := s) i = z := by
  refine ⟨⟨(z+s).toNat,by omega⟩,?_⟩
  simp only [readInt]
  omega

abbrev Code (k s : ℕ) := Word k × (Fin 3 → Fin (2*(2*s)+1)) ×
  Fin (2*(k/s)+1) × Fin (2*(k/s)+1) × Fin (2*(k/s)+1)

variable {k s : ℕ}

def step (a : Word k) (u : Fin 3 → Fin (2*(2*s)+1))
    (n : Fin (2*(k/s)+1)) : Fin 3 → ℝ :=
  fun j => ↑(readInt (s := k/s) n * readInt (s := 2*s) (u j)) + point a j

noncomputable def decode (P : (Fin 3 → ℝ) →ₗ[ℝ] ℝ²) (p : Code k s) : Finset ℝ² :=
  let (a,u,b,c,d) := p
  {P (point a), P (step (s := s) a u b),P (step (s := s) a u c),P (step (s := s) a u d)}

lemma pack (a b : Word k) (hab : a ≠ b) :
    ∃ j ∈ range (Nat.log 2 k + 1), ∃ u : Fin 3 → Fin (2*(2*2^j)+1),
      ∀ w : Word k, (∃ t : ℝ, t • (point b - point a) + point a = point w) →
      ∃ n : Fin (2*(k/2^j)+1), step (s := 2^j) a u n = point w := by
  let D := point b - point a
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (point_inj.ne hab.symm)
  obtain ⟨v,hv⟩ := primitive D i (sub_ne_zero.mpr hi)
  have key (w : Word k) (hw : ∃ t : ℝ, t • D + point a = point w) :
      ∃ m : ℤ, ∀ l, m * v l = ((w l).val : ℤ) - (a l).val := by
    obtain ⟨t,ht⟩ := hw
    have hd (l) : t * D l = (((w l).val : ℤ) - (a l).val : ℤ) := by
      have e : t * D l + ((a l).val : ℝ) = (w l).val := congrFun ht l
      push_cast
      exact eq_sub_of_add_eq e
    obtain ⟨m,hm⟩ := hv t (fun l => ⟨_,hd l⟩)
    exact ⟨m,fun l => Int.cast_injective (α := ℝ) ((hm l).symm.trans (hd l))⟩
  obtain ⟨m,hm⟩ := key b ⟨1,by simp [D]⟩
  have hn : m * v i ≠ 0 := by
    rw [hm]
    intro he
    apply hi
    unfold point
    exact_mod_cast sub_eq_zero.mp he
  obtain ⟨l,_,hl⟩ := exists_max_image (univ : Finset (Fin 3)) (fun l => (v l).natAbs) univ_nonempty
  let M := (v l).natAbs
  have hp : 0 < M := lt_of_lt_of_le (Int.natAbs_pos.mpr (right_ne_zero_of_mul hn)) (hl i (mem_univ _))
  have bound (w : Word k) (r : ℤ) (hr : ∀ j, r * v j = ((w j).val : ℤ) - (a j).val) :
      r.natAbs * M ≤ k := by
    unfold M
    rw [← Int.natAbs_mul, hr]
    omega
  have hmk : M ≤ k := le_trans (Nat.le_mul_of_pos_left M
    (Int.natAbs_pos.mpr (left_ne_zero_of_mul hn))) (bound b m hm)
  let j := Nat.log 2 M
  have hs : 2^j ≤ M := Nat.pow_log_le_self 2 hp.ne'
  have ht : M < 2 * 2^j := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) M
  have hv' (r) : (v r).natAbs ≤ 2 * 2^j := (hl r (mem_univ _)).trans ht.le
  choose u hu using fun r => encode (hv' r)
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hmk)),u,?_⟩
  intro w hw
  obtain ⟨r,hr⟩ := key w hw
  have hr' : r.natAbs ≤ k / 2^j :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr ((Nat.mul_le_mul_left _ hs).trans (bound w r hr))
  obtain ⟨n,hn'⟩ := encode hr'
  refine ⟨n,?_⟩
  funext z
  simp only [step,hn',hu,hr,point]
  push_cast
  ring

lemma codes (hk : 0 < k) {j : ℕ} (hj : j ∈ range (Nat.log 2 k + 1)) :
    Fintype.card (Code k (2^j)) ≤ 3375*k^6 := by
  let r : ℕ := 2^j
  have hr : 0 < r := by unfold r; positivity
  have hrk : r ≤ k := le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_of_lt_succ (mem_range.mp hj))) (Nat.pow_log_le_self 2 hk.ne')
  have hq : 1 ≤ k/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hrk)
  have h : (2*(2*r)+1)*(2*(k/r)+1) ≤ 15*k := by
    calc
      _ ≤ (5*r)*(3*(k/r)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 15*(r*(k/r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le k r)
  simp only [Code,Word,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_fin]
  calc
    _ = k^3 * ((2*(2*r)+1)*(2*(k/r)+1))^3 := by unfold r; ring
    _ ≤ k^3 * (15*k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by ring

variable {P : (Fin 3 → ℝ) →ₗ[ℝ] ℝ²} {F : Word k ↪ ℝ²}

def Reflects (F : Word k ↪ ℝ²) : Prop :=
  ∀ a b c, a ≠ b → ∀ t : ℝ, t • (F b - F a) + F a = F c →
    t • (point b - point a) + point a = point c

theorem four_upper (hk : 0 < k) (hp : ∀ a, F a = P (point a)) (hr : Reflects F) :
    (fours (univ.map F)).card ≤ (Nat.log 2 k + 1) * (3375*k^6) := by
  let B := fun j : ℕ => (univ : Finset (Code k (2^j))).image (decode P)
  let L := range (Nat.log 2 k + 1)
  have cover : fours (univ.map F) ⊆ L.biUnion B := by
    intro e he
    obtain ⟨he',hc⟩ := mem_filter.mp he
    obtain ⟨hes,he4⟩ := mem_powersetCard.mp he'
    obtain ⟨J,_,rfl⟩ := subset_map_iff.mp hes
    rw [card_map] at he4
    obtain ⟨a,b,c,d,hab,_,_,_,_,_,rfl⟩ := card_eq_four.mp he4
    have line (w) (hw : w ∈ ({a,b,c,d} : Finset (Word k))) :
        ∃ t : ℝ, t • (point b - point a) + point a = point w := by
      have hm (z) (hz : z ∈ ({a,b,c,d} : Finset (Word k))) :
          F z ∈ (({a,b,c,d} : Finset (Word k)).map F : Set ℝ²) :=
        mem_coe.mpr (mem_map_of_mem _ hz)
      obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
        (hc.mem_affineSpan_of_mem_of_ne (hm a (by simp)) (hm b (by simp)) (hm w hw)
          (F.injective.ne hab))
      rw [AffineMap.lineMap_apply_module'] at ht
      exact ⟨t,hr a b w hab t ht⟩
    obtain ⟨j,hj,u,h⟩ := pack a b hab
    obtain ⟨r,hr'⟩ := h b (line b (by simp))
    obtain ⟨s,hs⟩ := h c (line c (by simp))
    obtain ⟨t,ht⟩ := h d (line d (by simp))
    refine mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨(a,u,r,s,t),mem_univ _,?_⟩⟩
    simp only [decode,hr',hs,ht,map_insert,map_singleton,hp]
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  have bound (j) (hj : j ∈ L) : (B j).card ≤ 3375*k^6 :=
    card_image_le.trans (by rw [card_univ]; exact codes hk hj)
  simpa [L] using sum_le_card_nsmul L (fun j => (B j).card) _ bound

/-- Independence is tested on the original words before projection. -/
noncomputable def escapes (k t : ℕ) :=
  ((univ : Finset (Word k)).powersetCard t).filter fun W =>
    ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a ≠ b → a ≠ c → b ≠ c →
      ∀ r : ℝ, r • (point b - point a) + point a ≠ point c

lemma free_bound (hp : ∀ a, F a = P (point a)) (t : ℕ) :
    (freeSets (univ.map F) t).card ≤ (escapes k t).card := by
  apply card_le_card_of_surjOn (fun W => W.map F)
  intro e he
  obtain ⟨he',hc⟩ := mem_filter.mp he
  obtain ⟨hes,he4⟩ := mem_powersetCard.mp he'
  obtain ⟨J,hJ,rfl⟩ := subset_map_iff.mp hes
  rw [card_map] at he4
  refine ⟨J,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hJ,he4⟩,?_⟩,rfl⟩
  intro a ha b hb c hcc hab hac hbc r h
  let T : Finset ℝ² := {F a,F b,F c}
  refine hc (T : Set ℝ²) ?_ (finite_toSet _) ?_ ?_
  · intro y hy
    simp only [T,mem_coe,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_coe.mpr (mem_map_of_mem _ ha)
    · exact mem_coe.mpr (mem_map_of_mem _ hb)
    · exact mem_coe.mpr (mem_map_of_mem _ hcc)
  · rw [Set.ncard_coe_finset]
    simp [T,F.injective.eq_iff,hab,hac,hbc]
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨F a,F b - F a,?_⟩
    intro y hy
    simp only [T,mem_coe,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · refine ⟨r,?_⟩
      change F c = r • (F b - F a) + F a
      rw [hp,hp,hp,← map_sub,← map_smul,← map_add,h]

/-- Each successive required point costs at least a factor r in the
number of samples. The remaining sampling fraction can only decrease. -/
lemma sample_factor {r N l a : ℕ} (hr : 1 ≤ r) (hl : r*l ≤ N) (ha : a ≤ l) :
    r^a * (N-a).choose (l-a) ≤ N.choose l := by
  induction a generalizing l N with
  | zero => simp
  | succ a ih =>
    obtain _|l := l
    · omega
    rw [Nat.mul_succ] at hl
    obtain _|N := N
    · omega
    have hi := ih (N := N) (l := l) (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos l)
    rw [← Nat.add_one_mul_choose_eq, Nat.succ_sub_succ, Nat.succ_sub_succ, pow_succ]
    calc
      _ = (r*l+r) * (r^a * (N-a).choose (l-a)) := by rw [Nat.succ_eq_add_one l]; ring
      _ ≤ _ := Nat.mul_le_mul hl hi

end Erdos589.Grid

namespace Erdos589
open Grid

theorem projected_counts {k : ℕ} (hk : 0 < k) :
    ∃ S : Finset ℝ², S.card = k^3 ∧
      (fours S).card ≤ (Nat.log 2 k+1)*(3375*k^6) ∧
      ∀ t, (freeSets S t).card ≤ (escapes k t).card := by
  obtain ⟨P,_,hi,hr⟩ := project (point (k := k)) point_inj
  let F : Grid.Word k ↪ ℝ² := ⟨fun a => P (point a),hi⟩
  exact ⟨univ.map F, by simp [Grid.Word], four_upper (P := P) hk (fun _ => rfl) hr,
    free_bound (P := P) (fun _ => rfl)⟩

/-- A single escape count in the integer cube suffices to bound g. -/
theorem grid_sample {k r n t : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    (ht : 0 < t) (htn : t ≤ 2*n) (hsize : r*(2*n) ≤ k^3)
    (hfour : (Nat.log 2 k+1)*(3375*k^6) < n*r^4)
    (hcount : (escapes k t).card ≤ r^t) : g n < t := by
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega] at hsize
    have hp : 0 < r*(2*n) := by positivity
    omega
  obtain ⟨S,hS,hQ,hI⟩ := projected_counts hk
  have hl : 2*n ≤ S.card := by rw [hS]; exact (Nat.le_mul_of_pos_left _ hr).trans hsize
  have hsize' : r*(2*n) ≤ S.card := hsize.trans_eq hS.symm
  have hq : (fours S).card * (S.card-4).choose (2*n-4) < n * S.card.choose (2*n) := by
    calc
      _ < n*r^4 * (S.card-4).choose (2*n-4) :=
        Nat.mul_lt_mul_of_pos_right (hQ.trans_lt hfour) (Nat.choose_pos (by omega))
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (sample_factor hr hsize' (by omega))
  have hi : (freeSets S t).card * (S.card-t).choose (2*n-t) ≤ S.card.choose (2*n) :=
    (Nat.mul_le_mul_right _ ((hI t).trans hcount)).trans (sample_factor hr hsize' htn)
  obtain ⟨_,_,_,_,_,hg⟩ := sample_upper S ht (show n ≤ 2*n by omega) hl (by
    rw [show 2*n+1-n = n+1 by omega, mul_add, mul_one, mul_comm (S.card.choose (2*n)) n]
    exact Nat.add_lt_add_of_lt_of_le hq hi)
  exact hg

#print axioms projected_counts
#print axioms grid_sample


/-- A container family only needs to cover the escaping t-sets.
Its members need not themselves be in general position. -/
def Grid.Cover (k t c : ℕ) : Prop :=
  ∃ C : Finset (Finset (Grid.Word k)), C.card ≤ 2^t ∧
    (∀ U ∈ C, U.card ≤ c) ∧ (∀ W ∈ escapes k t, ∃ U ∈ C, W ⊆ U)

lemma Grid.Cover.count {k t c r : ℕ} (hc : Grid.Cover k t c)
    (h : 2^t * c.choose t ≤ r^t) : (escapes k t).card ≤ r^t := by
  obtain ⟨C,hC,hs,hcover⟩ := hc
  have hsub : escapes k t ⊆ C.biUnion (fun U => U.powersetCard t) := by
    intro W hW
    obtain ⟨U,hu,hw⟩ := hcover W hW
    exact mem_biUnion.mpr ⟨U,hu,mem_powersetCard.mpr
      ⟨hw,(mem_powersetCard.mp (mem_filter.mp hW).1).2⟩⟩
  have hcard (U) (hu : U ∈ C) : (U.powersetCard t).card ≤ c.choose t := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (hs U hu)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ C.card * c.choose t := by simpa using sum_le_card_nsmul C _ _ hcard
    _ ≤ 2^t * c.choose t := Nat.mul_le_mul_right _ hC
    _ ≤ _ := h

/-- With k = 2mh and n = m²h the four-set cost is absorbed by a
cube-root logarithmic factor h. Only the cover remains as input. -/
theorem cube_cover_upper {m h t c : ℕ} (hm : 2 ≤ m) (hh : 0 < h)
    (hlog : 3375*(Nat.log 2 (2*m*h)+1) < 4*h^3)
    (ht : 0 < t) (htn : t ≤ 2*(m^2*h))
    (hsize : 2^t * c.choose t ≤ (4*m*h^2)^t) (hc : Grid.Cover (2*m*h) t c) :
    g (m^2*h) < t := by
  have hn : 2 ≤ m^2*h := by nlinarith [Nat.mul_le_mul_left (m^2) hh]
  refine grid_sample (r := 4*m*h^2) (k := 2*m*h) (Nat.succ_le_of_lt (by positivity)) hn ht htn ?_ ?_ (hc.count hsize)
  · exact le_of_eq (by ring)
  · calc
      _ = (3375*(Nat.log 2 (2*m*h)+1)) * (64*m^6*h^6) := by ring
      _ < 4*h^3 * (64*m^6*h^6) := Nat.mul_lt_mul_of_pos_right hlog (by positivity)
      _ = _ := by ring

#print axioms cube_cover_upper

end Erdos589
