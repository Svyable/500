import Subplanes

/-! Point multiplicity and the canonical completion of nine flats. -/
namespace ProofAtlas500.Plane12
open Finset
variable {P : Type} [DecidableEq P]

namespace ArcFamily
variable (D : ArcFamily P)

def onLine (L : Finset P) := D.planes.filter (fun A => L ⊆ A)

theorem line_total {L : Finset P} (hl : L ∈ D.lines) :
    ∑ y ∈ L, D.r y = (D.planes.card : ℤ) + 3 * (D.onLine L).card := by
  have h : ∀ A ∈ D.planes, ((L ∩ A).card : ℤ) =
      1 + 3 * (if L ⊆ A then (1 : ℤ) else 0) := by
    intro A ha
    by_cases a : L ⊆ A
    · simp [a,D.four L hl]
    · simp [a,(D.meets L hl A ha).resolve_right a]
  rw [D.total,sum_congr rfl h,sum_add_distrib,← mul_sum,sum_boole]
  simp [onLine]

theorem line_le {L : Finset P} {y : P} (hy : y ∈ L) :
    ((D.onLine L).card : ℤ) ≤ D.r y := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro A ha
  obtain ⟨ha,s⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,s hy⟩

private theorem no_five {x : P} (hx : x ∈ D.X) (n : D.planes.card = 5)
    (c : ∀ A ∈ D.planes, x ∈ A) : False := by
  have tx : D.through x = D.planes := filter_true_of_mem c
  have rx : D.r x = 5 := by simp [r,tx,n]
  have lo : ∀ y ∈ D.X.erase x, 0 ≤ D.r y ∧ D.r y ≤ 2 := by
    intro y hy
    obtain ⟨ne,hy⟩ := mem_erase.mp hy
    have h := D.atMostTwo hx hy (Ne.symm ne)
    rw [tx] at h
    exact ⟨(D.range_r hy).1,Int.ofNat_le.mpr h⟩
  obtain ⟨s,t,_⟩ := D.power_sums 5 (by omega)
  have p : (∑ y ∈ D.X.erase x, D.r y) = 60 := by rw [sum_erase_eq_sub hx,s,rx]; norm_num
  have q : (∑ y ∈ D.X.erase x, D.r y ^ 2) = 120 := by
    rw [sum_erase_eq_sub hx,t,rx]; norm_num
  have even : ∀ y ∈ D.X.erase x, D.r y = 0 ∨ D.r y = 2 := by
    have le : ∀ y ∈ D.X.erase x, D.r y ^ 2 ≤ 2 * D.r y := by
      intro y hy
      obtain ⟨a,b⟩ := lo y hy
      nlinarith
    have eq := (sum_eq_sum_iff_of_le le).mp (by rw [q,← mul_sum,p]; norm_num)
    intro y hy
    have h := eq y hy
    have := lo y hy
    by_contra bad
    have a : D.r y = 1 := by omega
    norm_num [a] at h
  have mixed : ∀ v : ℤ, v = 0 ∨ v = 2 → ∃ y ∈ D.X.erase x, D.r y = v := by
    intro v hv
    by_contra! h
    have eq : ∀ y ∈ D.X.erase x, D.r y = 2 - v := by
      intro y hy
      have := h y hy
      have := even y hy
      omega
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,card_erase_of_mem hx,D.size] at p
    omega
  obtain ⟨y,hy,ey⟩ := mixed 0 (Or.inl rfl)
  obtain ⟨z,hz,ez⟩ := mixed 2 (Or.inr rfl)
  obtain ⟨L,⟨hl,yl,zl⟩,_⟩ := D.join y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
    (by rintro rfl; omega)
  have tot := D.line_total hl
  have le := D.line_le yl
  have five : ∑ w ∈ L, D.r w = 5 := by omega
  have nx : x ∉ L := by
    intro xl
    have z' : z ∈ L.erase x := mem_erase.mpr ⟨(mem_erase.mp hz).1,zl⟩
    have nonneg : 0 ≤ ∑ w ∈ (L.erase x).erase z, D.r w := sum_nonneg fun w hw =>
      (D.range_r (D.inside L hl (mem_erase.mp (mem_erase.mp hw).2).2)).1
    rw [← sum_erase_add _ _ xl,← sum_erase_add _ _ z'] at five
    omega
  have dv : (2 : ℤ) ∣ ∑ w ∈ L, D.r w := by
    apply dvd_sum
    intro w hw
    rcases even w (mem_erase.mpr ⟨by rintro rfl; contradiction,D.inside L hl hw⟩) with e|e <;>
      simp [e]
  omega

/-- Five planes through a point are impossible, regardless of family size. -/
theorem four_limit {x : P} (hx : x ∈ D.X) : D.r x ≤ 4 := by
  by_contra bad
  have := D.range_r hx
  let E := D.restrict (D.through x) (filter_subset _ _)
  have n : E.planes.card = 5 := by
    change (D.through x).card = 5
    unfold r at *
    omega
  exact E.no_five hx n (fun _ ha => (mem_filter.mp ha).2)

/-- Nine planes miss at most one point since a line has only four points. -/
private theorem zero_le (ht : D.planes.card = 9) :
    (D.X.filter fun x => D.r x = 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,rx⟩ := mem_filter.mp hx
  obtain ⟨hy,ry⟩ := mem_filter.mp hy
  by_contra ne
  obtain ⟨L,⟨hl,xl,yl⟩,_⟩ := D.join x hx y hy ne
  have y' : y ∈ L.erase x := mem_erase.mpr ⟨Ne.symm ne,yl⟩
  have bound : (∑ z ∈ (L.erase x).erase y, D.r z) ≤
      ∑ _z ∈ (L.erase x).erase y, (4 : ℤ) :=
    sum_le_sum fun _ hz => D.four_limit (D.inside L hl (mem_erase.mp (mem_erase.mp hz).2).2)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem y',card_erase_of_mem xl,D.four L hl] at bound
  have tot := D.line_total hl
  rw [← sum_erase_add _ _ xl,← sum_erase_add _ _ y'] at tot
  omega

theorem nine_spectrum (ht : D.planes.card = 9) :
    (D.X.filter fun x => D.r x = 0).card = 1 ∧
    ∀ x ∈ D.X, D.r x = 0 ∨ D.r x = 1 ∨ D.r x = 3 ∨ D.r x = 4 := by
  have eq : ∀ x ∈ D.X,
      12 - 19*D.r x + 8*D.r x^2 - D.r x^3 =
      12 * (if D.r x = 0 then (1 : ℤ) else 0) -
      2 * (if D.r x = 2 then (1 : ℤ) else 0) := by
    intro x hx
    have lo := (D.range_r hx).1
    have hi := D.four_limit hx
    interval_cases (D.r x) <;> norm_num
  have h := sum_congr rfl eq
  obtain ⟨s,t,u⟩ := D.power_sums 9 (by omega)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,
    D.size,s,t,u] at h
  have le := D.zero_le ht
  have no : (D.X.filter fun x => D.r x = 2).card = 0 := by omega
  refine ⟨by omega,fun x hx => ?_⟩
  have ne : D.r x ≠ 2 := by
    intro e
    have hm : x ∈ D.X.filter (fun x => D.r x = 2) := mem_filter.mpr ⟨hx,e⟩
    rw [card_eq_zero.mp no] at hm
    exact notMem_empty _ hm
  have := D.four_limit hx
  have := (D.range_r hx).1
  omega

/-- The extra flat is read directly from the nine incidence counts. -/
def extension : Finset P := D.X.filter fun x => D.r x = 0 ∨ D.r x = 3

theorem extension_size (ht : D.planes.card = 9) : D.extension.card = 13 := by
  obtain ⟨z,values⟩ := D.nine_spectrum ht
  have eq : ∀ x ∈ D.X, D.r x ^ 2 - 5 * D.r x + 4 =
      6 * (if D.r x = 0 then (1 : ℤ) else 0) -
      2 * (if D.r x = 0 ∨ D.r x = 3 then (1 : ℤ) else 0) := by
    intro x hx
    rcases values x hx with a|a|a|a <;> norm_num [a]
  obtain ⟨s,t,_⟩ := D.power_sums 9 (by omega)
  have h := sum_congr rfl eq
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,
    D.size,s,t,z] at h
  unfold extension
  omega

theorem extension_meets (ht : D.planes.card = 9) {L : Finset P} (hl : L ∈ D.lines) :
    (L ∩ D.extension).card = 1 ∨ L ⊆ D.extension := by
  have e : ∀ x ∈ L, (3 : ℤ) ∣ D.r x - 1 + (if x ∈ D.extension then (1 : ℤ) else 0) := by
    intro x hx
    have hy := D.inside L hl hx
    rcases (D.nine_spectrum ht).2 x hy with a|a|a|a <;> norm_num [extension,hy,a]
  have h := dvd_sum e
  rw [sum_add_distrib,sum_sub_distrib,sum_ite_mem L D.extension (fun _ => (1 : ℤ)),
    D.line_total hl,sum_const,sum_const,D.four L hl,ht] at h
  simp only [nsmul_eq_mul,mul_one] at h
  have le := card_le_card (inter_subset_left : L ∩ D.extension ⊆ L)
  rw [D.four L hl] at le
  by_cases one : (L ∩ D.extension).card = 1
  · exact Or.inl one
  · right
    exact (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by
      rw [D.four L hl]; omega)))

theorem extension_new (ht : D.planes.card = 9) : D.extension ∉ D.planes := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.X.filter fun x => D.r x = 0).card by
    rw [(D.nine_spectrum ht).1]; decide)
  obtain ⟨hx,rx⟩ := mem_filter.mp hx
  intro h
  have hx' : x ∈ D.extension := mem_filter.mpr ⟨hx,Or.inl rx⟩
  have pos := card_pos.mpr (show (D.through x).Nonempty from
    ⟨D.extension,mem_filter.mpr ⟨h,hx'⟩⟩)
  unfold r at rx
  omega

theorem extension_free (ht : D.planes.card = 9) {L : Finset P} (hl : L ∈ D.lines)
    (sub : L ⊆ D.extension) : (D.onLine L).card ≤ 1 := by
  have le : ∀ x ∈ L, D.r x ≤ 3 := by
    intro x hx
    have := (mem_filter.mp (sub hx)).2
    omega
  have h := sum_le_sum le
  rw [D.line_total hl,sum_const,nsmul_eq_mul,D.four L hl,ht] at h
  omega

end ArcFamily
namespace Design

variable (K : Design P)

/-- The unique missing flat of a nine-member family. -/
def missing (T : Finset (Finset P)) :=
  K.X.filter fun x => (T.filter fun A => x ∈ A).card % 3 = 0

def Compatible (T : Finset (Finset P)) (A : Finset P) : Prop :=
  A ∉ T ∧ K.Flat A ∧ ∀ L ∈ K.lines, ((insert A T).filter fun B => L ⊆ B).card ≤ 2

theorem nine_completion (T : Finset (Finset P)) (fl : ∀ A ∈ T, K.Flat A)
    (cap : ∀ L ∈ K.lines, (T.filter fun A => L ⊆ A).card ≤ 2) (ht : T.card = 9) :
    K.Compatible T (K.missing T) ∧ ∀ A, K.Compatible T A → A = K.missing T := by
  let D := K.family T fl cap
  have n : D.planes.card = 9 := ht
  have eq : K.missing T = D.extension := by
    ext x
    simp only [missing,ArcFamily.extension,mem_filter]
    change (_ ∧ (D.through x).card % 3 = 0) ↔ (x ∈ D.X ∧ _)
    have h : K.X = D.X := rfl
    rw [h]
    by_cases hx : x ∈ D.X
    · simp only [hx, true_and]
      have hi := D.four_limit hx
      unfold ArcFamily.r at *
      have upper : (D.through x).card ≤ 4 := by omega
      interval_cases (D.through x).card <;> norm_num
    · simp [hx]
  rw [eq]
  constructor
  · refine ⟨D.extension_new n,⟨filter_subset _ _,D.extension_size n,?_⟩,?_⟩
    · intro L hl h
      exact (D.extension_meets n hl).resolve_left (by omega)
    · intro L hl
      rw [filter_insert]
      by_cases a : L ⊆ D.extension
      · rw [ite_eq_left a]
        have h : (T.filter fun B => L ⊆ B).card ≤ 1 := D.extension_free n hl a
        exact (card_insert_le _ _).trans (by omega)
      · rw [ite_eq_right a]
        exact cap L hl
  · rintro A ⟨new,fa,ca⟩
    have f : ∀ B ∈ insert A T, K.Flat B := by
      intro B hb
      rcases mem_insert.mp hb with rfl|h
      · exact fa
      · exact fl B h
    let E := K.family (insert A T) f ca
    have en : E.planes.card = 10 := by
      change (insert A T).card = 10
      rw [card_insert_of_notMem new,ht]
    apply eq_of_subset_of_card_le _ (by rw [fa.2.1,D.extension_size n])
    intro x xa
    have hx := fa.1 xa
    have h := E.rigidity en hx
    have step : E.r x = D.r x + 1 := by
      change (((insert A T).filter (fun B => x ∈ B)).card : ℤ) =
        ((T.filter (fun B => x ∈ B)).card : ℤ) + 1
      rw [filter_insert,ite_eq_left xa,card_insert_of_notMem (by simp [new])]
      omega
    exact mem_filter.mpr ⟨hx,by omega⟩

theorem no_exact_nine (T : Finset (Finset P)) (all : ∀ A, A ∈ T ↔ K.Flat A)
    (cap : ∀ L ∈ K.lines, (T.filter fun A => L ⊆ A).card ≤ 2) : T.card ≠ 9 := by
  intro h
  obtain ⟨new,fl,_⟩ := (K.nine_completion T (fun A => (all A).mp) cap h).1
  exact new ((all _).mpr fl)

end Design
#print axioms ArcFamily.power_sums
#print axioms ArcFamily.four_limit
#print axioms ArcFamily.nine_spectrum
#print axioms ArcFamily.extension_size
#print axioms ArcFamily.extension_meets
#print axioms ArcFamily.extension_new
#print axioms ArcFamily.extension_free
#print axioms Design.nine_completion
#print axioms Design.no_exact_nine
end ProofAtlas500.Plane12
