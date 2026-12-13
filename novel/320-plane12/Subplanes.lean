import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Subplanes in a degree-four arc of order 12

The design-level theorems derive the pair intersection internally. Only the
line multiplicity bound is external in the application to order 12.
-/
namespace ProofAtlas500.Plane12
open Finset

variable {P : Type} [DecidableEq P]

/-- The design on the arc and a family of subplanes. The last two inputs
are the line intersection and at-most-two-per-line hypotheses. -/
structure ArcFamily (P : Type) [DecidableEq P] where
  X : Finset P
  lines : Finset (Finset P)
  planes : Finset (Finset P)
  size : X.card = 40
  inside : ∀ L ∈ lines, L ⊆ X
  four : ∀ L ∈ lines, L.card = 4
  join : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃! L, L ∈ lines ∧ x ∈ L ∧ y ∈ L
  sub : ∀ A ∈ planes, A ⊆ X
  thirteen : ∀ A ∈ planes, A.card = 13
  meets : ∀ L ∈ lines, ∀ A ∈ planes, (L ∩ A).card = 1 ∨ L ⊆ A
  pair : ∀ A ∈ planes, ∀ B ∈ planes, A ≠ B → A ∩ B ∈ lines
  capacity : ∀ L ∈ lines, (planes.filter fun A => L ⊆ A).card ≤ 2

namespace ArcFamily
variable (D : ArcFamily P)

def through (x : P) := D.planes.filter fun A => x ∈ A
def r (x : P) : ℤ := (D.through x).card

private theorem incidence (S : Finset P) (T : Finset (Finset P)) :
    (∑ x ∈ S, ((T.filter fun A => x ∈ A).card : ℤ)) =
      ∑ A ∈ T, ((S ∩ A).card : ℤ) := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_ite_mem S A (fun _ => (1 : ℤ))]
  simp

theorem total (S : Finset P) :
    ∑ x ∈ S, D.r x = ∑ A ∈ D.planes, ((S ∩ A).card : ℤ) :=
  incidence S D.planes

theorem atMostTwo {x y : P} (hx : x ∈ D.X) (hy : y ∈ D.X) (hne : x ≠ y) :
    ((D.through x).filter fun A => y ∈ A).card ≤ 2 := by
  obtain ⟨L,⟨hl,h1,h2⟩,_⟩ := D.join x hx y hy hne
  apply le_trans _ (D.capacity L hl)
  apply card_le_card
  intro A ha
  obtain ⟨ha,ya⟩ := mem_filter.mp ha
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha, (D.meets L hl A ha).resolve_left ?_⟩
  intro e
  exact hne (card_le_one.mp e.le x (mem_inter.mpr ⟨h1,xa⟩) y (mem_inter.mpr ⟨h2,ya⟩))

theorem range_r {x : P} (hx : x ∈ D.X) : 0 ≤ D.r x ∧ D.r x ≤ 5 := by
  unfold r
  refine ⟨by omega, ?_⟩
  by_cases h : (D.through x).Nonempty
  · obtain ⟨A,ha⟩ := h
    obtain ⟨hA,xa⟩ := mem_filter.mp ha
    have h1 : ∑ B ∈ D.through x, ((A ∩ B).card : ℤ) =
        ∑ B ∈ D.through x, (4 + if B = A then (9 : ℤ) else 0) := by
      refine sum_congr rfl fun B hb => ?_
      by_cases e : B = A
      · subst B
        simp [D.thirteen A hA]
      · simp [e,D.four _ (D.pair A hA B (mem_filter.mp hb).1 (Ne.symm e))]
    have h2 : (∑ y ∈ A, (((D.through x).filter fun B => y ∈ B).card : ℤ)) ≤
        ∑ y ∈ A, (2 + if y = x then ((D.through x).card : ℤ) - 2 else 0) := by
      refine sum_le_sum fun y hy => ?_
      by_cases e : y = x
      · subst y
        have hle := card_filter_le (s := D.through x) (fun B => x ∈ B)
        simp only [ite_true]
        omega
      · rw [ite_eq_right e, add_zero]
        exact_mod_cast D.atMostTwo hx (D.sub A hA hy) (Ne.symm e)
    rw [incidence, h1] at h2
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ite_eq_left ha,
      ite_eq_left xa, D.thirteen A hA] at h2
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem triple {A B C : Finset P} (ha : A ∈ D.planes) (hb : B ∈ D.planes)
    (hc : C ∈ D.planes) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    (A ∩ B ∩ C).card = 1 := by
  have hl := D.pair A ha B hb ab
  refine (D.meets _ hl C hc).resolve_right fun h => ?_
  have t : ({A,B,C} : Finset (Finset P)) ⊆ D.planes.filter (fun U => A ∩ B ⊆ U) := by
    intro U hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨ha,inter_subset_left⟩
    · exact mem_filter.mpr ⟨hb,inter_subset_right⟩
    · exact mem_filter.mpr ⟨hc,h⟩
  have := (card_le_card t).trans (D.capacity _ hl)
  simp [ab,ac,bc] at this

theorem linear (S : Finset P) (f : P → ℤ) :
    ∑ x ∈ S, D.r x * f x = ∑ A ∈ D.planes, ∑ x ∈ S ∩ A, f x := by
  simp_rw [← sum_ite_mem]
  rw [sum_comm (s := D.planes)]
  refine sum_congr rfl fun x _ => ?_
  simp [r,through,← sum_filter]

theorem power_sums (t : ℤ) (ht : (D.planes.card : ℤ) = t) :
    (∑ x ∈ D.X, D.r x) = t*13 ∧ (∑ x ∈ D.X, D.r x ^ 2) = t*(4*t+9) ∧
      (∑ x ∈ D.X, D.r x ^ 3) = t*((t+6)*t+3*t+3) := by
  have first : ∀ A ∈ D.planes, ∑ x ∈ A, D.r x = 4*t+9 := by
    intro A ha
    rw [D.total]
    calc
      _ = ∑ B ∈ D.planes, (4 + if B = A then (9 : ℤ) else 0) := by
        refine sum_congr rfl fun B hb => ?_
        by_cases e : B = A
        · subst B
          simp [D.thirteen A ha]
        · simp [e,D.four _ (D.pair A ha B hb (Ne.symm e))]
      _ = 4*t+9 := by simp [sum_add_distrib,ha,ht]; ring
  have second : ∀ A ∈ D.planes, ∑ x ∈ A, D.r x * D.r x = (t+6)*t+3*t+3 := by
    intro A ha
    rw [D.linear A D.r]
    calc
      _ = ∑ B ∈ D.planes, (t+6 + if B = A then (3*t+3 : ℤ) else 0) := by
        refine sum_congr rfl fun B hb => ?_
        by_cases e : B = A
        · subst B
          simp [first A ha]; ring
        rw [D.total]
        have ab := Ne.symm e
        calc
          _ = ∑ C ∈ D.planes, (1 + (if C = A then (3 : ℤ) else 0) +
              if C = B then 3 else 0) := by
            refine sum_congr rfl fun C hc => ?_
            by_cases ca : C = A
            · subst C
              simp [ab,
                D.four _ (D.pair A ha B hb ab)]
            by_cases cb : C = B
            · subst C
              simp [e,
                D.four _ (D.pair A ha B hb ab)]
            simp only [ite_eq_right ca,ite_eq_right cb,D.triple ha hb hc ab (Ne.symm ca) (Ne.symm cb)]; norm_num
          _ = _ := by simp [sum_add_distrib,ha,hb,ht,e]; ring
      _ = (t+6)*t+3*t+3 := by simp [sum_add_distrib,ha,ht]; ring
  refine ⟨?_,?_,?_⟩
  · rw [D.total]
    exact (sum_congr rfl fun A ha => show ((D.X ∩ A).card : ℤ) = 13 by
      simp [inter_eq_right.mpr (D.sub A ha), D.thirteen A ha]).trans (by simp [ht])
  · simp_rw [pow_two]
    rw [D.linear D.X D.r]
    exact (sum_congr rfl fun A ha => (by rw [inter_eq_right.mpr (D.sub A ha)]; exact first A ha :
      ∑ x ∈ D.X ∩ A, D.r x = 4*t+9)).trans (by simp [ht])
  · have cube (v : ℤ) : v ^ 3 = v * (v * v) := by ring
    simp_rw [cube]
    rw [D.linear D.X (fun x => D.r x * D.r x)]
    exact (sum_congr rfl fun A ha => (by rw [inter_eq_right.mpr (D.sub A ha)]; exact second A ha :
      ∑ x ∈ D.X ∩ A, D.r x * D.r x = (t+6)*t+3*t+3)).trans (by simp [ht])

theorem moments (ht : D.planes.card = 10) :
    (∑ x ∈ D.X, D.r x) = 130 ∧ (∑ x ∈ D.X, D.r x ^ 2) = 490 ∧
      (∑ x ∈ D.X, D.r x ^ 3) = 1930 := by
  simpa using D.power_sums 10 (by omega)

/-- On an uncovered point's pencil, every plane contributes once per line. -/
private theorem line_sum {x : P} (ht : D.planes.card = 10) (hz : D.r x = 0)
    {L : Finset P} (hl : L ∈ D.lines) (hx : x ∈ L) : ∑ y ∈ L, D.r y = 10 := by
  have no : D.through x = ∅ := card_eq_zero.mp (by unfold r at hz; omega)
  rw [D.total]
  calc
    _ = ∑ _A ∈ D.planes, (1 : ℤ) := by
      refine sum_congr rfl fun A ha => ?_
      have e := (D.meets L hl A ha).resolve_right fun s => by
        have h : A ∈ D.through x := mem_filter.mpr ⟨ha,s hx⟩
        simp [no] at h
      simp [e]
    _ = 10 := by simp [ht]

def pencil (x : P) := D.lines.filter fun L => x ∈ L

private theorem partition {x : P} (hx : x ∈ D.X) (f : P → ℤ) :
    (∑ L ∈ D.pencil x, ∑ y ∈ L.erase x, f y) = ∑ y ∈ D.X.erase x, f y := by
  calc
    _ = ∑ L ∈ D.pencil x, ∑ y ∈ D.X.erase x, if y ∈ L then f y else 0 := by
      refine sum_congr rfl fun L hl => ?_
      rw [sum_ite_mem]
      have e : D.X.erase x ∩ L = L.erase x := by
        ext y
        simp only [mem_inter,mem_erase]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
          ⟨⟨h.1,D.inside L (mem_filter.mp hl).1 h.2⟩,h.2⟩⟩
      rw [e]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      obtain ⟨L,⟨hl,h1,h2⟩,uniq⟩ := D.join x hx y hy (Ne.symm ne)
      rw [sum_eq_single_of_mem L (show L ∈ D.pencil x from mem_filter.mpr ⟨hl,h1⟩),ite_eq_left h2]
      intro M hm mn
      exact ite_eq_right fun ym => mn (uniq M ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2,ym⟩)

private theorem pencil_size {x : P} (hx : x ∈ D.X) : (D.pencil x).card = 13 := by
  have h := D.partition hx (fun _ => 1)
  have e : ∀ L ∈ D.pencil x, ∑ _y ∈ L.erase x, (1 : ℤ) = 3 := by
    intro L hl
    obtain ⟨hl,hx⟩ := mem_filter.mp hl
    simp [card_erase_of_mem hx,D.four L hl]
  rw [sum_congr rfl e] at h
  simp [card_erase_of_mem hx,D.size] at h
  omega

private def cost (a : ℤ) := 4*a^3 - 33*a^2

private theorem three_cost (a b c : ℤ) (ha : 0 ≤ a ∧ a ≤ 5)
    (hb : 0 ≤ b ∧ b ≤ 5) (hc : 0 ≤ c ∧ c ≤ 5) (hs : a+b+c = 10) :
    -650 ≤ cost a + cost b + cost c ∧
    (cost a + cost b + cost c = -650 → a ≠ 1 ∧ a ≠ 2) := by
  have h : ∀ i j k : Fin 6, (i.val : ℤ) + j.val + k.val = 10 →
      -650 ≤ cost i.val + cost j.val + cost k.val ∧
      (cost i.val + cost j.val + cost k.val = -650 → (i.val : ℤ) ≠ 1 ∧ (i.val : ℤ) ≠ 2) := by
    decide +kernel
  specialize h ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩ ⟨c.toNat,by omega⟩
  simpa [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg hc.1,hs] using h

private theorem avoid {x : P} (hx : x ∈ D.X) (ht : D.planes.card = 10) (hz : D.r x = 0)
    {y : P} (hy : y ∈ D.X) : D.r y ≠ 1 ∧ D.r y ≠ 2 := by
  let f := fun z => cost (D.r z)
  have bound : ∀ L ∈ D.pencil x, ∀ a ∈ L.erase x,
      -650 ≤ ∑ z ∈ L.erase x, f z ∧
      ((∑ z ∈ L.erase x, f z) = -650 → D.r a ≠ 1 ∧ D.r a ≠ 2) := by
    intro L hl a ha
    obtain ⟨hl,xl⟩ := mem_filter.mp hl
    have sz : (L.erase x).card = 3 := by rw [card_erase_of_mem xl,D.four L hl]
    obtain ⟨b,c,bc,hbc⟩ := card_eq_two.mp
      (show ((L.erase x).erase a).card = 2 by rw [card_erase_of_mem ha,sz])
    have aux : ∀ z ∈ L.erase x, 0 ≤ D.r z ∧ D.r z ≤ 5 :=
      fun z h => D.range_r (D.inside L hl (mem_erase.mp h).2)
    have ba : b ∈ L.erase x := (mem_erase.mp (show b ∈ (L.erase x).erase a by simp [hbc])).2
    have ca : c ∈ L.erase x := (mem_erase.mp (show c ∈ (L.erase x).erase a by simp [hbc])).2
    have e (g : P → ℤ) : ∑ z ∈ L.erase x, g z = g a + g b + g c := by
      rw [← sum_erase_add _ _ ha,hbc,sum_pair bc]
      ring
    have hs := D.line_sum ht hz hl xl
    rw [← sum_erase_add _ _ xl,hz,e] at hs
    rw [e]
    exact three_cost _ _ _ (aux a ha) (aux b ba) (aux c ca) (by omega)
  have lo : ∀ L ∈ D.pencil x, (-650 : ℤ) ≤ ∑ z ∈ L.erase x, f z := by
    intro L hl
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L.erase x).card by
      rw [card_erase_of_mem (mem_filter.mp hl).2,D.four L (mem_filter.mp hl).1]; decide)
    exact (bound L hl a ha).1
  have tight : ∀ L ∈ D.pencil x, (-650 : ℤ) = ∑ z ∈ L.erase x, f z := by
    apply (sum_eq_sum_iff_of_le lo).mp
    rw [D.partition hx f,sum_erase_eq_sub hx,sum_const,D.pencil_size hx]
    obtain ⟨_,h2,h3⟩ := D.moments ht
    simp only [f,cost,sum_sub_distrib,← mul_sum,hz,h2,h3]
    norm_num
  by_cases e : x = y
  · subst y; omega
  obtain ⟨L,⟨hl,xl,yl⟩,_⟩ := D.join x hx y hy e
  have lp : L ∈ D.pencil x := mem_filter.mpr ⟨hl,xl⟩
  exact (bound L lp y (mem_erase.mpr ⟨Ne.symm e,yl⟩)).2 (tight L lp).symm

private theorem counts_zero {x : P} (hx : x ∈ D.X) (ht : D.planes.card = 10)
    (hz : D.r x = 0) :
    (D.X.filter fun y => D.r y = 0).card = 4 ∧ (D.X.filter fun y => D.r y = 5).card = 6 := by
  obtain ⟨h1,h2,h3⟩ := D.moments ht
  have e0 : ∀ y ∈ D.X, -60 * (if D.r y = 0 then (1 : ℤ) else 0) =
      D.r y ^ 3 - 12 * D.r y ^ 2 + 47 * D.r y - 60 := by
    intro y hy
    have h := D.avoid hx ht hz hy
    have hr := D.range_r hy
    have : D.r y = 0 ∨ D.r y = 3 ∨ D.r y = 4 ∨ D.r y = 5 := by omega
    rcases this with a|a|a|a <;> norm_num [a]
  have e5 : ∀ y ∈ D.X, 10 * (if D.r y = 5 then (1 : ℤ) else 0) =
      D.r y ^ 3 - 7 * D.r y ^ 2 + 12 * D.r y := by
    intro y hy
    have h := D.avoid hx ht hz hy
    have hr := D.range_r hy
    have : D.r y = 0 ∨ D.r y = 3 ∨ D.r y = 4 ∨ D.r y = 5 := by omega
    rcases this with a|a|a|a <;> norm_num [a]
  have a := sum_congr rfl e0
  have b := sum_congr rfl e5
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_const,
    nsmul_eq_mul,D.size,h1,h2,h3] at a b
  omega

private theorem companion {x u : P} (hx : x ∈ D.X) (hu : u ∈ D.X)
    (ht : D.planes.card = 10) (hz : D.r x = 0) (hf : D.r u = 5) :
    ∃ L ∈ D.lines, x ∈ L ∧ u ∈ L ∧ ∃ v ∈ L, v ≠ u ∧
      D.through v = D.planes \ D.through u := by
  have xu : x ≠ u := by intro e; subst u; omega
  obtain ⟨L,⟨hl,xl,ul⟩,_⟩ := D.join x hx u hu xu
  have um : u ∈ L.erase x := mem_erase.mpr ⟨Ne.symm xu,ul⟩
  obtain ⟨b,c,bc,hbc⟩ := card_eq_two.mp (show ((L.erase x).erase u).card = 2 by
    rw [card_erase_of_mem um,card_erase_of_mem xl,D.four L hl])
  have hb := mem_erase.mp (show b ∈ (L.erase x).erase u by simp [hbc])
  have hc := mem_erase.mp (show c ∈ (L.erase x).erase u by simp [hbc])
  have bl := (mem_erase.mp hb.2).2
  have cl := (mem_erase.mp hc.2).2
  have s := D.line_sum ht hz hl xl
  rw [← sum_erase_add _ _ xl,← sum_erase_add _ _ um,hbc,sum_pair bc] at s
  have h1 := D.range_r (D.inside L hl bl)
  have h2 := D.range_r (D.inside L hl cl)
  have h3 := D.avoid hx ht hz (D.inside L hl bl)
  have h4 := D.avoid hx ht hz (D.inside L hl cl)
  obtain ⟨v,vl,ne,hv⟩ : ∃ v ∈ L, v ≠ u ∧ D.r v = 5 := by
    rcases (show D.r b = 5 ∨ D.r c = 5 by omega) with h|h
    · exact ⟨b,bl,hb.1,h⟩
    · exact ⟨c,cl,hc.1,h⟩
  refine ⟨L,hl,xl,ul,v,vl,ne,eq_of_subset_of_card_le ?_ ?_⟩
  · intro A ha
    obtain ⟨ha,va⟩ := mem_filter.mp ha
    refine mem_sdiff.mpr ⟨ha, fun a => ?_⟩
    have ua := (mem_filter.mp a).2
    rcases D.meets L hl A ha with one|sub
    · exact ne (card_le_one.mp one.le v (mem_inter.mpr ⟨vl,va⟩) u (mem_inter.mpr ⟨ul,ua⟩))
    · have xa : A ∈ D.through x := mem_filter.mpr ⟨ha,sub xl⟩
      have := card_pos.mpr ⟨A,xa⟩
      unfold r at hz
      omega
  · rw [card_sdiff_of_subset (show D.through u ⊆ D.planes from filter_subset _ _)]
    unfold r at hf hv
    omega

/-- No point can be missed by ten planes. A fivefold point would have
the same complementary partner on every join to a missed point. -/
theorem covered (ht : D.planes.card = 10) {x : P} (hx : x ∈ D.X) : D.r x ≠ 0 := by
  intro hz
  obtain ⟨h0,h5⟩ := D.counts_zero hx ht hz
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (D.X.filter fun y => D.r y = 5).card by omega)
  obtain ⟨hu,hf⟩ := mem_filter.mp hu
  obtain ⟨L,hl,_,ul,v,vl,ne,ev⟩ := D.companion hx hu ht hz hf
  have sub : (D.X.filter fun y => D.r y = 0) ⊆ L := by
    intro y hy
    obtain ⟨hy,zy⟩ := mem_filter.mp hy
    obtain ⟨M,hm,ym,um,w,wm,_,ew⟩ := D.companion hy hu ht zy hf
    have vw : v = w := by
      by_contra diff
      have h := D.atMostTwo (D.inside L hl vl) (D.inside M hm wm) diff
      have incl : D.through v ⊆ (D.through v).filter (fun A => w ∈ A) := by
        intro A ha
        have ha' : A ∈ D.through w := by rw [ew,← ev]; exact ha
        exact mem_filter.mpr ⟨ha,(mem_filter.mp ha').2⟩
      have hle := (card_le_card incl).trans h
      rw [ev,card_sdiff_of_subset (show D.through u ⊆ D.planes from filter_subset _ _)] at hle
      unfold r at hf
      omega
    subst w
    obtain ⟨_,_,unique⟩ := D.join v (D.inside L hl vl) u hu ne
    have e := (unique M ⟨hm,wm,um⟩).trans (unique L ⟨hl,vl,ul⟩).symm
    exact e ▸ ym
  have e := eq_of_subset_of_card_le sub (by rw [D.four L hl,h0])
  rw [← e] at ul
  have := (mem_filter.mp ul).2
  omega

/-- Equality forces the one-or-four replication pattern. -/
theorem rigidity (ht : D.planes.card = 10) {x : P} (hx : x ∈ D.X) :
    D.r x = 1 ∨ D.r x = 4 := by
  obtain ⟨h1,h2,h3⟩ := D.moments ht
  let g := fun y => D.r y ^ 3 - 10 * D.r y ^ 2 + 29 * D.r y - 20
  have pos : ∀ y ∈ D.X, 0 ≤ g y := by
    intro y hy
    have h := D.range_r hy
    have z := D.covered ht hy
    have e : D.r y = 1 ∨ D.r y = 2 ∨ D.r y = 3 ∨ D.r y = 4 ∨ D.r y = 5 := by omega
    rcases e with a|a|a|a|a <;> norm_num [g,a]
  have sum : ∑ y ∈ D.X, g y = 0 := by
    simp only [g,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,D.size,h1,h2,h3]
    norm_num
  have eq : ∀ y ∈ D.X, D.r y = 1 ∨ D.r y = 4 ∨ D.r y = 5 := by
    intro y hy
    have z := (sum_eq_zero_iff_of_nonneg pos).mp sum y hy
    have h := D.range_r hy
    by_contra bad
    have e : D.r y = 0 ∨ D.r y = 2 ∨ D.r y = 3 := by omega
    rcases e with a|a|a <;> norm_num [g,a] at z
  let f := fun y => D.r y ^ 2 - 5 * D.r y + 4
  have ge : ∀ y ∈ D.X, 0 ≤ f y := by
    intro y hy
    rcases eq y hy with a|a|a <;> norm_num [f,a]
  have zero : ∑ y ∈ D.X, f y = 0 := by
    simp only [f,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,D.size,h1,h2]
    norm_num
  have z := (sum_eq_zero_iff_of_nonneg ge).mp zero x hx
  rcases eq x hx with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  · norm_num [f,a] at z

def restrict (T : Finset (Finset P)) (h : T ⊆ D.planes) : ArcFamily P where
  X := D.X
  lines := D.lines
  planes := T
  size := D.size
  inside := D.inside
  four := D.four
  join := D.join
  sub := fun A ha => D.sub A (h ha)
  thirteen := fun A ha => D.thirteen A (h ha)
  meets := fun L hl A ha => D.meets L hl A (h ha)
  pair := fun A ha B hb => D.pair A (h ha) B (h hb)
  capacity := fun L hl => (card_le_card (filter_subset_filter _ h)).trans (D.capacity L hl)

private theorem delete_one (ht : D.planes.card = 11) {A : Finset P} (ha : A ∈ D.planes)
    {x : P} (hx : x ∈ D.X) :
    D.r x - (if x ∈ A then 1 else 0) = 1 ∨ D.r x - (if x ∈ A then 1 else 0) = 4 := by
  let E := D.restrict (D.planes.erase A) (erase_subset _ _)
  have he : E.planes.card = 10 := by
    change (D.planes.erase A).card = 10
    rw [card_erase_of_mem ha,ht]
  have eq : E.r x = D.r x - (if x ∈ A then 1 else 0) := by
    change (((D.planes.erase A).filter fun B => x ∈ B).card : ℤ) =
      ((D.planes.filter fun B => x ∈ B).card : ℤ) - _
    rw [← sum_boole,← sum_boole,sum_erase_eq_sub ha]
  rw [← eq]
  exact E.rigidity he hx

private theorem no_eleven (ht : D.planes.card = 11) : False := by
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < D.planes.card by omega)
  obtain ⟨B,hb,ne⟩ := exists_mem_ne (show 1 < D.planes.card by omega) A
  obtain ⟨x,xa,xb⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∩ B).card < A.card by
      rw [D.four _ (D.pair A ha B hb (Ne.symm ne)),D.thirteen A ha]; decide)
  have hx := D.sub A ha xa
  have a := D.delete_one ht ha hx
  have b := D.delete_one ht hb hx
  simp only [ite_eq_left xa] at a
  rw [ite_eq_right (show x ∉ B from fun h => xb (mem_inter.mpr ⟨xa,h⟩))] at b
  omega

/-- The line capacity two input forces a global bound of ten. -/
theorem ten : D.planes.card ≤ 10 := by
  by_contra h
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 11 ≤ D.planes.card by omega)
  exact (D.restrict T sub).no_eleven sz

/-- The ten singly covered points form a cap. -/
def singles := D.X.filter fun x => D.r x = 1

theorem cap_size (ht : D.planes.card = 10) : D.singles.card = 10 := by
  have h : ∀ x ∈ D.X, D.r x = 4 - 3 * (if D.r x = 1 then (1 : ℤ) else 0) := by
    intro x hx
    rcases D.rigidity ht hx with a|a <;> norm_num [a]
  have e := sum_congr rfl h
  rw [(D.moments ht).1,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,D.size] at e
  unfold singles
  omega

theorem cap_identity (ht : D.planes.card = 10) {L : Finset P} (hl : L ∈ D.lines) :
    (L ∩ D.singles).card + (D.planes.filter fun A => L ⊆ A).card = 2 := by
  have h1 : ∀ x ∈ L, D.r x = 4 - 3 * (if x ∈ D.singles then (1 : ℤ) else 0) := by
    intro x hx
    have hy := D.inside L hl hx
    rcases D.rigidity ht hy with a|a <;> norm_num [singles,hy,a]
  have h2 : ∀ A ∈ D.planes, ((L ∩ A).card : ℤ) =
      1 + 3 * (if L ⊆ A then (1 : ℤ) else 0) := by
    intro A ha
    by_cases h : L ⊆ A
    · simp [h,D.four L hl]
    · simp [h,(D.meets L hl A ha).resolve_right h]
  have e := D.total L
  rw [sum_congr rfl h1,sum_congr rfl h2,sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,sum_ite_mem L D.singles (fun _ => (1 : ℤ)),sum_boole] at e
  simp only [sum_const,nsmul_eq_mul,D.four L hl,ht] at e
  omega

/-- On the ten plane labels the fourfold points give a Steiner 3-(10,4,1)
system. Each triple has precisely one point, whose support has size four. -/
theorem steiner (ht : D.planes.card = 10) {A B C : Finset P}
    (ha : A ∈ D.planes) (hb : B ∈ D.planes) (hc : C ∈ D.planes)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    ∃! x, x ∈ D.X ∧ D.r x = 4 ∧ x ∈ A ∧ x ∈ B ∧ x ∈ C := by
  obtain ⟨x,hx,u⟩ := card_eq_one_iff_existsUnique.mp (D.triple ha hb hc ab ac bc)
  obtain ⟨h,xc⟩ := mem_inter.mp hx
  obtain ⟨xa,xb⟩ := mem_inter.mp h
  have xx := D.sub A ha xa
  have sub : ({A,B} : Finset (Finset P)) ⊆ D.through x := by
    intro T hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact mem_filter.mpr ⟨ha,xa⟩
    · exact mem_filter.mpr ⟨hb,xb⟩
  have ge := card_le_card sub
  rw [card_pair ab] at ge
  have four := (D.rigidity ht xx).resolve_left (by unfold r; omega)
  refine ⟨x,⟨xx,four,xa,xb,xc⟩,?_⟩
  rintro y ⟨_,_,ya,yb,yc⟩
  exact u y (mem_inter.mpr ⟨mem_inter.mpr ⟨ya,yb⟩,yc⟩)


theorem one_single (ht : D.planes.card = 10) {A : Finset P} (ha : A ∈ D.planes) :
    (A ∩ D.singles).card = 1 := by
  have lhs : ∀ x ∈ A, D.r x = 4 - 3 * (if x ∈ D.singles then (1 : ℤ) else 0) := by
    intro x hx
    have hy := D.sub A ha hx
    rcases D.rigidity ht hy with a|a <;> norm_num [singles,hy,a]
  have rhs : ∀ B ∈ D.planes, ((A ∩ B).card : ℤ) =
      4 + if B = A then (9 : ℤ) else 0 := by
    intro B hb
    by_cases e : B = A
    · subst B; simp [D.thirteen A ha]
    · simp [e,D.four _ (D.pair A ha B hb (Ne.symm e))]
  have e := D.total A
  rw [sum_congr rfl lhs,sum_congr rfl rhs,sum_sub_distrib,sum_add_distrib,← mul_sum,
    sum_ite_mem A D.singles (fun _ => (1 : ℤ)),sum_ite_eq',ite_eq_left ha] at e
  simp only [sum_const,nsmul_eq_mul,D.thirteen A ha,ht] at e
  omega

/-- Two distinct points determine the plane labels containing their line. -/
theorem line_labels {x y : P} {L : Finset P} (hl : L ∈ D.lines)
    (xl : x ∈ L) (yl : y ∈ L) (ne : x ≠ y) :
    D.through x ∩ D.through y = D.planes.filter (fun A => L ⊆ A) := by
  ext A
  simp only [through,mem_inter,mem_filter]
  constructor
  · rintro ⟨⟨ha,xa⟩,_,ya⟩
    exact ⟨ha,(D.meets L hl A ha).resolve_left fun h =>
      ne (card_le_one.mp h.le x (mem_inter.mpr ⟨xl,xa⟩) y (mem_inter.mpr ⟨yl,ya⟩))⟩
  · rintro ⟨ha,h⟩
    exact ⟨⟨ha,h xl⟩,ha,h yl⟩

theorem labels_injective (ht : D.planes.card = 10) {x y : P} (hx : x ∈ D.X)
    (hy : y ∈ D.X) (h : D.through x = D.through y) : x = y := by
  by_contra ne
  obtain ⟨L,⟨hl,xl,yl⟩,_⟩ := D.join x hx y hy ne
  have e := D.line_labels hl xl yl ne
  rw [← h,inter_self] at e
  have le := D.capacity L hl
  rw [← e] at le
  have rx := (D.rigidity ht hx).resolve_right (by unfold r; omega)
  have ry : D.r y = 1 := by unfold r at *; rw [← h]; exact rx
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (D.through x).card by unfold r at rx; omega)
  have hb : A ∈ D.through y := h ▸ ha
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  have ya := (mem_filter.mp hb).2
  exact ne (card_le_one.mp (D.one_single ht ha).le x
    (mem_inter.mpr ⟨xa,mem_filter.mpr ⟨hx,rx⟩⟩) y
    (mem_inter.mpr ⟨ya,mem_filter.mpr ⟨hy,ry⟩⟩))

/-- Disjoint fourfold supports force the two singleton labels left over. -/
theorem missing_labels (ht : D.planes.card = 10) {x y : P} {L : Finset P}
    (hl : L ∈ D.lines) (xl : x ∈ L) (yl : y ∈ L) (ne : x ≠ y)
    (rx : D.r x = 4) (ry : D.r y = 4)
    (dis : D.through x ∩ D.through y = ∅) (A : Finset P) (ha : A ∈ D.planes) :
    (∃ z ∈ L ∩ D.singles, z ∈ A) ↔ x ∉ A ∧ y ∉ A := by
  have e := D.line_labels hl xl yl ne
  rw [dis] at e
  have one := (D.meets L hl A ha).resolve_right fun sub => by
    have h : A ∈ D.planes.filter (fun B => L ⊆ B) := mem_filter.mpr ⟨ha,sub⟩
    rw [← e] at h
    exact notMem_empty _ h
  constructor
  · rintro ⟨z,hz,za⟩
    obtain ⟨zl,zs⟩ := mem_inter.mp hz
    have rz := (mem_filter.mp zs).2
    have unique := card_le_one.mp one.le z (mem_inter.mpr ⟨zl,za⟩)
    constructor
    · intro xa
      have := unique x (mem_inter.mpr ⟨xl,xa⟩)
      subst z; omega
    · intro ya
      have := unique y (mem_inter.mpr ⟨yl,ya⟩)
      subst z; omega
  · rintro ⟨xa,ya⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (L ∩ A).card by omega)
    obtain ⟨zl,za⟩ := mem_inter.mp hz
    have count := D.cap_identity ht hl
    rw [← e,card_empty] at count
    have sub : L ∩ D.singles ⊆ (L.erase x).erase y := by
      intro w hw
      obtain ⟨wl,ws⟩ := mem_inter.mp hw
      have rw' := (mem_filter.mp ws).2
      exact mem_erase.mpr ⟨by rintro rfl; omega,mem_erase.mpr ⟨by rintro rfl; omega,wl⟩⟩
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne,yl⟩),card_erase_of_mem xl,D.four L hl]
      omega)
    refine ⟨z,?_,za⟩
    rw [eq]
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      mem_erase.mpr ⟨by rintro rfl; contradiction,zl⟩⟩

end ArcFamily

/-- A Steiner 2-(40,4,1) design. Every line here is a trace on the arc. -/
structure Design (P : Type) [DecidableEq P] where
  X : Finset P
  lines : Finset (Finset P)
  size : X.card = 40
  inside : ∀ L ∈ lines, L ⊆ X
  four : ∀ L ∈ lines, L.card = 4
  join : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃! L, L ∈ lines ∧ x ∈ L ∧ y ∈ L

namespace Design
variable (K : Design P)

/-- A 13-point set closed under joining pairs. -/
def Flat (A : Finset P) : Prop :=
  A ⊆ K.X ∧ A.card = 13 ∧ ∀ L ∈ K.lines, 2 ≤ (L ∩ A).card → L ⊆ A

private def bare : ArcFamily P where
  X := K.X
  lines := K.lines
  planes := ∅
  size := K.size
  inside := K.inside
  four := K.four
  join := K.join
  sub := by simp
  thirteen := by simp
  meets := by simp
  pair := by simp
  capacity := by simp

private theorem count_pencil {x : P} (hx : x ∈ K.X) {S : Finset P} (hs : S ⊆ K.X) :
    (∑ L ∈ K.bare.pencil x, (((L.erase x) ∩ S).card : ℤ)) = ((S.erase x).card : ℤ) := by
  have h := K.bare.partition hx (fun y => if y ∈ S then 1 else 0)
  have e : K.bare.X.erase x ∩ S = S.erase x := by
    ext y
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hs h.2⟩,h.2⟩⟩
  simp only [sum_ite_mem _ S (fun _ => (1 : ℤ)),sum_const,nsmul_eq_mul,mul_one,e] at h
  exact h

theorem flat_meets {A L : Finset P} (ha : K.Flat A) (hl : L ∈ K.lines) :
    (L ∩ A).card = 1 ∨ L ⊆ A := by
  by_cases h : L ⊆ A
  · exact Or.inr h
  left
  obtain ⟨x,xl,xa⟩ := not_subset.mp h
  have hx := K.inside L hl xl
  have e (M : Finset P) : M.erase x ∩ A = M ∩ A := by
    ext y
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by rintro rfl; exact xa h.2,h.1⟩,h.2⟩⟩
  have le : ∀ M ∈ K.bare.pencil x, ((M.erase x ∩ A).card : ℤ) ≤ 1 := by
    intro M hm
    rw [e]
    obtain ⟨hm,xm⟩ := mem_filter.mp hm
    have : ¬ 2 ≤ (M ∩ A).card := fun hh => xa (ha.2.2 M hm hh xm)
    omega
  have eq : ∀ M ∈ K.bare.pencil x, ((M.erase x ∩ A).card : ℤ) = 1 := by
    apply (sum_eq_sum_iff_of_le le).mp
    rw [K.count_pencil hx ha.1,erase_eq_of_notMem xa,ha.2.1,sum_const,
      K.bare.pencil_size hx]
    norm_num
  have r := eq L (mem_filter.mpr ⟨hl,xl⟩)
  rw [e] at r
  omega

/-- In a 2-(40,4,1) design distinct closed 13-sets meet in a line.
Count the lines of the first flat through a point outside the second. -/
theorem flat_pair {A B : Finset P} (ha : K.Flat A) (hb : K.Flat B)
    (ab : A ≠ B) : A ∩ B ∈ K.lines := by
  obtain ⟨x,xa,xb⟩ := not_subset.mp
    (show ¬ A ⊆ B from fun h => ab (eq_of_subset_of_card_le h (by rw [ha.2.1,hb.2.1])))
  have hx := ha.1 xa
  have per : ∀ L ∈ K.bare.pencil x,
      ((L.erase x ∩ A).card : ℤ) = 3 * ((L.erase x ∩ (A ∩ B)).card : ℤ) := by
    intro L hl
    obtain ⟨hl,xl⟩ := mem_filter.mp hl
    rcases K.flat_meets ha hl with one|sub
    · have em : L.erase x ∩ A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy,ya⟩ := mem_inter.mp hy
        obtain ⟨ne,yl⟩ := mem_erase.mp hy
        exact ne (card_le_one.mp one.le y (mem_inter.mpr ⟨yl,ya⟩) x (mem_inter.mpr ⟨xl,xa⟩))
      rw [← inter_assoc,em]
      simp
    · have le : L.erase x ⊆ A := (erase_subset _ _).trans sub
      have e : L.erase x ∩ B = L ∩ B := by
        ext y
        simp only [mem_inter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by rintro rfl; exact xb h.2,h.1⟩,h.2⟩⟩
      have one := (K.flat_meets hb hl).resolve_right fun s => xb (s xl)
      rw [← inter_assoc,inter_eq_left.mpr le,e,one,card_erase_of_mem xl,K.four L hl]
      norm_num
  have count := sum_congr rfl per
  rw [K.count_pencil hx ha.1,← mul_sum,K.count_pencil hx
    (show A ∩ B ⊆ K.X from inter_subset_left.trans ha.1),card_erase_of_mem xa,ha.2.1,
    erase_eq_of_notMem (show x ∉ A ∩ B from fun h => xb (mem_inter.mp h).2)] at count
  have sz : (A ∩ B).card = 4 := by omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨z,hz,ne⟩ := exists_mem_ne (show 1 < (A ∩ B).card by omega) y
  obtain ⟨L,⟨hl,zl,yl⟩,_⟩ := K.join z (ha.1 (mem_inter.mp hz).1) y
    (ha.1 (mem_inter.mp hy).1) ne
  have inFlat {T : Finset P} (h : K.Flat T) (zt : z ∈ T) (yt : y ∈ T) : L ⊆ T :=
    (K.flat_meets h hl).resolve_left fun he => ne (card_le_one.mp he.le z
      (mem_inter.mpr ⟨zl,zt⟩) y (mem_inter.mpr ⟨yl,yt⟩))
  have eq : L = A ∩ B := eq_of_subset_of_card_le (subset_inter
    (inFlat ha (mem_inter.mp hz).1 (mem_inter.mp hy).1)
    (inFlat hb (mem_inter.mp hz).2 (mem_inter.mp hy).2)) (by rw [sz,K.four L hl])
  exact eq ▸ hl

def family (T : Finset (Finset P)) (fl : ∀ A ∈ T, K.Flat A)
    (cap : ∀ L ∈ K.lines, (T.filter fun A => L ⊆ A).card ≤ 2) : ArcFamily P where
  X := K.X
  lines := K.lines
  planes := T
  size := K.size
  inside := K.inside
  four := K.four
  join := K.join
  sub := fun A ha => (fl A ha).1
  thirteen := fun A ha => (fl A ha).2.1
  meets := fun _ hl A ha => K.flat_meets (fl A ha) hl
  pair := fun A ha B hb => K.flat_pair (fl A ha) (fl B hb)
  capacity := cap

theorem ten_subplanes (T : Finset (Finset P)) (fl : ∀ A ∈ T, K.Flat A)
    (cap : ∀ L ∈ K.lines, (T.filter fun A => L ⊆ A).card ≤ 2) : T.card ≤ 10 :=
  (K.family T fl cap).ten

/-- No line-capacity assumption. Eleven flats force three on a line. -/
theorem eleven_force_shared_line (T : Finset (Finset P)) (fl : ∀ A ∈ T, K.Flat A)
    (h : 11 ≤ T.card) : ∃ L ∈ K.lines, 3 ≤ (T.filter fun A => L ⊆ A).card := by
  by_contra bad
  have cap : ∀ L ∈ K.lines, (T.filter fun A => L ⊆ A).card ≤ 2 := by
    intro L hl
    by_contra e
    exact bad ⟨L,hl,by omega⟩
  have := K.ten_subplanes T fl cap
  omega

end Design

#print axioms ArcFamily.moments
#print axioms ArcFamily.covered
#print axioms ArcFamily.rigidity
#print axioms ArcFamily.ten
#print axioms ArcFamily.cap_size
#print axioms ArcFamily.cap_identity
#print axioms ArcFamily.steiner
#print axioms ArcFamily.one_single
#print axioms ArcFamily.line_labels
#print axioms ArcFamily.labels_injective
#print axioms ArcFamily.missing_labels
#print axioms Design.flat_meets
#print axioms Design.flat_pair
#print axioms Design.ten_subplanes
#print axioms Design.eleven_force_shared_line

end ProofAtlas500.Plane12
