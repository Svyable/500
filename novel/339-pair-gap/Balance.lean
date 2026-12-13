module

public import Cut

@[expose] public section

namespace MatchingGap.Balance
open Finset
open scoped Classical

/-- Nonnegative integer weights at finitely many checkpoints. -/
structure Test where
  times : Finset ℕ
  w : ℕ → ℕ
  H : ℕ

def up (e : Edge) (t : ℕ) := 3 * height e t - t
def down (e : Edge) (t : ℕ) := t - 3 * height e t
def pos (B : Test) (e : Edge) := ∑ t ∈ B.times, B.w t * up e t
def neg (B : Test) (e : Edge) := ∑ t ∈ B.times, B.w t * down e t
def Good (B : Test) (e : Edge) := B.H ≤ pos B e ∧ 4 * neg B e < 5 * B.H

noncomputable def point (B : Test) (e : Edge) : ℚ := if Good B e then 2/3 else 0

variable {B : Test} {a b c d : Edge}

theorem mono (ha : Good B a) (h : RightOf a b) : Good B b := by
  constructor
  · refine ha.1.trans (sum_le_sum ?_)
    intro t _
    apply Nat.mul_le_mul_left
    unfold up
    have := h t
    omega
  · have hle : neg B b ≤ neg B a := by
      apply sum_le_sum
      intro t _
      apply Nat.mul_le_mul_left
      unfold down
      have := h t
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) ha.2

/-- If b has positive deviation use the first two fits. Otherwise use the third. -/
private theorem three (abc : Fit a b c) (abd : Fit a b d) (acd : Fit a c d) (t : ℕ) :
    2 * up b t + up a t + up c t + up d t ≤ 2 * down a t + down c t + down d t := by
  have := abc t
  have := abd t
  have := acd t
  unfold up down
  omega

/-- Three fitting triples with a common centre cannot all lie in the support. -/
theorem no_fan (ha : Good B a) (hb : Good B b) (hc : Good B c) (hd : Good B d)
    (abc : Fit a b c) (abd : Fit a b d) (acd : Fit a c d) : False := by
  have z := sum_le_sum (s := B.times) (fun t _ => Nat.mul_le_mul_left (B.w t) (three abc abd acd t))
  simp only [Nat.mul_add, mul_left_comm (B.w _) 2, sum_add_distrib, ← mul_sum] at z
  change 2 * pos B b + pos B a + pos B c + pos B d ≤ 2 * neg B a + neg B c + neg B d at z
  unfold Good at *
  omega

theorem no_pair (ha : Good B a) (hb : Good B b) (h : Fit a a b) : False := by
  have h' : Fit b a a := fun t => by have := h t; omega
  exact no_fan hb ha ha ha h' h' h'

private theorem prefix_union {s u : Edge} (h : Disjoint s u) (t : ℕ) :
    height (s ∪ u) t = height s t + height u t := by
  unfold height
  rw [union_inter_distrib_right, card_union_of_disjoint]
  exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left h)

private theorem fit_of_disjoint {u v w : Edge} (hu : RightOf a u) (hv : RightOf b v)
    (hw : RightOf c w) (uv : Disjoint u v) (uw : Disjoint u w) (vw : Disjoint v w) :
    Fit a b c := by
  intro t
  have z : height (u ∪ v ∪ w) t ≤ t :=
    (card_le_card inter_subset_right).trans (card_range t).le
  rw [prefix_union (disjoint_union_left.mpr ⟨uw, vw⟩), prefix_union uv] at z
  have := hu t
  have := hv t
  have := hw t
  omega

theorem feasible (B : Test) (r : ℕ) : Feasible r (point B) := by
  constructor
  · intro e
    unfold point
    split <;> decide +kernel
  · intro u v h
    unfold point
    split_ifs with hu hv
    · exact le_rfl
    · exact (hv (mono hu h)).elim
    all_goals decide +kernel
  · intro e h
    have z : Fit e e e := by
      intro t
      by_cases ht : 0 < t
      · have v : 3 * height e t ≤ t := of_decide_eq_true (tau_test h t t ht le_rfl)
        omega
      · have : t = 0 := by omega
        simp [this, height]
    have bad : ¬ Good B e := fun he => no_pair he he z
    simp [point,bad]
  · intro e f g _ _ _
    unfold point
    split_ifs <;> decide +kernel
  · intro e f u v hu hv uv uf vf
    have z : Fit e e f := fit_of_disjoint hu hv (fun _ => le_rfl) uv uf vf
    unfold point
    split_ifs with he hf
    · exact (no_pair he hf z).elim
    all_goals decide +kernel

/-- Cliques have at most three active edges regardless of their size. -/
theorem clique (B : Test) (S : Finset Edge)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → Fit a b c) :
    (∑ e ∈ S, point B e) ≤ 2 := by
  have bound : (S.filter (Good B)).card ≤ 3 := by
    apply Nat.le_of_not_lt
    intro big
    obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card.mp big
    simp only [mem_filter] at ha hb hc hd
    exact no_fan ha.2 hb.2 hc.2 hd.2 (h a ha.1 b hb.1 c hc.1 ab ac bc)
      (h a ha.1 b hb.1 d hd.1 ab ad bd) (h a ha.1 c hc.1 d hd.1 ac ad cd)
  unfold point
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have z : (((S.filter (Good B)).card : ℚ)) ≤ (3 : ℚ) := by exact_mod_cast bound
  exact (mul_le_mul_of_nonneg_right z (by decide +kernel : (0:ℚ) ≤ 2/3)).trans (by decide +kernel)

def Conflict (B : Test) (a b c : Edge) := Good B a ∧ Good B b ∧ Good B c ∧ Fit a b c

private theorem swap (h : Conflict B a b c) : Conflict B b a c :=
  ⟨h.2.1, h.1, h.2.2.1, fun t => by have := h.2.2.2 t; omega⟩

private theorem rot (h : Conflict B a b c) : Conflict B c a b :=
  ⟨h.2.2.1, h.1, h.2.1, fun t => by have := h.2.2.2 t; omega⟩

private theorem distinct (h : Conflict B a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl; exact no_pair h.1 h.2.2.1 h.2.2.2
  · rintro rfl; exact no_pair h.1 h.2.1 (rot h).2.2.2
  · rintro rfl; exact no_pair h.2.1 h.1 (rot (rot h)).2.2.2

/-- Take all left shifts of the active generators. -/
def hull (B : Test) (a b c e : Edge) : Prop :=
  ∃ u, (u = a ∨ u = b ∨ u = c) ∧ Good B u ∧ RightOf u e

theorem hull_free (n r : ℕ) (h : ¬ Conflict B a b c) : Family n r (hull B a b c) := by
  constructor
  · rintro e f ⟨u,hu,gu,ue⟩ _ _ ef
    exact ⟨u,hu,gu,fun t => (ue t).trans (ef t)⟩
  · rintro i j k ⟨u,hu,gu,ui⟩ ⟨v,hv,gv,vj⟩ ⟨w,hw,gw,wk⟩ ij ik jk
    have z : Conflict B u v w := ⟨gu,gv,gw,fit_of_disjoint ui vj wk ij ik jk⟩
    obtain ⟨uv,uw,vw⟩ := distinct z
    have z₁ := swap z
    have z₂ := rot z
    have z₃ := rot z₂
    have z₄ := swap z₂
    have z₅ := swap z₃
    grind

private theorem fan_free (abc : Conflict B a b c) (abd : Conflict B a b d)
    (acd : Conflict B a c d) : False :=
  no_fan abc.1 abc.2.1 abc.2.2.1 abd.2.2.1 abc.2.2.2 abd.2.2.2 acd.2.2.2

private theorem small_cut {A C D E U : ℕ}
    (ab : A+C ≤ U) (ac : A+D ≤ U) (ad : A+E ≤ U)
    (bc : C+D ≤ U) (bd : C+E ≤ U) (cd : D+E ≤ U)
    (abc : U < A+C+D → Conflict B a b c) (abd : U < A+C+E → Conflict B a b d)
    (acd : U < A+D+E → Conflict B a c d) (bcd : U < C+D+E → Conflict B b c d) :
    2*(A+C+D+E) ≤ 3*U := by
  by_contra! big
  by_cases h₁ : A+C+D ≤ U
  · exact fan_free (rot (abd (by omega))) (rot (acd (by omega))) (rot (bcd (by omega)))
  by_cases h₂ : A+C+E ≤ U
  · exact fan_free (rot (abc (by omega))) (swap (acd (by omega))) (swap (bcd (by omega)))
  by_cases h₃ : A+D+E ≤ U
  · exact fan_free (swap (abc (by omega))) (swap (abd (by omega))) (bcd (by omega))
  exact fan_free (abc (by omega)) (abd (by omega)) (acd (by omega))

noncomputable def paid (B : Test) (a : Edge) (m : ℕ) := if Good B a then m else 0

private theorem collect {F : Edge → Prop} {m : ℕ} (h : Good B a → F a) :
    paid B a m ≤ m * flag (F a) := by
  unfold paid flag
  split_ifs <;> first | omega | tauto

/-- Every valid nonnegative inequality on at most four coordinates.
The integer form clears the common denominator three. -/
theorem local_four (B : Test) (n r : ℕ) (a b c d : Edge) (i j k l U : ℕ)
    (valid : ∀ F, Family n r F →
      i * flag (F a) + j * flag (F b) + k * flag (F c) + l * flag (F d) ≤ U) :
    2 * (paid B a i + paid B b j + paid B c k + paid B d l) ≤ 3*U := by
  have test (u v w : Edge) (h : ¬ Conflict B u v w) :
      let F := hull B u v w
      i * flag (F a) + j * flag (F b) + k * flag (F c) + l * flag (F d) ≤ U :=
    valid _ (hull_free n r h)
  have grab (u v w e : Edge) (m : ℕ) (h : e = u ∨ e = v ∨ e = w) :
      paid B e m ≤ m * flag (hull B u v w e) :=
    collect fun he => ⟨e,h,he,fun _ => le_rfl⟩
  have two (u v : Edge) : ¬ Conflict B u u v := fun h => (distinct h).1 rfl
  apply small_cut (B := B) (a := a) (b := b) (c := c) (d := d)
  · have hh := two a b
    have z := test a a b hh
    dsimp only at z
    have := grab a a b a i (by simp)
    have := grab a a b b j (by simp)
    omega
  · have hh := two a c
    have z := test a a c hh
    dsimp only at z
    have := grab a a c a i (by simp)
    have := grab a a c c k (by simp)
    omega
  · have hh := two a d
    have z := test a a d hh
    dsimp only at z
    have := grab a a d a i (by simp)
    have := grab a a d d l (by simp)
    omega
  · have hh := two b c
    have z := test b b c hh
    dsimp only at z
    have := grab b b c b j (by simp)
    have := grab b b c c k (by simp)
    omega
  · have hh := two b d
    have z := test b b d hh
    dsimp only at z
    have := grab b b d b j (by simp)
    have := grab b b d d l (by simp)
    omega
  · have hh := two c d
    have z := test c c d hh
    dsimp only at z
    have := grab c c d c k (by simp)
    have := grab c c d d l (by simp)
    omega
  · intro over
    by_contra hh
    have z := test a b c hh
    dsimp only at z
    have := grab a b c a i (by simp)
    have := grab a b c b j (by simp)
    have := grab a b c c k (by simp)
    omega
  · intro over
    by_contra hh
    have z := test a b d hh
    dsimp only at z
    have := grab a b d a i (by simp)
    have := grab a b d b j (by simp)
    have := grab a b d d l (by simp)
    omega
  · intro over
    by_contra hh
    have z := test a c d hh
    dsimp only at z
    have := grab a c d a i (by simp)
    have := grab a c d c k (by simp)
    have := grab a c d d l (by simp)
    omega
  · intro over
    by_contra hh
    have z := test b c d hh
    dsimp only at z
    have := grab b c d b j (by simp)
    have := grab b c d c k (by simp)
    have := grab b c d d l (by simp)
    omega

theorem large_support {V : Edge} {r : ℕ}
    (h : 5 * V.card.choose r < 6 * (((V.powersetCard r).filter (Good B)).card)) :
    ((V.card.choose r : ℚ) * 5 / 9) < ∑ e ∈ V.powersetCard r, point B e := by
  unfold point
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have q : (5 : ℚ) * V.card.choose r < 6 * (((V.powersetCard r).filter (Good B)).card : ℚ) := by
    exact_mod_cast h
  rw [div_lt_iff₀ (by decide : (0:ℚ) < 9), mul_comm _ (5:ℚ),
    mul_assoc, show (2:ℚ)/3*9 = 6 by decide +kernel, mul_comm _ (6:ℚ)]
  exact q

/-- Energy at a target H, using the centre 10H/9. -/
def dev (H x : ℕ) : ℕ := (9*x - 10*H) + (10*H - 9*x)
def energy (B : Test) (e : Edge) : ℕ :=
  dev B.H (pos B e) * dev B.H (pos B e) + dev B.H (neg B e) * dev B.H (neg B e)

theorem concentration {S : Finset Edge}
    (h : 6 * (∑ e ∈ S, energy B e) < S.card * (B.H * B.H)) :
    5*S.card < 6*(S.filter (Good B)).card := by
  let bad := S.filter fun e => ¬ Good B e
  have loss : bad.card * (B.H * B.H) ≤ ∑ e ∈ S, energy B e := by
    calc
      _ = ∑ _ ∈ bad, (B.H * B.H) := by simp
      _ ≤ ∑ e ∈ bad, energy B e := by
        apply sum_le_sum
        intro e he
        have hn := (mem_filter.mp he).2
        unfold Good at hn
        unfold energy
        by_cases h₁ : B.H ≤ pos B e
        · have h₂ : B.H ≤ dev B.H (neg B e) := by unfold dev; omega
          exact le_trans (Nat.mul_le_mul h₂ h₂) (Nat.le_add_left _ _)
        · have h₂ : B.H ≤ dev B.H (pos B e) := by unfold dev; omega
          exact le_trans (Nat.mul_le_mul h₂ h₂) (Nat.le_add_right _ _)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have z := lt_of_le_of_lt (Nat.mul_le_mul_left 6 loss) h
  rw [← Nat.mul_assoc] at z
  have z' := Nat.lt_of_mul_lt_mul_right z
  have count : (S.filter (Good B)).card + bad.card = S.card :=
    card_filter_add_card_filter_not _
  omega

theorem star_bound (r : ℕ) :
    ((Nat.choose (3*r+1) r - Nat.choose (3*r-1) r : ℕ) : ℚ) ≤
      ((Nat.choose (3*r+1) r : ℚ)*5)/9 := by
  have h₁ : 2 * (3*r+1).choose r ≤ 3 * (3*r).choose r := by
    have z := Nat.choose_mul_succ_eq (3*r) r
    rw [show 3*r+1-r = 2*r+1 by omega] at z
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*r+1 by omega)
    rw [Nat.mul_assoc, ← z, Nat.mul_assoc 3, Nat.mul_left_comm 2, Nat.mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ : 2 * (3*r).choose r ≤ 3 * (3*r-1).choose r := by
    by_cases hr : r = 0
    · subst r; decide
    have z := Nat.choose_mul_succ_eq (3*r-1) r
    rw [show 3*r-1+1 = 3*r by omega, show 3*r-r = 2*r by omega,
      Nat.mul_left_comm, Nat.mul_left_comm _ 2] at z
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc 3, z]
  apply (le_div_iff₀ (by decide : (0:ℚ) < 9)).mpr
  exact_mod_cast (show ((3*r+1).choose r - (3*r-1).choose r)*9 ≤ (3*r+1).choose r*5 by omega)

theorem energy_gap {r : ℕ}
    (h : 6 * (∑ e ∈ (range (3*r+1)).powersetCard r, energy B e) <
      (3*r+1).choose r * (B.H * B.H)) :
    ((Nat.choose (3*r+1) r - Nat.choose (3*r-1) r : ℕ) : ℚ) <
      ∑ e ∈ (range (3*r+1)).powersetCard r, point B e := by
  have z := concentration (S := (range (3*r+1)).powersetCard r) (B := B)
    (by rw [card_powersetCard, card_range]; exact h)
  rw [card_powersetCard] at z
  have g := large_support (V := range (3*r+1)) (B := B) (r := r) z
  rw [card_range] at g
  exact lt_of_le_of_lt (star_bound r) g

end MatchingGap.Balance
