module

public import VetoLower
public import VetoUpper

@[expose] public section

namespace PrimeRota.Three

open Matrix Equiv Finset
local notation "J" => Fin 3

def decode (a : Fin 6) : Perm J :=
  ![1, swap 1 2, swap 0 1, Equiv.addRight 1,
    Equiv.addRight 2, swap 0 2] a

theorem decode_apply : ∀ (a : Fin 6) (i : J), decode a i = RotaVetoLeap.place a i := by
  decide

theorem decode_inj : ∀ a b : Fin 6, decode a = decode b → a = b := by
  decide

theorem decode_surj : ∀ b : Perm J, ∃ a : Fin 6, decode a = b := by
  decide

noncomputable def placement : Fin 6 ≃ Perm J :=
  Equiv.ofBijective decode ⟨fun _ _ h => decode_inj _ _ h, decode_surj⟩

lemma placement_apply (a : Fin 6) (i : J) : placement a i = RotaVetoLeap.place a i :=
  decode_apply a i

variable {K : Type*} [Field K]

lemma complete_iff (w : K) (C : Mat K) (a : Fin 6) :
    RotaVetoLeap.CanComplete w C a ↔
      Works (Matrix.of (RotaVetoLeap.fourier w)) C (placement a) := by
  have hd (i k : J) : (RotaVetoLeap.column w C a i k).det =
      cross (Matrix.of (RotaVetoLeap.fourier w)) C i (placement a i) k := by
    rw [placement_apply]
    fin_cases i <;> simp [RotaVetoLeap.column, Matrix.det_fin_three, cross, sub_eq_add_neg, add_comm]
  simp only [RotaVetoLeap.CanComplete, Works, hd]

theorem four_perm_lose (w : K) (h : w ^ 2 + w + 1 = 0) (hw : w ≠ 1)
    (M : Finset (Perm J)) (hM : M.card ≤ 4) :
    ¬ PermMenu (Matrix.of (RotaVetoLeap.fourier w)) M := by
  intro hgood
  let S := M.map placement.symm.toEmbedding
  have hs : S.card ≤ 4 := by simpa [S] using hM
  obtain ⟨C, hC, z, hbad⟩ := RotaVetoLeap.four_loses h hw S hs
  obtain ⟨b, hb, hne, hwork⟩ := hgood C hC (placement z)
  have hs' : placement.symm b ∈ S := Finset.mem_map.mpr ⟨b, hb, rfl⟩
  have hz : placement.symm b ≠ z := by
    intro e
    exact hne (by simpa using congrArg placement e)
  exact hbad (placement.symm b) hs' hz ((complete_iff w C _).mpr (by simpa using hwork))

theorem five_cell_lose (w : K) (h : w ^ 2 + w + 1 = 0) (hw : w ≠ 1)
    (M : Finset (Perm J)) (hM : M.card ≤ 5) :
    ¬ CellMenu (Matrix.of (RotaVetoLeap.fourier w)) M := by
  intro hgood
  let S := M.map placement.symm.toEmbedding
  have hs : S.card ≤ 5 := by simpa [S] using hM
  obtain ⟨C, hC, i, k, hbad⟩ := RotaVetoLeap.five_loses h hw S hs
  obtain ⟨b, hb, hne, hwork⟩ := hgood C hC i k
  have hs' : placement.symm b ∈ S := Finset.mem_map.mpr ⟨b, hb, rfl⟩
  have hz : RotaVetoLeap.place (placement.symm b) i ≠ k := by
    rw [← placement_apply, placement.apply_symm_apply]
    exact hne
  exact hbad (placement.symm b) hs' hz ((complete_iff w C _).mpr (by simpa using hwork))

def FieldPermVeto (K : Type*) [Field K] (m : ℕ) : Prop :=
  ∀ B : Mat K, B.det ≠ 0 → ∃ M : Finset (Perm J), M.card ≤ m ∧ PermMenu B M

def FieldCellVeto (K : Type*) [Field K] (m : ℕ) : Prop :=
  ∀ B : Mat K, B.det ≠ 0 → ∃ M : Finset (Perm J), M.card ≤ m ∧ CellMenu B M

lemma root_of_not_cubic (hc : ¬ Cubic K) :
    ∃ w : K, w ^ 2 + w + 1 = 0 ∧ w ≠ 1 := by
  unfold Cubic Function.Injective at hc
  push Not at hc
  obtain ⟨u, v, e, ne⟩ := hc
  have hv : v ≠ 0 := by
    intro h
    subst v
    simp at e
    exact ne e
  let w := u / v
  have w3 : w ^ 3 = 1 := by
    rw [show w = u / v from rfl, div_pow, e, div_self (pow_ne_zero _ hv)]
  have hn : w ≠ 1 := fun h => ne ((div_eq_one_iff_eq hv).mp h)
  have hprod : (w - 1) * (w ^ 2 + w + 1) = 0 := by linear_combination w3
  exact ⟨w, (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hn), hn⟩

/-- For a field with noninjective cubing, the exact veto thresholds are five and six. -/
theorem noncubic_exact_veto_thresholds (hc : ¬ Cubic K) :
    IsLeast {m | FieldPermVeto K m} 5 ∧ IsLeast {m | FieldCellVeto K m} 6 := by
  obtain ⟨w, hw, hn⟩ := root_of_not_cubic hc
  have hB := RotaVetoLeap.fourier_det_ne_zero hw hn
  constructor
  · refine ⟨fun B h => (field_veto_upper B h).1, ?_⟩
    intro m hm
    change FieldPermVeto K m at hm
    by_contra! h
    obtain ⟨M, hM, hgood⟩ := hm _ hB
    exact four_perm_lose w hw hn M (hM.trans (by omega)) hgood
  · refine ⟨fun B h => (field_veto_upper B h).2, ?_⟩
    intro m hm
    change FieldCellVeto K m at hm
    by_contra! h
    obtain ⟨M, hM, hgood⟩ := hm _ hB
    exact five_cell_lose w hw hn M (hM.trans (by omega)) hgood

lemma no_small_perm_menu (B : Mat K) (M : Finset (Perm J)) (hM : M.card ≤ 1) :
    ¬ PermMenu B M := by
  intro h
  obtain ⟨b, hb, -, -⟩ := h 1 (by simp) 1
  obtain ⟨c, hc, hcb, -⟩ := h 1 (by simp) b
  exact hcb (Finset.card_le_one.mp hM c hc b hb)

lemma no_small_cell_menu (B : Mat K) (M : Finset (Perm J)) (hM : M.card ≤ 1) :
    ¬ CellMenu B M := by
  intro h
  obtain ⟨b, hb, -, -⟩ := h 1 (by simp) 0 0
  obtain ⟨c, hc, hcb, -⟩ := h 1 (by simp) 0 (b 0)
  exact hcb (congrArg (fun d : Perm J => d 0) (Finset.card_le_one.mp hM c hc b hb))

/-- Injective cubing gives the same exact threshold two for either type of veto. -/
theorem cubic_exact_veto_thresholds (hc : Cubic K) :
    IsLeast {m | FieldPermVeto K m} 2 ∧ IsLeast {m | FieldCellVeto K m} 2 := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨M, hM, hP, -⟩ := cubic_veto_upper hc B hB
      exact ⟨M, hM, hP⟩
    · intro m hm
      change FieldPermVeto K m at hm
      by_contra! h
      obtain ⟨M, hM, hW⟩ := hm 1 (by simp)
      exact no_small_perm_menu 1 M (hM.trans (by omega)) hW
  · refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨M, hM, -, hP⟩ := cubic_veto_upper hc B hB
      exact ⟨M, hM, hP⟩
    · intro m hm
      change FieldCellVeto K m at hm
      by_contra! h
      obtain ⟨M, hM, hW⟩ := hm 1 (by simp)
      exact no_small_cell_menu 1 M (hM.trans (by omega)) hW

end PrimeRota.Three

#print axioms PrimeRota.Three.noncubic_exact_veto_thresholds

#print axioms PrimeRota.Three.cubic_exact_veto_thresholds
