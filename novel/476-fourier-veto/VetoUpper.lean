module

public import Flexible

@[expose] public section

namespace PrimeRota.Three

open Matrix Equiv Finset
local notation "J" => Fin 3

variable {K : Type*} [Field K]

/-- A second safe placement can always be chosen to disagree in all three cells. -/
theorem safe_partner (B : Mat K) (b : Perm J) (hb : (normals B b).det ≠ 0) :
    ∃ c : Perm J, (∀ i, b i ≠ c i) ∧ (normals B c).det ≠ 0 := by
  by_contra! bad
  have h1 := balanced B _ (bad ((Equiv.addRight (1 : J)).trans b)
    (fun i => b.injective.ne (show i ≠ i + 1 by simp)))
  have h2 := balanced B _ (bad ((Equiv.addRight (2 : J)).trans b)
    (fun i => b.injective.ne (show i ≠ i + 2 by simp)))
  simp at h1 h2
  apply hb
  simp [normals, det_fin_three]
  grind

def PermMenu (B : Mat K) (M : Finset (Perm J)) : Prop :=
  ∀ C : Mat K, C.det ≠ 0 → ∀ z : Perm J, ∃ b ∈ M, b ≠ z ∧ Works B C b

def CellMenu (B : Mat K) (M : Finset (Perm J)) : Prop :=
  ∀ C : Mat K, C.det ≠ 0 → ∀ i k : J, ∃ b ∈ M, b i ≠ k ∧ Works B C b

lemma safe_pair_menu (B : Mat K) (b : Perm J) (hb : (normals B b).det ≠ 0) :
    ∃ M : Finset (Perm J), M.card ≤ 2 ∧ PermMenu B M ∧ CellMenu B M := by
  classical
  obtain ⟨c, hd, hc⟩ := safe_partner B b hb
  have hne : b ≠ c := fun e => hd 0 (congrFun (congrArg (fun f : Perm J => (f : J → J)) e) 0)
  refine ⟨{b, c}, ?_, ?_, ?_⟩
  · simp [hne]
  · intro C hC z
    by_cases h : b = z
    · exact ⟨c, by simp, fun e => hne (h.trans e.symm), finish_safe B C c hc hC⟩
    · exact ⟨b, by simp, h, finish_safe B C b hb hC⟩
  · intro C hC i k
    by_cases h : b i = k
    · exact ⟨c, by simp, fun e => hd i (h.trans e.symm), finish_safe B C c hc hC⟩
    · exact ⟨b, by simp, h, finish_safe B C b hb hC⟩

/-- In the injective-cubing case two choices survive either type of one veto. -/
theorem cubic_veto_upper (h : Cubic K) (B : Mat K) (hB : B.det ≠ 0) :
    ∃ M : Finset (Perm J), M.card ≤ 2 ∧ PermMenu B M ∧ CellMenu B M := by
  obtain ⟨b, hb⟩ := safe h B hB
  exact safe_pair_menu B b hb

private theorem perm_survivors :
    ∀ z : Perm J, 3 < Fintype.card {b : Perm J // b ≠ 1 ∧ b ≠ z} := by
  decide

private theorem cell_survivors :
    ∀ i k : J, 3 < Fintype.card {b : Perm J // b i ≠ k} := by
  decide

/-- Without a cubing hypothesis the preselected menus need at most five and six slots. -/
theorem field_veto_upper (B : Mat K) (hB : B.det ≠ 0) :
    (∃ M : Finset (Perm J), M.card ≤ 5 ∧ PermMenu B M) ∧
    (∃ M : Finset (Perm J), M.card ≤ 6 ∧ CellMenu B M) := by
  by_cases h : ∃ b : Perm J, (normals B b).det ≠ 0
  · obtain ⟨b, hb⟩ := h
    obtain ⟨M, hM, hp, hc⟩ := safe_pair_menu B b hb
    exact ⟨⟨M, hM.trans (by decide), hp⟩, ⟨M, hM.trans (by decide), hc⟩⟩
  · have hs (b : Perm J) : (normals B b).det = 0 := (by by_contra hb; exact h ⟨b, hb⟩)
    constructor
    · refine ⟨(Finset.univ : Finset (Perm J)).erase 1, by decide, ?_⟩
      intro C hC z
      obtain ⟨b, ⟨hb, hz⟩, hw⟩ := four B C hB hC hs (fun b => b ≠ 1 ∧ b ≠ z)
        (perm_survivors z)
      exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, hz, hw⟩
    · refine ⟨Finset.univ, by decide, ?_⟩
      intro C hC i k
      obtain ⟨b, hb, hw⟩ := four B C hB hC hs (fun b => b i ≠ k) (cell_survivors i k)
      exact ⟨b, Finset.mem_univ _, hb, hw⟩

end PrimeRota.Three

#print axioms PrimeRota.Three.safe_partner
#print axioms PrimeRota.Three.cubic_veto_upper
#print axioms PrimeRota.Three.field_veto_upper
