/- Copyright (c) 2026 Svyable. Released under Apache-2.0. -/
import CertDefs
import Outside

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KleitmanE165Cert

/-- Same P and No5 as the existing exact-value certificate, not a new model. -/
theorem outside_cost (F : List Nat) (b : Nat) (hb : b ∈ F)
    (hlt : b < 65536) (hout : b ∉ P) (hno : No5 F) :
    47 ≤ (P.filter (fun m => decide (m ∉ F))).length ∧
    (0 < pc (b &&& 7) → 67 ≤ (P.filter (fun m => decide (m ∉ F))).length) := by
  have hw : wt b < 4 := by
    by_cases h : 4 ≤ wt b
    · exact False.elim (hout (by simp [P,hlt,h]))
    · omega
  have h := KleitmanLocalStability.outside_cost F b hb hlt hw hno
  refine ⟨h.1,?_⟩
  intro hpc
  apply h.2
  rw [← KleitmanLocalStability.pc_heavy]
  exact hpc

def missing (F : List Nat) := P.filter (fun m => decide (m ∉ F))
def extra (F : List Nat) := F.filter (fun m => decide (m ∉ P))

theorem inter_length (F : List Nat) (hnd : F.Nodup) :
    (P.filter (fun m => decide (m ∈ F))).length =
      (F.filter (fun m => decide (m ∈ P))).length := by
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist P_nodup)
    intro m hm
    simp only [List.mem_filter,decide_eq_true_eq] at hm ⊢
    exact ⟨hm.2,hm.1⟩
  · apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist hnd)
    intro m hm
    simp only [List.mem_filter,decide_eq_true_eq] at hm ⊢
    exact ⟨hm.2,hm.1⟩

theorem equal_size_diff (F : List Nat) (hnd : F.Nodup) (h : F.length = P.length) :
    (missing F).length = (extra F).length := by
  have h1 := (List.filter_append_perm (fun m => decide (m ∈ F)) P).length_eq
  have h2 := (List.filter_append_perm (fun m => decide (m ∈ P)) F).length_eq
  simp only [List.length_append] at h1 h2
  have e1 : P.filter (fun x => !decide (x ∈ F)) = missing F := by
    unfold missing
    apply List.filter_congr
    intro m _
    by_cases hh : m ∈ F <;> simp [hh]
  have e2 : F.filter (fun x => !decide (x ∈ P)) = extra F := by
    unfold extra
    apply List.filter_congr
    intro m _
    by_cases hh : m ∈ P <;> simp [hh]
  rw [e1] at h1
  rw [e2] at h2
  have h3 := inter_length F hnd
  omega

/-- Any distinct extremizer has symmetric-difference distance at least 94
from the three-heavy-point construction; 134 if it inserts a heavy member. -/
theorem extremizer_distance (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 65536) (hno : No5 F) (hs : F.length = 65116)
    (b : Nat) (hb : b ∈ F) (hout : b ∉ P) :
    94 ≤ (missing F).length + (extra F).length ∧
      (0 < pc (b &&& 7) → 134 ≤ (missing F).length + (extra F).length) := by
  have heq := equal_size_diff F hnd (hs.trans P_length.symm)
  have h := outside_cost F b hb (hlt b hb) hout hno
  change 47 ≤ (missing F).length ∧ (0 < pc (b &&& 7) → 67 ≤ (missing F).length) at h
  exact ⟨by omega,fun hh => by have := h.2 hh; omega⟩

#print axioms outside_cost
#print axioms extremizer_distance
end KleitmanE165Cert

