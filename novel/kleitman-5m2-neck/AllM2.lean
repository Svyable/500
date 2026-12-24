/- Erdős–Kleitman, five disjoint members on 5q+2 points, every q ≥ 3:
   the lower jaw (the two-marked-point family P2_q) and the reduction of the
   whole value-plus-uniqueness statement to one explicit shifted neck. -/
import General2
set_option maxHeartbeats 0
namespace K5AllM2
open K21 K22.General
variable {q : Nat}

/-- The two-marked-point family on `5q+2` points: weight two on bits 0,1. -/
def P2 (q : Nat) : List Nat :=
  (List.range (2^(5*q+2))).filter (fun x => decide (q+1 ≤ score q 3 x))

theorem disj_or {a b c : Nat} (hb : Disj a b) (hc : Disj a c) : Disj a (b ||| c) := by
  unfold Disj at *
  rw [Nat.and_or_distrib_left, hb, hc]; rfl

theorem num_le (x : Nat) : num q x ≤ 5*q+2 := by
  unfold num
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem num_three (hq : 1 ≤ q) : num q 3 = 2 := by
  have e : (3 : Nat) = 2^0 ||| 2^1 := by decide
  have d1 : Disj (2^0) (2^1) := by unfold Disj; decide
  rw [e, K22.General.pc_or_of_disj d1, bitpc (q:=q) (by omega), bitpc (q:=q) (by omega)]

theorem score_le (hq : 1 ≤ q) (x : Nat) : score q 3 x ≤ 5*q+4 := by
  unfold score
  have h1 := num_le (q:=q) x
  have h2 := K22.General.pc_and_le q x 3
  rw [num_three hq] at h2
  omega

theorem mem_P2 {x : Nat} : x ∈ P2 q ↔ Fits q x ∧ q+1 ≤ score q 3 x := by
  simp [P2, List.mem_filter, List.mem_range]

/-- Lower jaw, every q: P2_q has no five pairwise disjoint members. -/
theorem P2_no5 (hq : 1 ≤ q) : No5 (P2 q) := by
  intro a b c d e ha hb hc hd he dab dac dad dae dbc dbd dbe dcd dce dde _ _ _ _ _ _ _ _ _ _
  have sa := (mem_P2.mp ha).2
  have sb := (mem_P2.mp hb).2
  have sc := (mem_P2.mp hc).2
  have sd := (mem_P2.mp hd).2
  have se := (mem_P2.mp he).2
  have u1 : Disj d e := dde
  have u2 : Disj c (d ||| e) := disj_or dcd dce
  have u3 : Disj b (c ||| (d ||| e)) := disj_or dbc (disj_or dbd dbe)
  have u4 : Disj a (b ||| (c ||| (d ||| e))) :=
    disj_or dab (disj_or dac (disj_or dad dae))
  have tot := score_le (q:=q) hq (a ||| (b ||| (c ||| (d ||| e))))
  rw [Wadd 3 u4, Wadd 3 u3, Wadd 3 u2, Wadd 3 u1] at tot
  omega

theorem P2_nodup : (P2 q).Nodup := nodup_filter_of_nodup List.nodup_range

theorem P2_fits : ∀ x ∈ P2 q, Fits q x := fun _ h => (mem_P2.mp h).1

theorem P2_pattern (hq : 1 ≤ q) : Pattern q (P2 q) :=
  ⟨3, by
    show 3 < 2^(5*q+2)
    calc 3 < 2^2 := by decide
      _ ≤ 2^(5*q+2) := Nat.pow_le_pow_right (by decide) (by omega),
   num_three hq, fun x vx => by rw [mem_P2]; exact ⟨fun h => h.2, fun h => ⟨vx, h⟩⟩⟩

/-- The exact missing statement (the neck): every shifted, empty-free family on
`5q+2` points with no five pairwise disjoint members is at most `|P2_q|`, and at
equality it is a two-marked-point family. Open for every q ≥ 3. -/
def ShiftedNeck (q : Nat) : Prop :=
  ∀ G : List Nat, G.Nodup → (∀ m ∈ G, Fits q m) → No5 G → Left q G → 0 ∉ G →
    G.length ≤ (P2 q).length ∧ (G.length = (P2 q).length → Pattern q G)

/-- Reduction, every q ≥ 3: the neck gives the exact value e(5q+2,5) = |P2_q|
and uniqueness of the extremizers up to the choice of the two marks. -/
theorem value_and_unique_of_neck (hq : 3 ≤ q) (neck : ShiftedNeck q)
    (F : List Nat) (nd : F.Nodup) (lt : ∀ z ∈ F, Fits q z) (no : No5 F) :
    F.length ≤ (P2 q).length ∧ (F.length = (P2 q).length → Pattern q F) := by
  obtain ⟨G, gn, gl, go, gs, gz, ge, back⟩ := reduce hq F nd lt no
  obtain ⟨b, eq⟩ := neck G gn gl go gs gz
  exact ⟨ge ▸ b, fun h => back (eq (ge.trans h))⟩


/-- Converse: the full value-plus-uniqueness statement for `5q+2` implies the
neck, so the neck is exactly the open content of e(5q+2,5), nothing more. -/
theorem neck_of_value_and_unique
    (h : ∀ F : List Nat, F.Nodup → (∀ z ∈ F, Fits q z) → No5 F →
      F.length ≤ (P2 q).length ∧ (F.length = (P2 q).length → Pattern q F)) :
    ShiftedNeck q :=
  fun G gn gl go _ _ => h G gn gl go

/-- The exact wall as one equivalence, every q ≥ 3. -/
theorem value_and_unique_iff_neck (hq : 3 ≤ q) :
    (∀ F : List Nat, F.Nodup → (∀ z ∈ F, Fits q z) → No5 F →
      F.length ≤ (P2 q).length ∧ (F.length = (P2 q).length → Pattern q F)) ↔
    ShiftedNeck q :=
  ⟨neck_of_value_and_unique, fun neck F nd lt no => value_and_unique_of_neck hq neck F nd lt no⟩

#print axioms P2_no5
#print axioms P2_pattern
#print axioms value_and_unique_of_neck
#print axioms value_and_unique_iff_neck
end K5AllM2
