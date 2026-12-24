/- Erdős–Kleitman, five disjoint members on 5q+1 points, every q ≥ 3:
   the lower jaw (the three-marked-point family P_q) and the reduction of the
   whole value-plus-uniqueness statement to one explicit shifted neck. -/
import General
set_option maxHeartbeats 0
namespace K5AllM
open K21 K21.General
variable {q : Nat}

/-- The three-marked-point family on `5q+1` points: weight two on bits 0,1,2. -/
def Pq (q : Nat) : List Nat :=
  (List.range (2^(5*q+1))).filter (fun x => decide (q+1 ≤ score q 7 x))

theorem disj_or {a b c : Nat} (hb : Disj a b) (hc : Disj a c) : Disj a (b ||| c) := by
  unfold Disj at *
  rw [Nat.and_or_distrib_left, hb, hc]; rfl

theorem num_le (x : Nat) : num q x ≤ 5*q+1 := by
  unfold num
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem num_seven (hq : 1 ≤ q) : num q 7 = 3 := by
  have e : (7 : Nat) = (2^0 ||| 2^1) ||| 2^2 := by decide
  have d1 : Disj (2^0) (2^1) := by unfold Disj; decide
  have d2 : Disj (2^0 ||| 2^1) (2^2) := by unfold Disj; decide
  rw [e, K21.General.pc_or_of_disj d2, K21.General.pc_or_of_disj d1, bitpc (q:=q) (by omega),
    bitpc (q:=q) (by omega), bitpc (q:=q) (by omega)]

theorem score_le (hq : 1 ≤ q) (x : Nat) : score q 7 x ≤ 5*q+4 := by
  unfold score
  have h1 := num_le (q:=q) x
  have h2 := K21.General.pc_and_le q x 7
  rw [num_seven hq] at h2
  omega

theorem mem_Pq {x : Nat} : x ∈ Pq q ↔ Fits q x ∧ q+1 ≤ score q 7 x := by
  simp [Pq, List.mem_filter, List.mem_range]

/-- Lower jaw, every q: P_q has no five pairwise disjoint members. -/
theorem Pq_no5 (hq : 1 ≤ q) : No5 (Pq q) := by
  intro a b c d e ha hb hc hd he dab dac dad dae dbc dbd dbe dcd dce dde _ _ _ _ _ _ _ _ _ _
  have sa := (mem_Pq.mp ha).2
  have sb := (mem_Pq.mp hb).2
  have sc := (mem_Pq.mp hc).2
  have sd := (mem_Pq.mp hd).2
  have se := (mem_Pq.mp he).2
  have u1 : Disj d e := dde
  have u2 : Disj c (d ||| e) := disj_or dcd dce
  have u3 : Disj b (c ||| (d ||| e)) := disj_or dbc (disj_or dbd dbe)
  have u4 : Disj a (b ||| (c ||| (d ||| e))) :=
    disj_or dab (disj_or dac (disj_or dad dae))
  have tot := score_le (q:=q) hq (a ||| (b ||| (c ||| (d ||| e))))
  rw [Wadd 7 u4, Wadd 7 u3, Wadd 7 u2, Wadd 7 u1] at tot
  omega

theorem Pq_nodup : (Pq q).Nodup := nodup_filter_of_nodup List.nodup_range

theorem Pq_fits : ∀ x ∈ Pq q, Fits q x := fun _ h => (mem_Pq.mp h).1

theorem Pq_pattern (hq : 1 ≤ q) : Pattern q (Pq q) :=
  ⟨7, by
    show 7 < 2^(5*q+1)
    calc 7 < 2^3 := by decide
      _ ≤ 2^(5*q+1) := Nat.pow_le_pow_right (by decide) (by omega),
   num_seven hq, fun x vx => by rw [mem_Pq]; exact ⟨fun h => h.2, fun h => ⟨vx, h⟩⟩⟩

/-- The exact missing statement (the neck): every shifted, empty-free family on
`5q+1` points with no five pairwise disjoint members is at most `|P_q|`, and at
equality it is a three-marked-point family. Certified at q = 3, 4, 5 in
novel/kleitman-e16-5, kleitman-e21-5, kleitman-e26-5; open for q ≥ 6. -/
def ShiftedNeck (q : Nat) : Prop :=
  ∀ G : List Nat, G.Nodup → (∀ m ∈ G, Fits q m) → No5 G → Left q G → 0 ∉ G →
    G.length ≤ (Pq q).length ∧ (G.length = (Pq q).length → Pattern q G)

/-- Reduction, every q ≥ 3: the neck gives the exact value e(5q+1,5) = |P_q|
and uniqueness of the extremizers up to the choice of the three marks. -/
theorem value_and_unique_of_neck (hq : 3 ≤ q) (neck : ShiftedNeck q)
    (F : List Nat) (nd : F.Nodup) (lt : ∀ z ∈ F, Fits q z) (no : No5 F) :
    F.length ≤ (Pq q).length ∧ (F.length = (Pq q).length → Pattern q F) := by
  obtain ⟨G, gn, gl, go, gs, gz, ge, back⟩ := reduce hq F nd lt no
  obtain ⟨b, eq⟩ := neck G gn gl go gs gz
  exact ⟨ge ▸ b, fun h => back (eq (ge.trans h))⟩


/-- Converse: the full value-plus-uniqueness statement for `5q+1` implies the
neck, so the neck is exactly the open content of e(5q+1,5), nothing more. -/
theorem neck_of_value_and_unique
    (h : ∀ F : List Nat, F.Nodup → (∀ z ∈ F, Fits q z) → No5 F →
      F.length ≤ (Pq q).length ∧ (F.length = (Pq q).length → Pattern q F)) :
    ShiftedNeck q :=
  fun G gn gl go _ _ => h G gn gl go

/-- The exact wall as one equivalence, every q ≥ 3. -/
theorem value_and_unique_iff_neck (hq : 3 ≤ q) :
    (∀ F : List Nat, F.Nodup → (∀ z ∈ F, Fits q z) → No5 F →
      F.length ≤ (Pq q).length ∧ (F.length = (Pq q).length → Pattern q F)) ↔
    ShiftedNeck q :=
  ⟨neck_of_value_and_unique, fun neck F nd lt no => value_and_unique_of_neck hq neck F nd lt no⟩

#print axioms Pq_no5
#print axioms Pq_pattern
#print axioms value_and_unique_of_neck
#print axioms value_and_unique_iff_neck
end K5AllM
