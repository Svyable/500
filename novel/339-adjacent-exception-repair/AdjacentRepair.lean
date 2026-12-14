/- SPDX-License-Identifier: Apache-2.0
Atlas 339: exact local repair distance from the two-star for two adjacent exceptions.
The split masks represent 2 center vertices, 9 exceptional vertices and 14 common vertices.
The finite matching data is checked by the kernel; there is no imported solver assertion.
-/
import AdjacentData
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.List.Pairwise

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace AdjacentRepair

structure Edge where
  center : Nat
  exc : Nat
  tail : Nat
  deriving DecidableEq, Repr

def pc (n m : Nat) : Nat :=
  ((List.range n).filter (fun i => m.testBit i)).length

def Valid (e : Edge) : Prop :=
  e.center < 4 ∧ e.exc < 512 ∧ e.tail < 16384 ∧
  pc 2 e.center + pc 9 e.exc + pc 14 e.tail = 8

instance (e : Edge) : Decidable (Valid e) := by unfold Valid; infer_instance

def Star (e : Edge) : Prop := Valid e ∧ e.center ≠ 0
instance (e : Edge) : Decidable (Star e) := by unfold Star; infer_instance

def Disj (a b : Edge) : Prop :=
  (a.center &&& b.center) = 0 ∧ (a.exc &&& b.exc) = 0 ∧ (a.tail &&& b.tail) = 0
instance (a b : Edge) : Decidable (Disj a b) := by unfold Disj; infer_instance

def E : Edge := ⟨0,255,0⟩
def G : Edge := ⟨0,383,0⟩
def Outside (e : Edge) : Prop := e = E ∨ e = G
instance (e : Edge) : Decidable (Outside e) := by unfold Outside; infer_instance

def No3 (F : Edge → Prop) : Prop :=
  ∀ a b c, F a → F b → F c → Disj a b → Disj a c → Disj b c → False

def MissingAtLeast (F : Edge → Prop) (k : Nat) : Prop :=
  ∃ l : List Edge, l.Nodup ∧ l.length = k ∧ ∀ e ∈ l, Star e ∧ ¬ F e

structure Obligation where
  a : Edge
  b : Edge
  z : Edge

def Obligation.Good (o : Obligation) : Prop :=
  Star o.a ∧ Star o.b ∧ Outside o.z ∧ Disj o.a o.b ∧ Disj o.a o.z ∧ Disj o.b o.z
instance (o : Obligation) : Decidable o.Good := by unfold Obligation.Good; infer_instance

def decode : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n+1, w =>
    let a := w % 16384
    let b := (w / 16384) % 16384
    let t := (w / 268435456) % 2
    (a,b,t) :: decode n (w / 536870912)

def rows : List (Nat × Nat × Nat) :=
  chunks.flatMap (fun c => decode c.1 c.2)

def rowObligations (r : Nat × Nat × Nat) : List Obligation :=
  let t := if r.2.2 = 0 then 256 else 128
  let z := if r.2.2 = 0 then E else G
  [⟨⟨1,0,r.1⟩, ⟨2,t,r.2.1⟩, z⟩,
   ⟨⟨2,0,r.1⟩, ⟨1,t,r.2.1⟩, z⟩]

def obligations : List Obligation := rows.flatMap rowObligations

def endpoints : List Obligation → List Edge
  | [] => []
  | o::os => o.a :: o.b :: endpoints os

-- The key need not be injective globally. Distinct keys imply distinct edges.
def edgeKey (e : Edge) : Nat :=
  6 * e.tail + (if e.center = 1 then 0 else 3) +
    (if e.exc = 0 then 0 else if e.exc = 128 then 1 else 2)

def uniqueB : Nat → List Nat → Bool
  | _, [] => true
  | s, x::xs => decide (s.testBit x = false) && uniqueB (s ||| (1 <<< x)) xs

theorem uniqueB_sound (xs : List Nat) (s : Nat) (h : uniqueB s xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, s.testBit x = false := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [uniqueB, Bool.and_eq_true, decide_eq_true_eq] at h
    have hh := ih (s ||| (1 <<< x)) h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, hh.1⟩, ?_⟩
    · intro hx
      have hc := hh.2 x hx
      have hb : (1 <<< x : Nat).testBit x = true := by simp
      simp only [Nat.testBit_or, hb, Bool.or_true] at hc
      contradiction
    · intro y hy
      rcases List.mem_cons.mp hy with he | he
      · subst y; exact h.1
      · have hc := hh.2 y he
        cases hys : s.testBit y with
        | false => rfl
        | true => simp [hys] at hc

theorem nodup_of_map_nodup {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩

theorem obligation_count : obligations.length = 6864 := by decide

theorem certificate_good : ∀ o ∈ obligations, o.Good := by
  have h : obligations.all (fun o => decide o.Good) = true := by decide
  intro o ho
  exact of_decide_eq_true ((List.all_eq_true.mp h) o ho)

theorem certificate_unique : (endpoints obligations).Nodup := by
  have h : uniqueB 0 ((endpoints obligations).map edgeKey) = true := by decide
  exact nodup_of_map_nodup edgeKey _ (uniqueB_sound _ _ h).1

noncomputable def pick (F : Edge → Prop) (o : Obligation) : Edge := by
  classical
  exact if F o.a then o.b else o.a

theorem pick_eq (F : Edge → Prop) (o : Obligation) :
    pick F o = o.a ∨ pick F o = o.b := by
  classical
  by_cases h : F o.a <;> simp [pick, h]

theorem pick_star_missing (F : Edge → Prop) (o : Obligation)
    (hg : o.Good) (hE : F E) (hG : F G) (hn : No3 F) :
    Star (pick F o) ∧ ¬ F (pick F o) := by
  classical
  obtain ⟨ha,hb,hz,hab,haz,hbz⟩ := hg
  have hfz : F o.z := by
    rcases hz with he|he
    · rw [he]; exact hE
    · rw [he]; exact hG
  by_cases h : F o.a
  · have hnot : ¬ F o.b := fun hh => hn o.a o.b o.z h hh hfz hab haz hbz
    simp [pick, h, hb, hnot]
  · simp [pick, h, ha]

theorem pick_mem_endpoints (F : Edge → Prop) (os : List Obligation)
    {o : Obligation} (ho : o ∈ os) : pick F o ∈ endpoints os := by
  induction os with
  | nil => simp at ho
  | cons p ps ih =>
    rcases List.mem_cons.mp ho with he|he
    · subst p
      rcases pick_eq F o with h|h <;> simp [endpoints, h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih he))

theorem picks_nodup (F : Edge → Prop) (os : List Obligation)
    (hn : (endpoints os).Nodup) : (os.map (pick F)).Nodup := by
  induction os with
  | nil => simp
  | cons o os ih =>
    simp only [endpoints, List.nodup_cons] at hn
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2.2⟩
    intro h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    have hm : pick F o ∈ endpoints os := by
      rw [← he]
      exact pick_mem_endpoints F os hp
    rcases pick_eq F o with h|h
    · rw [h] at hm
      exact hn.1 (List.mem_cons_of_mem _ hm)
    · rw [h] at hm
      exact hn.2.1 hm

/-- Any no-three-matching family containing the two adjacent outside edges
must omit at least 6864 distinct members of the original two-star. -/
theorem adjacent_two_lower (F : Edge → Prop) (hn : No3 F) (hE : F E) (hG : F G) :
    MissingAtLeast F 6864 := by
  refine ⟨obligations.map (pick F), picks_nodup F obligations certificate_unique, ?_, ?_⟩
  · simpa using obligation_count
  · intro e he
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
    exact pick_star_missing F o (certificate_good o ho) hE hG hn

theorem disj_sym {a b : Edge} (h : Disj a b) : Disj b a := by
  exact ⟨by simpa only [Nat.and_comm] using h.1,
    by simpa only [Nat.and_comm] using h.2.1,
    by simpa only [Nat.and_comm] using h.2.2⟩

theorem center_cases {a : Edge} (h : Star a) :
    a.center = 1 ∨ a.center = 2 ∨ a.center = 3 := by
  have hh := h.1.1
  have hz := h.2
  omega

theorem both_blocks {a b : Edge} (ha : a.center = 3) (hb : Star b) :
    ¬ Disj a b := by
  intro h
  have h' := h.1
  rcases center_cases hb with hc|hc|hc <;> rw [ha,hc] at h' <;> contradiction

theorem three_star {a b c : Edge} (ha : Star a) (hb : Star b) (hc : Star c)
    (hab : Disj a b) (hac : Disj a c) (hbc : Disj b c) : False := by
  have h1 := hab.1
  have h2 := hac.1
  have h3 := hbc.1
  rcases center_cases ha with ea|ea|ea <;>
    rcases center_cases hb with eb|eb|eb <;>
    rcases center_cases hc with ec|ec|ec <;>
    simp [ea,eb,ec] at h1 h2 h3

theorem outside_conflict {a b : Edge} (ha : Outside a) (hb : Outside b) :
    ¬ Disj a b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

theorem avoid_E (a : Nat) (ha : a < 512) (h : (a &&& 255) = 0) :
    a = 0 ∨ a = 256 := by
  have ht : (List.range 512).all (fun x => decide ((x &&& 255) = 0 → x = 0 ∨ x = 256)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) a (List.mem_range.mpr ha)) h

theorem avoid_G (a : Nat) (ha : a < 512) (h : (a &&& 383) = 0) :
    a = 0 ∨ a = 128 := by
  have ht : (List.range 512).all (fun x => decide ((x &&& 383) = 0 → x = 0 ∨ x = 128)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) a (List.mem_range.mpr ha)) h

def Kept (e : Edge) : Prop :=
  Star e ∧ (e.center = 3 ∨ e.exc ≠ 0)

def sharpFamily (e : Edge) : Prop := Outside e ∨ Kept e

theorem kept_exc {a b : Edge} (ha : Kept a) (hb : Kept b) (hab : Disj a b) :
    a.exc ≠ 0 := by
  rcases ha.2 with hc|he
  · exact False.elim (both_blocks hc hb.1 hab)
  · exact he

theorem outside_two_kept {z a b : Edge} (hz : Outside z) (ha : Kept a) (hb : Kept b)
    (hza : Disj z a) (hzb : Disj z b) (hab : Disj a b) : False := by
  have ha0 := kept_exc ha hb hab
  have hb0 := kept_exc hb ha (disj_sym hab)
  have haB := ha.1.1.2.1
  have hbB := hb.1.1.2.1
  rcases hz with rfl|rfl
  · have ha' := avoid_E a.exc haB (by simpa [E, Nat.and_comm] using hza.2.1)
    have hb' := avoid_E b.exc hbB (by simpa [E, Nat.and_comm] using hzb.2.1)
    have ea : a.exc = 256 := by omega
    have eb : b.exc = 256 := by omega
    have h := hab.2.1
    rw [ea,eb] at h
    contradiction
  · have ha' := avoid_G a.exc haB (by simpa [G, Nat.and_comm] using hza.2.1)
    have hb' := avoid_G b.exc hbB (by simpa [G, Nat.and_comm] using hzb.2.1)
    have ea : a.exc = 128 := by omega
    have eb : b.exc = 128 := by omega
    have h := hab.2.1
    rw [ea,eb] at h
    contradiction

theorem sharp_no_three : No3 sharpFamily := by
  intro a b c ha hb hc hab hac hbc
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
  · exact outside_conflict ha hb hab
  · exact outside_conflict ha hb hab
  · exact outside_conflict ha hc hac
  · exact outside_two_kept ha hb hc hab hac hbc
  · exact outside_conflict hb hc hbc
  · exact outside_two_kept hb ha hc (disj_sym hab) hbc hac
  · exact outside_two_kept hc ha hb (disj_sym hac) (disj_sym hbc) hab
  · exact three_star ha.1 hb.1 hc.1 hab hac hbc

def commonTails : List Nat :=
  (List.range 16384).filter (fun u => decide (pc 14 u = 7))

def removed : List Edge :=
  (commonTails.map (fun u => ⟨1,0,u⟩)) ++ (commonTails.map (fun u => ⟨2,0,u⟩))

theorem commonTails_length : commonTails.length = 3432 := by decide

theorem removed_length : removed.length = 6864 := by
  simp [removed, commonTails_length]

theorem nodup_map_inj {α β : Type} (f : α → β) (xs : List α)
    (hf : ∀ a b, f a = f b → a = b) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn ⊢
    refine ⟨?_, ih hn.2⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    have hxy := hf y x he
    exact hn.1 (hxy ▸ hy)

theorem removed_nodup : removed.Nodup := by
  have h : commonTails.Nodup := List.Pairwise.filter _ List.nodup_range
  apply List.nodup_append.mpr
  refine ⟨nodup_map_inj _ _ (fun a b he => congrArg Edge.tail he) h,
    nodup_map_inj _ _ (fun a b he => congrArg Edge.tail he) h, ?_⟩
  intro a ha b hb he
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  have hh := congrArg Edge.center he
  contradiction

theorem removed_mem (e : Edge) :
    e ∈ removed ↔ (e.center = 1 ∨ e.center = 2) ∧ e.exc = 0 ∧
      e.tail < 16384 ∧ pc 14 e.tail = 7 := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have hu' := List.mem_filter.mp hu
      exact ⟨Or.inl rfl,rfl,List.mem_range.mp hu'.1,of_decide_eq_true hu'.2⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have hu' := List.mem_filter.mp hu
      exact ⟨Or.inr rfl,rfl,List.mem_range.mp hu'.1,of_decide_eq_true hu'.2⟩
  · rintro ⟨hc,he,ht,hp⟩
    have hu : e.tail ∈ commonTails := List.mem_filter.mpr
      ⟨List.mem_range.mpr ht, decide_eq_true hp⟩
    rcases hc with hc|hc
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨e.tail,hu,by cases e; simp_all⟩)))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨e.tail,hu,by cases e; simp_all⟩)))

theorem removed_exact (e : Edge) : e ∈ removed ↔ Star e ∧ ¬ sharpFamily e := by
  rw [removed_mem]
  constructor
  · rintro ⟨hc,he,ht,hp⟩
    have hcB : e.center < 4 := by omega
    have hc0 : e.center ≠ 0 := by omega
    have hpc : pc 2 e.center = 1 := by rcases hc with h|h <;> rw [h] <;> decide
    have hepc : pc 9 e.exc = 0 := by rw [he]; decide
    have hstar : Star e := ⟨⟨hcB,by omega,ht,by omega⟩,hc0⟩
    refine ⟨hstar, ?_⟩
    intro hh
    rcases hh with hh|hh
    · rcases hh with rfl|rfl <;> exact hc0 rfl
    · have := hh.2
      omega
  · rintro ⟨hs,hn⟩
    have he : e.exc = 0 := by
      by_contra h
      exact hn (Or.inr ⟨hs,Or.inr h⟩)
    have hc3 : e.center ≠ 3 := by
      intro h
      exact hn (Or.inr ⟨hs,Or.inl h⟩)
    have hc : e.center = 1 ∨ e.center = 2 := by
      have hh := center_cases hs
      omega
    have hpc : pc 2 e.center = 1 := by rcases hc with h|h <;> rw [h] <;> decide
    have hepc : pc 9 e.exc = 0 := by rw [he]; decide
    have hv := hs.1.2.2.2
    exact ⟨hc,he,hs.1.2.2.1,by omega⟩

/-- The lower bound is attained. The exact list of omitted star members
has length 6864, and the construction contains precisely the two prescribed
outside edges in addition to its retained star members. -/
theorem sharp_repair :
    No3 sharpFamily ∧ sharpFamily E ∧ sharpFamily G ∧
    removed.Nodup ∧ removed.length = 6864 ∧
    ∀ e, e ∈ removed ↔ Star e ∧ ¬ sharpFamily e :=
  ⟨sharp_no_three,Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),
    removed_nodup,removed_length,removed_exact⟩

#print axioms adjacent_two_lower
#print axioms sharp_repair
#print axioms certificate_good
#print axioms certificate_unique
#print axioms obligation_count
#print axioms uniqueB_sound
#print axioms removed_exact

end AdjacentRepair
