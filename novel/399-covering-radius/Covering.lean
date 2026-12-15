import TrifferenceMoment

/-!
# Covering-radius obstruction for length-ten trifference

The eleven concrete cores are the eleven length-nine, size-27 codes
listed in Appendix A of Sascha Kurz, "Trifferent codes with small
lengths" (2023/2024), https://arxiv.org/abs/2310.13563.
Kurz says these are known examples, not an exhaustive classification.
This file defines the exact checked finite covering property and
proves its incompatibility with the certified 40-word moment identities.
-/

namespace Cover399

def core : Nat → List Nat
  | 0 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14886, 14926, 15020, 15863, 15900, 15985, 18295, 18326, 18417]
  | 1 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14886, 14926, 15020, 15865, 15896, 15987, 18293, 18330, 18415]
  | 2 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14886, 14927, 15019, 15862, 15900, 15986, 18296, 18325, 18417]
  | 3 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14886, 14927, 15019, 15866, 15895, 15987, 18292, 18330, 18416]
  | 4 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14886, 14930, 15016, 15865, 15897, 15986, 18293, 18325, 18420]
  | 5 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14887, 14927, 15018, 15861, 15901, 15986, 18296, 18324, 18418]
  | 6 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14887, 14927, 15018, 15866, 15894, 15988, 18291, 18331, 18416]
  | 7 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14887, 14930, 15015, 15864, 15898, 15986, 18293, 18324, 18421]
  | 8 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11230, 11315, 11352, 14890, 14930, 15012, 15864, 15895, 15989, 18290, 18327, 18421]
  | 9 => [0, 121, 242, 3164, 3282, 3394, 6325, 6437, 6555, 7821, 7915, 7955, 10256, 10347, 10378, 11241, 11281, 11375, 14875, 14960, 14997, 15863, 15900, 15985, 18295, 18326, 18417]
  | 10 => [0, 121, 242, 3164, 3282, 3394, 6363, 6457, 6497, 7783, 7895, 8013, 10276, 10307, 10398, 11241, 11281, 11375, 14875, 14960, 14997, 15863, 15900, 15985, 18275, 18366, 18397]
  | _ => []

/-- Number of equal base-three digits among the first k coordinates. -/
def hits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, w, h => (if w % 3 = h % 3 then 1 else 0) + hits k (w / 3) (h / 3)

/-- Certificate indices are packed least-significant first in base 32.
Each entry must refer to a real word and witness at least five agreements. -/
def checkPacked (C : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, h, p =>
    (decide (p % 32 < C.length) &&
      decide (5 ≤ hits 9 (C.getD (p % 32) 0) h)) &&
      checkPacked C k (h+1) (p / 32)

theorem packed_sound {C : List Nat} {k h p : Nat}
    (hc : checkPacked C k h p = true) {r : Nat} (hr : r < k) :
    ∃ w ∈ C, 5 ≤ hits 9 w (h+r) := by
  induction k generalizing h p r with
  | zero => omega
  | succ k ih =>
    simp only [checkPacked, Bool.and_eq_true, decide_eq_true_eq] at hc
    cases r with
    | zero =>
      have hi := hc.1.1
      have he : C.getD (p % 32) 0 = C[p % 32]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rfl
      have hm : C.getD (p % 32) 0 ∈ C := by
        rw [he]
        exact List.getElem_mem hi
      exact ⟨C.getD (p % 32) 0, hm, by simpa using hc.1.2⟩
    | succ r =>
      obtain ⟨w, hw, hhit⟩ := ih hc.2 (by omega : r < k)
      exact ⟨w, hw, by simpa only [Nat.add_assoc, Nat.add_comm 1 r] using hhit⟩

/-- The integer encoding has exactly 19683 possible nine-digit masks. -/
def Covers (C : List Nat) : Prop :=
  ∀ h : Nat, h < 19683 → ∃ w ∈ C, 5 ≤ hits 9 w h

/-- Concatenate 27 consecutive blocks of 729 checked witnesses. -/
theorem blocks_cover {C : List Nat}
    (hc : ∀ b : Nat, b < 27 → ∃ p : Nat, checkPacked C 729 (729*b) p = true) :
    Covers C := by
  intro h hh
  have hb : h / 729 < 27 := by omega
  have hr : h % 729 < 729 := Nat.mod_lt _ (by decide)
  obtain ⟨p,hp⟩ := hc (h / 729) hb
  obtain ⟨w,hw,hm⟩ := packed_sound hp hr
  have he : 729 * (h / 729) + h % 729 = h := by omega
  rw [he] at hm
  exact ⟨w,hw,hm⟩

/-- Actual ten-coordinate agreement count in the base-three encoding,
with the highest coordinate isolated from its nine-coordinate projection. -/
def heavyCount (w H : Nat) : Nat :=
  hits 9 (w % 19683) (H % 19683) +
    (if (w / 19683) % 3 = (H / 19683) % 3 then 1 else 0)

def counts (C : List Nat) (H : Nat) : List Int :=
  C.map fun w => (heavyCount w H : Int)

/-- Generic, unconditional transfer: any radius-four covering code
embedded in the projection forces at least five heavy agreements in
one original word. No classification of codes is assumed. -/
theorem cover_forces_five {C K : List Nat} {H : Nat}
    (hK : Covers K)
    (hproj : ∀ v ∈ K, ∃ w ∈ C, w % 19683 = v) :
    ∃ w ∈ C, 5 ≤ heavyCount w H := by
  obtain ⟨v,hv,hits5⟩ := hK (H % 19683) (Nat.mod_lt _ (by decide))
  obtain ⟨w,hw,he⟩ := hproj v hv
  refine ⟨w, hw, ?_⟩
  unfold heavyCount
  rw [he]
  omega

/-- Incompatibility with the exact double counts of the 40-word
rigidity argument. The two moment sums remain explicit premises. -/
theorem cover_moment_contra {C K : List Nat} {H : Nat}
    (hK : Covers K)
    (hproj : ∀ v ∈ K, ∃ w ∈ C, w % 19683 = v)
    (hlen : C.length = 40)
    (h1 : TrifferenceMoment.sumI (counts C H) = 140)
    (h2 : TrifferenceMoment.sumFact (counts C H) = 360) : False := by
  have hlen' : (counts C H).length = 40 := by simp [counts, hlen]
  have hm := (TrifferenceMoment.moment10 hlen' h1 h2).1
  obtain ⟨w,hw,hfive⟩ := cover_forces_five (H := H) hK hproj
  have hmemb : (heavyCount w H : Int) ∈ counts C H := by
    unfold counts
    exact List.mem_map.mpr ⟨w,hw,rfl⟩
  have h := hm _ hmemb
  omega


/-- Transport covering along a change of coordinates/symbols represented
by its forward map and the inverse map on masks. The agreement identity
is the precise condition required of the isometry. -/
theorem cover_transport {K L : List Nat} (hk : Covers K) (f g : Nat → Nat)
    (hf : ∀ w ∈ K, f w ∈ L) (hg : ∀ h < 19683, g h < 19683)
    (he : ∀ w ∈ K, ∀ h < 19683, hits 9 (f w) h = hits 9 w (g h)) :
    Covers L := by
  intro h hh
  obtain ⟨w,hw,hhit⟩ := hk (g h) (hg h hh)
  exact ⟨f w,hf w hw,by rw [he w hw h hh]; exact hhit⟩


/-- The balanced-lift lower witness (append coordinate nine).
The first 27 words project in order onto core 1; the two added
suffixes are 1220 and 2404. -/
def lift29 : List Nat :=
  [19683, 19804, 19925, 22847, 3282, 3394, 26008, 26120, 26238,
   7821, 7915, 7955, 29939, 30030, 10378, 30913, 30998, 31035,
   14886, 14926, 15020, 15865, 15896, 15987, 18293, 38013,
   38098, 40586, 41770]

theorem lift29_card : lift29.length = 29 ∧ lift29.Nodup ∧
    ∀ w ∈ lift29, w < 59049 := by decide

theorem lift29_core :
    (lift29.filter (fun w => w / 19683 != 2)).map (fun w => w % 19683) =
      core 1 := by decide

theorem lift29_split :
    (lift29.filter (fun w => w / 19683 == 0)).length = 13 ∧
    (lift29.filter (fun w => w / 19683 == 1)).length = 14 ∧
    (lift29.filter (fun w => w / 19683 == 2)).length = 2 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lift29_trifferent : TrifferenceMoment.checkCode lift29 = true := by
  decide +kernel

/-- Split masks for the attaining all-split lifts: bit `i` set means core
word `i` receives new symbol `0`, otherwise new symbol `1`.  Each mask
has popcount eight, so the profile is `(8, 19, 3)`, not balanced. -/
def lift30Mask : Nat → Nat
  | 10 => 5590
  | _ => 7755

/-- The three added suffixes, receiving new symbol `2`. -/
def lift30Suffixes : Nat → List Nat
  | 10 => [4734, 6318, 14454]
  | _ => [4622, 8014, 14343]

/-- The attaining 30-word lift of each known core.  The exhaustive
all-split upper bound (no fourth addition under any split) is the
computer-assisted replay in `all_split_replay.cpp`; this definition and
`lift30_all` kernel-check attainment for every core. -/
def lift30 (k : Nat) : List Nat :=
  ((core k).zipIdx.map fun p =>
    p.1 + (if (lift30Mask k >>> p.2) % 2 = 1 then 0 else 19683)) ++
    (lift30Suffixes k).map (· + 39366)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lift30_all (k : Nat) (hk : k < 11) :
    (lift30 k).length = 30 ∧ (lift30 k).Nodup ∧
    (∀ w ∈ lift30 k, w < 59049) ∧
    ((lift30 k).filter (fun w => w / 19683 == 0)).length = 8 ∧
    ((lift30 k).filter (fun w => w / 19683 == 1)).length = 19 ∧
    ((lift30 k).filter (fun w => w / 19683 == 2)).length = 3 ∧
    ((lift30 k).filter (fun w => w / 19683 != 2)).map (fun w => w % 19683) =
      core k ∧
    TrifferenceMoment.checkCode (lift30 k) = true := by
  have he : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

end Cover399

#print axioms Cover399.packed_sound
#print axioms Cover399.blocks_cover
#print axioms Cover399.cover_forces_five
#print axioms Cover399.cover_moment_contra
#print axioms Cover399.cover_transport

#print axioms Cover399.lift29_card
#print axioms Cover399.lift29_core
#print axioms Cover399.lift29_split
#print axioms Cover399.lift29_trifferent
#print axioms Cover399.lift30_all
