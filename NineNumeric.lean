module
public import NineRank
@[expose] public section
namespace NinePiles
open Finset

abbrev Terms := List (ℕ × ℕ)

def termMask (m : ℕ) : Mask := univ.filter (fun i => m.testBit i.val)
def termAt (t : Terms) (i : Fin t.length) : ℕ × ℕ := t.get i
def packetMask (t : Terms) (i : Fin t.length) : Mask := termMask (termAt t i).1
def packetCost (t : Terms) (i : Fin t.length) : ℤ := (termAt t i).2

def goodRank (t : Terms) : Prop :=
  (∀ j : Rank, scale * suffix j univ ≤ coverage (packetMask t) (packetCost t) j) ∧
  6 * cost (packetCost t) ≤ 17 * scale

instance (t : Terms) : Decidable (goodRank t) := by
  unfold goodRank
  infer_instance

theorem goodRank_sound (t : Terms) (ht : goodRank t)
    (p : Equiv.Perm Rank) (x : Rank → ℤ) (hx : ∀ i, 0 ≤ x i)
    (hw : Monotone (x ∘ p)) (S : ℤ) (cap : Piles.Cap (k := 3) x S)
    (hchain : ∀ i : Fin t.length, rankChain p (packetMask t i)) :
    6 * (∑ i, x i) ≤ 17 * S :=
  rankRatio p x hx hw S cap (packetMask t) (packetCost t)
    (fun i => by unfold packetCost; positivity) (fun i _ => hchain i) ht.1 ht.2

/-- The gap mask fixes all positive gaps (other than the unrestricted initial
gap). The loss is computed by the same suffix accounting as the soundness proof. -/
def active (g : ℕ) (j : Rank) : Prop := j = 0 ∨ g.testBit j.val = true
instance (g : ℕ) (j : Rank) : Decidable (active g j) := by unfold active; infer_instance
def floorGap (g : ℕ) (j : Rank) : ℤ := if j ≠ 0 ∧ active g j then 1 else 0
def loss (t : Terms) (g : ℕ) : ℤ :=
  ∑ j : Rank, (coverage (packetMask t) (packetCost t) j - scale * suffix j univ) * floorGap g j

def goodWeak (t : Terms) (g : ℕ) : Prop :=
  ∀ j : Rank, active g j → scale * suffix j univ ≤ coverage (packetMask t) (packetCost t) j
instance (t : Terms) (g : ℕ) : Decidable (goodWeak t g) := by unfold goodWeak; infer_instance

theorem goodWeak_sound (t : Terms) (g : ℕ) (ht : goodWeak t g)
    (d : Rank → ℤ) (S : ℤ)
    (hd : ∀ j, 0 ≤ d j)
    (hpos : ∀ j, j ≠ 0 → active g j → 1 ≤ d j)
    (hzero : ∀ j, ¬active g j → d j = 0)
    (hc : ∀ i : Fin t.length, weight d (packetMask t i) ≤ S) :
    scale * total d + loss t g ≤ cost (packetCost t) * S := by
  apply affine_dual d (packetMask t) (packetCost t) (floorGap g) S
  · intro i; unfold packetCost; positivity
  · intro i _; exact hc i
  · intro j
    unfold floorGap
    split_ifs with h
    · exact ⟨by decide,hpos j h.1 h.2⟩
    · exact ⟨le_refl _,hd j⟩
  · intro j
    by_cases h : active g j
    · exact Or.inl (ht j h)
    · exact Or.inr (hzero j h)

def targetB (i : Fin 15) : ℤ := if i.val < 9 then 8 else 7
def targetR (i : Fin 15) : ℤ := if i.val < 9 then i.val else i.val - 6
def remainderS (r : ℤ) : ℤ := if r = 0 then 0 else if r = 1 then 1 else if r ≤ 4 then 2 else 3
def badCap (i : Fin 15) : ℤ := 3 * targetB i + 2 + remainderS (targetR i)
def targetN (i : Fin 15) : ℤ := 9 * targetB i + targetR i

def checkCut (t : Terms) (g : ℕ) (i : Fin 15) : Prop :=
  (targetB i = 7 ∨ cost (packetCost t) ≤ 3 * scale) ∧
  cost (packetCost t) * badCap i - loss t g < scale * targetN i

instance (t : Terms) (g : ℕ) (i : Fin 15) : Decidable (checkCut t g i) := by unfold checkCut; infer_instance

def rankRowOK (t : Terms) (bits : ℕ) : Prop :=
  goodRank t ∧ ∀ i : Fin 15, bits.testBit (i.val+1) = true → checkCut t 0 i
instance (t : Terms) (bits : ℕ) : Decidable (rankRowOK t bits) := by unfold rankRowOK; infer_instance

def weakRowOK (t : Terms) (g bits : ℕ) : Prop :=
  goodWeak t g ∧ ∀ i : Fin 15, bits.testBit i.val = true → checkCut t g i
instance (t : Terms) (g bits : ℕ) : Decidable (weakRowOK t g bits) := by unfold weakRowOK; infer_instance

def negRowOK (m g bits : ℕ) : Prop :=
  ∀ i : Fin 15, bits.testBit i.val = true → badCap i < weight (floorGap g) (termMask m)
instance (m g bits : ℕ) : Decidable (negRowOK m g bits) := by unfold negRowOK; infer_instance

theorem negRow_sound (g m : ℕ) (d : Rank → ℤ) (S : ℤ) (i : Fin 15)
    (h : negRowOK m g (2^i.val)) (hi : (2^i.val : ℕ).testBit i.val = true)
    (hd : ∀ j, floorGap g j ≤ d j)
    (hcap : weight d (termMask m) ≤ S) (hbad : S ≤ badCap i) : False := by
  have ht := h i hi
  have hl : weight (floorGap g) (termMask m) ≤ weight d (termMask m) := by
    unfold weight
    apply sum_le_sum
    intro j _
    exact sum_le_sum (fun i _ => hd i)
  omega

#print axioms goodRank_sound
#print axioms goodWeak_sound
end NinePiles
