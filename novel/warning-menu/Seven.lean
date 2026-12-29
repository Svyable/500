import Warning

/-! W4. Two blocks and a shared site. All 25 plans in either menu are distinct. -/
namespace Warning.Seven
abbrev Label := Fin 5 × Fin 5
abbrev Mode := Fin 4
abbrev Triple := Mode × Mode × Mode
abbrev Outage := Triple × Triple × Mode
abbrev Block := Fin 7 → Triple

def bad (i : Fin 7) : Triple :=
  match i.val with
  | 0 => (0,0,0)
  | 1 => (0,1,1)
  | 2 => (1,0,1)
  | 3 => (0,2,2)
  | 4 => (2,0,2)
  | 5 => (0,0,3)
  | _ => (0,3,1)

def good (i : Fin 7) : Triple :=
  match i.val with
  | 0 => (0,0,0)
  | 1 => (0,1,1)
  | 2 => (0,2,2)
  | 3 => (1,0,1)
  | 4 => (2,0,2)
  | 5 => (0,0,3)
  | _ => (0,3,1)

def up (i : Fin 5) : Fin 7 := ⟨i.val,by omega⟩

def pair (p : Label) : Fin 7 × Fin 7 :=
  if p.1.val < 3 ∨ p.2.val < 3 then (up p.1,up p.2)
  else if p.1 = 3 then (3, if p.2 = 3 then 5 else 6)
  else (if p.2 = 3 then 5 else 6, 3)

def gate (p : Label) : Mode :=
  if p.1.val < 3 ∧ p.2.val < 3 then 0 else 1

def labels := (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)
def word (m : Block) (p : Label) : Outage := (m (pair p).1, m (pair p).2, gate p)
def site (m : Block) (p : Label) (i : Fin 7) : Mode :=
  let w := word m p
  match i.val with
  | 0 => w.1.1
  | 1 => w.1.2.1
  | 2 => w.1.2.2
  | 3 => w.2.1.1
  | 4 => w.2.1.2.1
  | 5 => w.2.1.2.2
  | _ => w.2.2

def count (m : Block) (i : Fin 7) (a : Mode) :=
  labels.countP fun p => decide (site m p i = a)

def bit (x y : Mode) : Nat := if x = y then 1 else 0
def three (v x : Triple) :=
  bit v.1 x.1 + bit v.2.1 x.2.1 + bit v.2.2 x.2.2
def hits (m : Block) (x : Outage) (p : Label) :=
  three (m (pair p).1) x.1 + three (m (pair p).2) x.2.1 + bit (gate p) x.2.2
def hamming (m : Block) (p q : Label) := 7 - hits m (word m q) p

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem frequencies : ∀ i a, count bad i a = count good i a := by decide +kernel

private theorem same (p q : Fin 7) :
    three (bad p) (bad q) = three (good p) (good q) := by
  revert p q
  decide +kernel

theorem distances (p q : Label) : hamming bad p q = hamming good p q := by
  simp only [hamming,hits,word,same]

theorem distinct : Function.Injective (word bad) ∧ Function.Injective (word good) := by
  constructor <;> intro p q <;> rcases p with ⟨a,b⟩ <;> rcases q with ⟨c,d⟩ <;>
    revert a b c d <;> decide +kernel
private theorem upperSmall (x : Triple) :
    (∃ p : Fin 5, p.val < 3 ∧ three (good (up p)) x ≤ 1) ∧
    (∃ p : Fin 5, 3 ≤ p.val ∧ three (good (up p)) x ≤ 1 ∨ p.val < 3 ∧ three (good (up p)) x = 0) := by
  obtain ⟨a,b,c⟩ := x
  revert a b c
  decide +kernel

private theorem upperLarge (x : Triple) :
    ∃ p : Fin 5, p.val < 3 ∧ three (bad (up p)) x ≤ 2 := by
  obtain ⟨a,b,c⟩ := x
  revert a b c
  decide +kernel

private theorem highCeil (x : Triple) : ∃ p : Fin 5, 3 ≤ p.val ∧ three (bad (up p)) x ≤ 2 := by
  obtain ⟨a,b,c⟩ := x
  revert a b c
  decide +kernel

theorem goodCost : Sharp (hits good) 2 := by
  constructor
  · rintro ⟨x,y,z⟩
    obtain ⟨q,hq,ly⟩ := (upperSmall y).1
    by_cases hz : z = 0
    · obtain ⟨p,hp⟩ := (upperSmall x).2
      refine ⟨(p,q),?_⟩
      rcases hp with ⟨h,l⟩|⟨h,l⟩
      · simp [hits,pair,gate,hq,Nat.not_lt.mpr h,bit,hz]; omega
      · simp [hits,pair,gate,hq,h,l,bit,hz]; omega
    · obtain ⟨p,h,l⟩ := (upperSmall x).1
      refine ⟨(p,q),?_⟩
      simp [hits,pair,gate,hq,h,bit,Ne.symm hz]; omega
  · refine ⟨((0,2,2),(0,2,2),1),?_⟩
    rintro ⟨a,b⟩
    revert a b
    decide +kernel

theorem badCost : Sharp (hits bad) 4 := by
  constructor
  · rintro ⟨x,y,z⟩
    obtain ⟨q,hq,ly⟩ := upperLarge y
    by_cases hz : z = 0
    · obtain ⟨p,h,l⟩ := highCeil x
      refine ⟨(p,q),?_⟩
      simp [hits,pair,gate,hq,Nat.not_lt.mpr h,bit,hz]; omega
    · obtain ⟨p,h,l⟩ := upperLarge x
      refine ⟨(p,q),?_⟩
      simp [hits,pair,gate,hq,h,bit,Ne.symm hz]; omega
  · refine ⟨((0,0,1),(0,0,1),1),?_⟩
    rintro ⟨a,b⟩
    revert a b
    decide +kernel

theorem breakQuarter : ∃ a b : Nat, Sharp (hits bad) a ∧ Sharp (hits good) b ∧
    7 < 4*(a-b) ∧ (∀ i v, count bad i v = count good i v) ∧
    ∀ p q, hamming bad p q = hamming good p q :=
  ⟨4,2,badCost,goodCost,by decide,frequencies,distances⟩
end Warning.Seven
