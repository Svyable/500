import WindowSymmetryReplay

/-! # Fifteen single triples in the (4,4,7) band inventory
Near-full 4 by 4 left-middle grid, one hole, strict monotone right ranks.
All possible rank assignments are eliminated by signed exact equations;
the coefficients are checked, not obtained from a trusted rank oracle. -/
namespace Tyler650.Rank447
open Finset

def atRank (xs : List ℕ) (i : ℕ) : ℕ := (xs[i]?).getD 7

def fits (xs : List ℕ) (n k : ℕ) : Bool :=
  (List.range n).all fun i =>
    decide (atRank xs i≠7 → (i/4=n/4 ∨ i%4=n%4) → atRank xs i < k)


def suffixRow (h p : ℕ) : Finset ℕ :=
  (range 16).filter fun q => p < q ∧ q≠h ∧ p/4=q/4

def suffixCol (h p : ℕ) : Finset ℕ :=
  (range 16).filter fun q => p < q ∧ q≠h ∧ p%4=q%4

def suffixFits (h p k : ℕ) : Bool :=
  decide (k+(suffixRow h p).card < 7 ∧ k+(suffixCol h p).card < 7)

theorem suffix_bound (h p : ℕ) (f : ℕ→ℕ) (hp : p < 16) (hp' : p≠h)
    (rangeF : ∀ q < 16, q≠h → f q < 7)
    (mono : ∀ a b : ℕ, a < b → b < 16 → a≠h → b≠h →
      (a/4=b/4 ∨ a%4=b%4) → f a < f b) :
    f p+(suffixRow h p).card < 7 ∧ f p+(suffixCol h p).card < 7 := by
  have hf := rangeF p hp hp'
  have bound (A : Finset ℕ)
      (hA : ∀ q∈A, p < q ∧ q < 16 ∧ q≠h ∧ (p/4=q/4 ∨ p%4=q%4))
      (hSame : ∀ a∈A, ∀ b∈A, a/4=b/4 ∨ a%4=b%4) :
      f p+A.card < 7 := by
    have hsub : A.image f⊆Ioo (f p) 7 := by
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      obtain ⟨h1,h2,h3,h4⟩ := hA q hq
      exact mem_Ioo.mpr ⟨mono p q h1 h2 hp' h3 h4,rangeF q h2 h3⟩
    have hinj : Set.InjOn f A := by
      intro a ha b hb he
      have ha' := hA a (mem_coe.mp ha)
      have hb' := hA b (mem_coe.mp hb)
      by_contra! hn
      rcases lt_or_gt_of_ne hn with hab|hab
      · have h := mono a b hab hb'.2.1 ha'.2.2.1 hb'.2.2.1 (hSame a (mem_coe.mp ha) b (mem_coe.mp hb))
        omega
      · have h := mono b a hab ha'.2.1 hb'.2.2.1 ha'.2.2.1 (hSame b (mem_coe.mp hb) a (mem_coe.mp ha))
        omega
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj,Nat.card_Ioo] at hc
    omega
  constructor
  · apply bound
    · intro q hq
      obtain ⟨hq,h1,h2,h3⟩ := mem_filter.mp hq
      exact ⟨h1,mem_range.mp hq,h2,Or.inl h3⟩
    · intro a ha b hb
      exact Or.inl ((mem_filter.mp ha).2.2.2.symm.trans (mem_filter.mp hb).2.2.2)
  · apply bound
    · intro q hq
      obtain ⟨hq,h1,h2,h3⟩ := mem_filter.mp hq
      exact ⟨h1,mem_range.mp hq,h2,Or.inr h3⟩
    · intro a ha b hb
      exact Or.inr ((mem_filter.mp ha).2.2.2.symm.trans (mem_filter.mp hb).2.2.2)

def next (h n : ℕ) (xs : List ℕ) : List (List ℕ) :=
  if n=h then [xs++[7]]
  else ((List.range 7).filter (fun k => fits xs n k && suffixFits h n k)).map fun k => xs++[k]

def enumerate (h : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (enumerate h n).flatMap (next h n)

def allRanks : List (List ℕ) := (List.range 16).flatMap fun h => enumerate h 16

structure Cert where
  ranks : List ℕ
  mark : Bool
  i : ℕ
  j : ℕ
  scale : ℤ
  weights : List ℤ
  deriving DecidableEq

def certificates : List Cert := [
  ⟨[7,0,1,2,0,1,2,3,1,2,3,4,2,3,4,5],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,4,2,3,4,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,4,2,3,5,6],true,12,13,-1,[0,0,-1,1,0,0,0,0,1,0,0,-1,-1,0,1,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,4,2,4,5,6],true,0,1,-1,[0,0,0,-1,0,1,0,0,-1,0,0,1,1,-1,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,4,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,5,2,3,4,6],true,12,13,1,[0,0,-1,1,0,0,0,0,1,0,0,-1,-1,0,1,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,5,2,3,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,5,2,4,5,6],true,11,12,-1,[0,-1,0,1,1,0,0,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,3,5,3,4,5,6],true,0,1,1,[0,0,1,0,0,0,0,-1,-1,0,0,1,1,0,-1,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,4,5,2,3,5,6],true,11,12,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,4,5,2,4,5,6],true,11,12,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,2,4,5,3,4,5,6],true,0,1,1,[0,0,0,1,0,1,-1,-1,-1,0,1,0,1,-1,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,3,4,5,2,4,5,6],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,1,3,4,5,3,4,5,6],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,3,2,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,2,3,5,2,3,4,6],true,0,1,1,[0,1,1,-1,-1,-1,0,1,0,0,0,0,1,0,-1,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,2,3,5,2,3,5,6],true,11,12,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,2,3,5,2,4,5,6],true,11,12,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,2,3,5,3,4,5,6],true,0,1,1,[0,2,0,-1,-2,-1,1,1,1,0,-1,0,1,-1,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,2,4,5,2,3,5,6],true,11,12,1,[0,-1,0,1,1,0,0,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,2,4,5,2,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,2,4,5,3,4,5,6],true,10,11,-1,[0,1,0,-1,-1,0,0,1,0,0,0,0,1,-1,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,3,4,5,2,4,5,6],true,10,11,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,1,3,4,5,3,4,5,6],true,10,11,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,2,4,2,3,4,5,3,4,5,6],true,0,1,1,[0,1,1,-1,-1,-1,0,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,3,4,1,2,4,5,2,3,5,6],true,0,1,1,[0,2,-1,0,-2,0,1,0,1,-1,0,0,1,-1,0,0]⟩,
  ⟨[7,0,1,2,0,1,3,4,1,2,4,5,2,4,5,6],true,10,11,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,3,4,1,2,4,5,3,4,5,6],true,10,11,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,3,4,1,3,4,5,2,4,5,6],true,10,11,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,3,4,1,3,4,5,3,4,5,6],true,10,11,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,1,3,4,2,3,4,5,3,4,5,6],true,0,1,1,[0,1,1,-1,-1,-1,0,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,2,3,4,1,3,4,5,2,4,5,6],false,3,4,2,[0,-1,0,-1,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,0,2,3,4,1,3,4,5,3,4,5,6],true,0,1,1,[0,1,1,-1,-1,1,-2,1,-1,0,1,0,2,-2,0,0]⟩,
  ⟨[7,0,1,2,0,2,3,4,2,3,4,5,3,4,5,6],true,0,1,1,[0,2,0,-1,-2,-1,1,1,2,-1,-1,0,0,0,0,0]⟩,
  ⟨[7,0,1,2,1,2,3,4,2,3,4,5,3,4,5,6],false,6,8,-2,[0,0,0,0,0,1,1,0,-1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,2,3,5,2,3,4,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,2,3,5,2,3,5,6],true,0,1,1,[0,1,-1,1,-1,-1,1,0,2,0,-1,-1,-1,0,1,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,2,3,5,2,4,5,6],true,0,1,1,[0,0,0,1,0,-1,1,-1,1,0,-1,0,-1,1,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,2,3,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,2,4,5,2,3,5,6],true,0,1,-1,[0,0,0,-1,0,-1,1,1,1,0,-1,0,-1,1,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,2,4,5,2,4,5,6],true,10,11,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,2,4,5,3,4,5,6],true,10,11,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,3,4,5,2,4,5,6],true,10,11,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,1,3,4,5,3,4,5,6],true,10,11,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,2,4,2,3,4,5,3,4,5,6],true,0,1,-1,[0,0,0,-1,0,0,1,0,-1,0,0,1,1,0,-1,0]⟩,
  ⟨[7,0,1,3,0,1,3,4,1,2,4,5,2,3,5,6],true,0,1,1,[0,2,-1,0,-2,0,1,0,1,-1,0,0,1,-1,0,0]⟩,
  ⟨[7,0,1,3,0,1,3,4,1,2,4,5,2,4,5,6],true,10,11,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,3,4,1,2,4,5,3,4,5,6],true,10,11,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,3,4,1,3,4,5,2,4,5,6],true,10,11,-1,[0,-1,0,1,1,0,0,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[7,0,1,3,0,1,3,4,1,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,1,3,4,2,3,4,5,3,4,5,6],true,9,10,-1,[0,1,-1,0,-1,0,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,2,3,4,1,3,4,5,2,4,5,6],true,0,1,-1,[0,2,-1,-2,-2,-1,2,2,1,0,-1,0,1,-1,0,0]⟩,
  ⟨[7,0,1,3,0,2,3,4,1,3,4,5,3,4,5,6],true,9,10,1,[0,1,0,-1,-1,-1,1,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,0,2,3,4,2,3,4,5,3,4,5,6],true,9,10,-1,[0,1,-1,0,-1,0,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,0,1,3,1,2,3,4,2,3,4,5,3,4,5,6],true,0,1,1,[0,0,-1,2,1,1,-1,-2,-1,-1,2,0,0,0,0,0]⟩,
  ⟨[7,0,2,3,0,1,3,4,1,2,4,5,2,3,5,6],false,2,5,-2,[0,1,1,0,-1,-1,0,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,0,2,3,0,1,3,4,1,2,4,5,2,4,5,6],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,0,0,0,0,1,-1,0,0]⟩,
  ⟨[7,0,2,3,0,1,3,4,1,2,4,5,3,4,5,6],true,0,1,-1,[0,-1,-1,1,1,0,0,0,0,1,0,-1,-1,0,1,0]⟩,
  ⟨[7,0,2,3,0,1,3,4,1,3,4,5,2,4,5,6],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,0,0,0,0,1,-1,0,0]⟩,
  ⟨[7,0,2,3,0,1,3,4,1,3,4,5,3,4,5,6],true,9,10,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,2,3,0,1,3,4,2,3,4,5,3,4,5,6],true,9,10,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[7,0,2,3,0,2,3,4,1,3,4,5,2,4,5,6],true,0,1,1,[0,-1,1,1,1,0,-1,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[7,0,2,3,0,2,3,4,1,3,4,5,3,4,5,6],true,9,10,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,0,2,3,0,2,3,4,2,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[7,0,2,3,1,2,3,4,2,3,4,5,3,4,5,6],true,8,9,1,[0,1,-1,0,-1,0,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,1,2,3,0,2,3,4,1,3,4,5,2,4,5,6],false,1,4,2,[0,-1,-1,0,0,1,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[7,1,2,3,0,2,3,4,1,3,4,5,3,4,5,6],true,0,1,1,[0,1,1,-1,0,-1,-1,1,-1,1,0,0,1,-1,0,0]⟩,
  ⟨[7,1,2,3,0,2,3,4,2,3,4,5,3,4,5,6],true,8,9,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[7,1,2,3,1,2,3,4,2,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,7,1,2,1,2,3,4,2,3,4,5,3,4,5,6],false,6,8,2,[0,0,0,0,0,-1,-1,0,1,1,0,0,0,0,0,0]⟩,
  ⟨[0,7,1,3,1,2,3,4,2,3,4,5,3,4,5,6],true,0,1,-1,[0,0,1,-2,-1,-1,1,2,1,1,-2,0,0,0,0,0]⟩,
  ⟨[0,7,2,3,1,2,3,4,2,3,4,5,3,4,5,6],false,2,4,-2,[0,0,2,0,0,-1,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,7,2,1,2,3,4,2,3,4,5,3,4,5,6],true,0,1,-1,[0,-2,0,1,2,1,-1,-1,-2,1,1,0,0,0,0,0]⟩,
  ⟨[0,1,7,3,1,2,3,4,2,3,4,5,3,4,5,6],false,3,5,-2,[0,1,0,1,-1,-1,0,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,7,1,2,3,4,2,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,7,2,3,4,1,3,4,5,2,4,5,6],false,3,5,2,[0,0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,7,2,3,4,1,3,4,5,3,4,5,6],true,0,1,1,[0,1,1,-1,0,-1,-1,1,-1,1,0,0,1,-1,0,0]⟩,
  ⟨[0,1,2,3,7,2,3,4,2,3,4,5,3,4,5,6],false,3,5,2,[0,0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,7,3,4,2,3,4,5,3,4,5,6],false,2,4,2,[0,0,-1,-1,0,0,1,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,7,4,2,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,7,2,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,7,2,3,4,5,3,4,5,6],true,0,1,-1,[0,-1,1,-1,1,1,-1,0,-2,0,1,1,1,0,-1,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,7,3,4,5,2,4,5,6],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,0,0,0,0,1,-1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,7,3,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,7,4,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,7,5,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,7,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,4,7,3,4,5,6],true,0,1,1,[0,1,1,-1,-1,-1,0,1,0,0,0,0,1,0,-1,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,4,7,3,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,7,4,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,3,7,5,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,4,7,5,6],true,0,1,1,[0,0,1,0,0,0,0,-1,-1,0,0,1,1,0,-1,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,3,4,7,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,3,5,7,6],true,0,1,-1,[0,0,0,-1,0,1,0,0,-1,0,0,1,1,-1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,4,5,7,6],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,3,4,5,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,3,4,6,7],true,13,14,-1,[0,0,-1,1,0,0,0,0,1,0,0,-1,-1,0,1,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,3,5,6,7],true,0,1,-1,[0,0,0,-1,0,1,0,0,-1,0,0,1,1,-1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,5,4,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,6,3,4,5,7],true,13,14,1,[0,0,-1,1,0,0,0,0,1,0,0,-1,-1,0,1,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,6,3,4,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,6,3,5,6,7],true,12,13,-1,[0,-1,0,1,1,0,0,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,4,6,4,5,6,7],true,0,1,1,[0,0,1,0,0,0,0,-1,-1,0,0,1,1,0,-1,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,5,6,3,4,6,7],true,12,13,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,5,6,3,5,6,7],true,12,13,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,3,5,6,4,5,6,7],true,0,1,1,[0,0,0,1,0,1,-1,-1,-1,0,1,0,1,-1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,4,5,6,3,5,6,7],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,2,4,5,6,4,5,6,7],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,4,3,4,5,6,4,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,4,6,3,4,5,7],true,0,1,1,[0,1,1,-1,-1,-1,0,1,0,0,0,0,1,0,-1,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,4,6,3,4,6,7],true,12,13,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,4,6,3,5,6,7],true,12,13,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,4,6,4,5,6,7],true,0,1,1,[0,2,0,-1,-2,-1,1,1,1,0,-1,0,1,-1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,5,6,3,4,6,7],true,12,13,1,[0,-1,0,1,1,0,0,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,5,6,3,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,3,5,6,4,5,6,7],true,11,12,-1,[0,1,0,-1,-1,0,0,1,0,0,0,0,1,-1,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,4,5,6,3,5,6,7],true,11,12,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,2,4,5,6,4,5,6,7],true,11,12,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,3,5,3,4,5,6,4,5,6,7],true,0,1,1,[0,1,1,-1,-1,-1,0,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,4,5,2,3,5,6,3,4,6,7],true,0,1,1,[0,2,-1,0,-2,0,1,0,1,-1,0,0,1,-1,0,0]⟩,
  ⟨[0,1,2,3,1,2,4,5,2,3,5,6,3,5,6,7],true,11,12,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,4,5,2,3,5,6,4,5,6,7],true,11,12,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,4,5,2,4,5,6,3,5,6,7],true,11,12,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,4,5,2,4,5,6,4,5,6,7],true,11,12,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,2,4,5,3,4,5,6,4,5,6,7],true,0,1,1,[0,1,1,-1,-1,-1,0,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,3,4,5,2,4,5,6,3,5,6,7],false,3,4,2,[0,-1,0,-1,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,1,3,4,5,2,4,5,6,4,5,6,7],true,0,1,1,[0,1,1,-1,-1,1,-2,1,-1,0,1,0,2,-2,0,0]⟩,
  ⟨[0,1,2,3,1,3,4,5,3,4,5,6,4,5,6,7],true,0,1,1,[0,2,0,-1,-2,-1,1,1,2,-1,-1,0,0,0,0,0]⟩,
  ⟨[0,1,2,3,2,3,4,5,3,4,5,6,4,5,6,7],false,6,8,-2,[0,0,0,0,0,1,1,0,-1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,4,6,3,4,5,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,4,6,3,4,6,7],true,0,1,1,[0,1,-1,1,-1,-1,1,0,2,0,-1,-1,-1,0,1,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,4,6,3,5,6,7],true,0,1,1,[0,0,0,1,0,-1,1,-1,1,0,-1,0,-1,1,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,4,6,4,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,5,6,3,4,6,7],true,0,1,-1,[0,0,0,-1,0,-1,1,1,1,0,-1,0,-1,1,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,5,6,3,5,6,7],true,11,12,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,3,5,6,4,5,6,7],true,11,12,-1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,4,5,6,3,5,6,7],true,11,12,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,2,4,5,6,4,5,6,7],true,11,12,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,3,5,3,4,5,6,4,5,6,7],true,0,1,-1,[0,0,0,-1,0,0,1,0,-1,0,0,1,1,0,-1,0]⟩,
  ⟨[0,1,2,4,1,2,4,5,2,3,5,6,3,4,6,7],true,0,1,1,[0,2,-1,0,-2,0,1,0,1,-1,0,0,1,-1,0,0]⟩,
  ⟨[0,1,2,4,1,2,4,5,2,3,5,6,3,5,6,7],true,11,12,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,4,5,2,3,5,6,4,5,6,7],true,11,12,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,4,5,2,4,5,6,3,5,6,7],true,11,12,-1,[0,-1,0,1,1,0,0,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[0,1,2,4,1,2,4,5,2,4,5,6,4,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,2,4,5,3,4,5,6,4,5,6,7],true,10,11,-1,[0,1,-1,0,-1,0,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,3,4,5,2,4,5,6,3,5,6,7],true,0,1,-1,[0,2,-1,-2,-2,-1,2,2,1,0,-1,0,1,-1,0,0]⟩,
  ⟨[0,1,2,4,1,3,4,5,2,4,5,6,4,5,6,7],true,10,11,1,[0,1,0,-1,-1,-1,1,1,1,0,-1,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,1,3,4,5,3,4,5,6,4,5,6,7],true,10,11,-1,[0,1,-1,0,-1,0,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,1,2,4,2,3,4,5,3,4,5,6,4,5,6,7],true,0,1,1,[0,0,-1,2,1,1,-1,-2,-1,-1,2,0,0,0,0,0]⟩,
  ⟨[0,1,3,4,1,2,4,5,2,3,5,6,3,4,6,7],false,2,5,-2,[0,1,1,0,-1,-1,0,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,1,3,4,1,2,4,5,2,3,5,6,3,5,6,7],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,0,0,0,0,1,-1,0,0]⟩,
  ⟨[0,1,3,4,1,2,4,5,2,3,5,6,4,5,6,7],true,0,1,-1,[0,-1,-1,1,1,0,0,0,0,1,0,-1,-1,0,1,0]⟩,
  ⟨[0,1,3,4,1,2,4,5,2,4,5,6,3,5,6,7],true,0,1,-1,[0,1,-1,-1,-1,0,1,1,0,0,0,0,1,-1,0,0]⟩,
  ⟨[0,1,3,4,1,2,4,5,2,4,5,6,4,5,6,7],true,10,11,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,3,4,1,2,4,5,3,4,5,6,4,5,6,7],true,10,11,1,[0,-1,0,1,1,1,-1,-1,-1,0,1,0,0,0,0,0]⟩,
  ⟨[0,1,3,4,1,3,4,5,2,4,5,6,3,5,6,7],true,0,1,1,[0,-1,1,1,1,0,-1,-1,0,0,0,0,-1,1,0,0]⟩,
  ⟨[0,1,3,4,1,3,4,5,2,4,5,6,4,5,6,7],true,10,11,-1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,1,3,4,1,3,4,5,3,4,5,6,4,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[0,1,3,4,2,3,4,5,3,4,5,6,4,5,6,7],true,9,10,1,[0,1,-1,0,-1,0,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,2,3,4,1,3,4,5,2,4,5,6,3,5,6,7],false,1,4,2,[0,-1,-1,0,0,1,1,0,1,-1,0,0,0,0,0,0]⟩,
  ⟨[0,2,3,4,1,3,4,5,2,4,5,6,4,5,6,7],true,0,1,1,[0,1,1,-1,0,-1,-1,1,-1,1,0,0,1,-1,0,0]⟩,
  ⟨[0,2,3,4,1,3,4,5,3,4,5,6,4,5,6,7],true,9,10,1,[0,-1,1,0,1,0,-1,0,-1,1,0,0,0,0,0,0]⟩,
  ⟨[0,2,3,4,2,3,4,5,3,4,5,6,4,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩,
  ⟨[1,2,3,4,2,3,4,5,3,4,5,6,4,5,6,7],false,2,4,2,[0,-1,-1,0,1,1,0,0,0,0,0,0,0,0,0,0]⟩
]


def atom (i j : ℕ) : ℤ := if j=i then 1 else 0

def rowCoeff (xs : List ℕ) (p j : ℕ) : ℤ :=
  if atRank xs p=7 then 0
  else atom (p/4) j-2*atom (4+p%4) j+atom (8+atRank xs p) j

def targetCoeff (c : Cert) (z : ℕ) : ℤ :=
  if c.mark then atom c.i z-atom c.j z
  else atom (4+c.i%4) z-atom (c.i/4) z-
    atom (4+c.j%4) z+atom (c.j/4) z

def weight (c : Cert) (p : ℕ) : ℤ := (c.weights[p]?).getD 0

def Cert.Valid (c : Cert) : Prop :=
  c.scale≠0 ∧
  (if c.mark then c.i < 15 ∧ c.j < 15 ∧ c.i≠c.j
   else c.i < 16 ∧ c.j < 16 ∧ c.i≠c.j ∧ atRank c.ranks c.i≠7 ∧ atRank c.ranks c.j≠7) ∧
  ∀ z : Fin 15,
    (∑ p∈range 16, weight c p*rowCoeff c.ranks p z)=c.scale*targetCoeff c z

instance (c : Cert) : Decidable c.Valid := by
  unfold Cert.Valid
  infer_instance


def certsFor (h : ℕ) : List Cert := certificates.filter fun c => atRank c.ranks h=7

set_option maxHeartbeats 2000000 in
theorem table_coverage (h : Fin 16) : enumerate h.val 16=(certsFor h.val).map Cert.ranks := by
  fin_cases h <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem table_valid (h : Fin 16) : (certsFor h.val).all (fun c => decide c.Valid)=true := by
  fin_cases h <;> decide +kernel


theorem prefix_at (f : ℕ→ℕ) {i n : ℕ} (hi : i < n) :
    atRank ((List.range n).map f) i=f i := by
  simp [atRank,List.getElem?_map,List.getElem?_range hi]

theorem enumerate_complete (h : ℕ) (f : ℕ→ℕ)
    (hole : ∀ p < 16, p=h → f p=7)
    (rangeF : ∀ p < 16, p≠h → f p < 7)
    (mono : ∀ p q : ℕ, p < q → q < 16 → p≠h → q≠h →
      (p/4=q/4 ∨ p%4=q%4) → f p < f q) :
    ∀ n ≤ 16, (List.range n).map f∈enumerate h n := by
  intro n
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    intro hn
    rw [enumerate,List.range_succ,List.map_append,List.map_singleton]
    apply List.mem_flatMap.mpr
    refine ⟨(List.range n).map f,ih (by omega),?_⟩
    by_cases he : n=h
    · simp [next,he]
      exact hole h (by omega) rfl
    · simp only [next,if_neg he,List.mem_map,List.mem_filter,List.mem_range]
      refine ⟨f n,⟨rangeF n (by omega) he,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩,rfl⟩
      · unfold fits
        apply List.all_eq_true.mpr
        intro p hp
        have hp' := List.mem_range.mp hp
        rw [prefix_at f hp']
        exact decide_eq_true (fun h7 hm =>
          mono p n hp' (by omega) (by intro hh; exact h7 (hole p (by omega) hh)) he hm)
      · exact decide_eq_true (suffix_bound h n f (by omega) he rangeF mono)

/-- Each tested integer row identity yields the corresponding scalar
identity for arbitrary coordinates in any realization. -/
theorem atom_dot (x : ℕ→ℝ) {i : ℕ} (hi : i < 15) :
    (∑ j∈range 15, (atom i j:ℝ)*x j)=x i := by
  calc
    _ = (atom i i:ℝ)*x i := by
      apply sum_eq_single
      · intro j hj hne
        simp [atom,hne]
      · intro h
        exact (h (mem_range.mpr hi)).elim
    _ = x i := by simp [atom]

theorem row_dot (xs : List ℕ) (x : ℕ→ℝ) {p : ℕ} (hp : p < 16)
    (hr : atRank xs p < 7 ∨ atRank xs p=7)
    (hAP : atRank xs p≠7 → x (p/4)-2*x (4+p%4)+x (8+atRank xs p)=0) :
    (∑ j∈range 15, (rowCoeff xs p j:ℝ)*x j)=0 := by
  by_cases h : atRank xs p=7
  · simp [rowCoeff,h]
  · have hlt : atRank xs p < 7 := hr.resolve_right h
    simp only [rowCoeff,if_neg h,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
    rw [atom_dot x (by omega),atom_dot x (by omega),atom_dot x (by omega)]
    exact hAP h

theorem target_dot (c : Cert) (x : ℕ→ℝ) (hc : c.Valid) :
    (∑ j∈range 15, (targetCoeff c j:ℝ)*x j)=
      if c.mark then x c.i-x c.j
      else x (4+c.i%4)-x (c.i/4)-x (4+c.j%4)+x (c.j/4) := by
  by_cases h : c.mark=true
  · have hi := hc.2.1
    simp only [h,if_true] at hi
    simp only [targetCoeff,h,if_true,Int.cast_sub,sub_mul,sum_sub_distrib]
    rw [atom_dot x hi.1,atom_dot x hi.2.1]
  · have hi := hc.2.1
    simp [h] at hi
    simp [targetCoeff,h,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
    rw [atom_dot x (i:=4+c.i%4) (by omega),atom_dot x (i:=c.i/4) (by omega),
      atom_dot x (i:=4+c.j%4) (by omega),atom_dot x (i:=c.j/4) (by omega)]

theorem certificate_sound (c : Cert) (x : ℕ→ℝ) (hc : c.Valid)
    (hr : ∀ p < 16, atRank c.ranks p < 7 ∨ atRank c.ranks p=7)
    (hAP : ∀ p < 16, atRank c.ranks p≠7 →
      x (p/4)-2*x (4+p%4)+x (8+atRank c.ranks p)=0)
    (hMark : ∀ i < 15, ∀ j < 15, x i=x j → i=j)
    (hStep : ∀ p < 16, ∀ q < 16, atRank c.ranks p≠7 → atRank c.ranks q≠7 →
      x (4+p%4)-x (p/4)=x (4+q%4)-x (q/4) → p=q) : False := by
  have hzero : ∀ p∈range 16,
      (∑ z∈range 15, (rowCoeff c.ranks p z:ℝ)*x z)=0 := by
    intro p hp
    exact row_dot _ x (mem_range.mp hp) (hr p (mem_range.mp hp)) (hAP p (mem_range.mp hp))
  have heq (z : ℕ) (hz : z∈range 15) :
      (∑ p∈range 16, (weight c p:ℝ)*(rowCoeff c.ranks p z:ℝ))=
        (c.scale:ℝ)*(targetCoeff c z:ℝ) := by
    have h := congrArg (fun n : ℤ => (n:ℝ)) (hc.2.2 ⟨z,mem_range.mp hz⟩)
    push_cast at h
    exact h
  have hs : (c.scale:ℝ)*(∑ z∈range 15, (targetCoeff c z:ℝ)*x z)=0 := by
    calc
      _ = ∑ z∈range 15, ((c.scale:ℝ)*(targetCoeff c z:ℝ))*x z := by
        rw [mul_sum]
        apply sum_congr rfl
        intro z hz
        ring
      _ = ∑ z∈range 15, (∑ p∈range 16, (weight c p:ℝ)*(rowCoeff c.ranks p z:ℝ))*x z := by
        apply sum_congr rfl
        intro z hz
        rw [heq z hz]
      _ = ∑ p∈range 16, (weight c p:ℝ)*(∑ z∈range 15, (rowCoeff c.ranks p z:ℝ)*x z) := by
        simp only [sum_mul,mul_sum,mul_assoc]
        exact sum_comm
      _ = 0 := by
        apply sum_eq_zero
        intro p hp
        rw [hzero p hp,mul_zero]
  have hn : (c.scale:ℝ)≠0 := by exact_mod_cast hc.1
  have hz := (mul_eq_zero.mp hs).resolve_left hn
  rw [target_dot c x hc] at hz
  by_cases h : c.mark=true
  · have hh := hc.2.1
    simp only [h,if_true] at hh hz
    exact hh.2.2 (hMark c.i hh.1 c.j hh.2.1 (by linarith))
  · have hh := hc.2.1
    simp [h] at hh hz
    exact hh.2.2.1 (hStep c.i hh.1 c.j hh.2.1 hh.2.2.2.1 hh.2.2.2.2 (by linarith))

theorem rank_exclusion (h : ℕ) (hh : h < 16) (f : ℕ→ℕ) (x : ℕ→ℝ)
    (hole : ∀ p < 16, p=h → f p=7)
    (rangeF : ∀ p < 16, p≠h → f p < 7)
    (mono : ∀ p q : ℕ, p < q → q < 16 → p≠h → q≠h →
      (p/4=q/4 ∨ p%4=q%4) → f p < f q)
    (hAP : ∀ p < 16, p≠h → x (p/4)-2*x (4+p%4)+x (8+f p)=0)
    (hMark : ∀ i < 15, ∀ j < 15, x i=x j → i=j)
    (hStep : ∀ p < 16, ∀ q < 16, p≠h → q≠h →
      x (4+p%4)-x (p/4)=x (4+q%4)-x (q/4) → p=q) : False := by
  have hmem := enumerate_complete h f hole rangeF mono 16 le_rfl
  rw [table_coverage ⟨h,hh⟩] at hmem
  obtain ⟨c,hc,heq⟩ := List.mem_map.mp hmem
  have hcV : c.Valid := of_decide_eq_true (List.all_eq_true.mp (table_valid ⟨h,hh⟩) c hc)
  have hf (p : ℕ) (hp : p < 16) : atRank c.ranks p=f p := by rw [heq]; exact prefix_at f hp
  apply certificate_sound c x hcV
  · intro p hp
    rw [hf p hp]
    by_cases hp' : p=h
    · exact Or.inr (hole p hp hp')
    · exact Or.inl (rangeF p hp hp')
  · intro p hp hm
    rw [hf p hp] at hm ⊢
    exact hAP p hp (by intro he; exact hm (hole p hp he))
  · exact hMark
  · intro p hp q hq hp' hq'
    rw [hf p hp] at hp'
    rw [hf q hq] at hq'
    exact hStep p hp q hq (by intro he; exact hp' (hole p hp he)) (by intro he; exact hq' (hole q hq he))


/-- Transport an actual band inventory and fifteen distinct step labels
to the one-hole rank matrix. No bounded coordinate or phase premise. -/
theorem band_447_fifteen_single {L M R T : Finset ℝ}
    (hL : L.card=4) (hM : M.card=4) (hR : R.card=7) (hT : T.card=15)
    (hleft : ∀ a∈L, ∀ b∈M, a < b) (hright : ∀ b∈M, ∀ c∈R, b < c)
    (single : ∀ d∈T, ∃ b∈M, b-d∈L ∧ b+d∈R) : False := by
  classical
  let u := L.orderEmbOfFin hL
  let v := M.orderEmbOfFin hM
  let w := R.orderEmbOfFin hR
  let left (i : ℕ) : ℝ := if hi : i < 4 then u ⟨3-i,by omega⟩ else 0
  let mid (i : ℕ) : ℝ := if hi : i < 4 then v ⟨i,hi⟩ else 0
  let right (i : ℕ) : ℝ := if hi : i < 7 then w ⟨i,hi⟩ else 0
  have leftMem (i : ℕ) (hi : i < 4) : left i∈L := by
    simp only [left,dif_pos hi]
    exact L.orderEmbOfFin_mem hL _
  have midMem (i : ℕ) (hi : i < 4) : mid i∈M := by
    simp only [mid,dif_pos hi]
    exact M.orderEmbOfFin_mem hM _
  have rightMem (i : ℕ) (hi : i < 7) : right i∈R := by
    simp only [right,dif_pos hi]
    exact R.orderEmbOfFin_mem hR _
  have leftAnti (i j : ℕ) (hi : i < 4) (hj : j < 4) (hij : i < j) : left j < left i := by
    simp only [left,dif_pos hi,dif_pos hj]
    apply u.strictMono
    change 3-j < 3-i
    omega
  have midMono (i j : ℕ) (hi : i < 4) (hj : j < 4) (hij : i < j) : mid i < mid j := by
    simp only [mid,dif_pos hi,dif_pos hj]
    exact v.strictMono hij
  have rightMono (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i < j) : right i < right j := by
    simp only [right,dif_pos hi,dif_pos hj]
    exact w.strictMono hij
  have leftPre (a : ℝ) (ha : a∈L) : ∃ i < 4, left i=a := by
    rw [←image_orderEmbOfFin_univ L hL] at ha
    obtain ⟨i,_,he⟩ := mem_image.mp ha
    refine ⟨3-i.val,by omega,?_⟩
    simp only [left,dif_pos (show 3-i.val < 4 by omega)]
    have heq : (⟨3-(3-i.val),by omega⟩:Fin 4)=i := by
      apply Fin.ext
      change 3-(3-i.val)=i.val
      omega
    rw [heq]
    exact he
  have midPre (a : ℝ) (ha : a∈M) : ∃ i < 4, mid i=a := by
    rw [←image_orderEmbOfFin_univ M hM] at ha
    obtain ⟨i,_,he⟩ := mem_image.mp ha
    exact ⟨i.val,i.isLt,by simpa [mid,i.isLt] using he⟩
  have rightPre (a : ℝ) (ha : a∈R) : ∃ i < 7, right i=a := by
    rw [←image_orderEmbOfFin_univ R hR] at ha
    obtain ⟨i,_,he⟩ := mem_image.mp ha
    exact ⟨i.val,i.isLt,by simpa [right,i.isLt] using he⟩
  let b : ℝ→ℝ := fun d => if hd : d∈T then Classical.choose (single d hd) else 0
  have hb (d : ℝ) (hd : d∈T) : b d∈M ∧ b d-d∈L ∧ b d+d∈R := by
    simp only [b,dif_pos hd]
    exact Classical.choose_spec (single d hd)
  let il : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (leftPre (b d-d) (hb d hd).2.1) else 0
  let im : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (midPre (b d) (hb d hd).1) else 0
  let ir : ℝ→ℕ := fun d => if hd : d∈T then Classical.choose (rightPre (b d+d) (hb d hd).2.2) else 0
  have hil (d : ℝ) (hd : d∈T) : il d < 4 ∧ left (il d)=b d-d := by
    simp only [il,dif_pos hd]
    exact Classical.choose_spec (leftPre (b d-d) (hb d hd).2.1)
  have him (d : ℝ) (hd : d∈T) : im d < 4 ∧ mid (im d)=b d := by
    simp only [im,dif_pos hd]
    exact Classical.choose_spec (midPre (b d) (hb d hd).1)
  have hir (d : ℝ) (hd : d∈T) : ir d < 7 ∧ right (ir d)=b d+d := by
    simp only [ir,dif_pos hd]
    exact Classical.choose_spec (rightPre (b d+d) (hb d hd).2.2)
  let cell (d : ℝ) : ℕ := 4*il d+im d
  have cellBound (d : ℝ) (hd : d∈T) :
      cell d < 16 ∧ cell d/4=il d ∧ cell d%4=im d := by
    have h1 := (hil d hd).1
    have h2 := (him d hd).1
    dsimp [cell]
    omega
  have cellInj : Set.InjOn cell T := by
    intro d hd e he h
    have h1 := cellBound d (mem_coe.mp hd)
    have h2 := cellBound e (mem_coe.mp he)
    have hl : il d=il e := by omega
    have hm : im d=im e := by omega
    have hld := (hil d (mem_coe.mp hd)).2
    have hle := (hil e (mem_coe.mp he)).2
    have hmd := (him d (mem_coe.mp hd)).2
    have hme := (him e (mem_coe.mp he)).2
    rw [hl] at hld
    rw [hm] at hmd
    linarith
  let F := T.image cell
  have hFcard : F.card=15 := by
    dsimp [F]
    rw [card_image_of_injOn cellInj,hT]
  have hFsub : F⊆range 16 := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (cellBound d hd).1
  let H := range 16 \ F
  have hHcard : H.card=1 := by
    have h := card_sdiff_add_card_eq_card hFsub
    change H.card+F.card=(range 16).card at h
    rw [card_range,hFcard] at h
    omega
  obtain ⟨h,hh⟩ : H.Nonempty := card_pos.mp (by omega)
  have hhBound := mem_range.mp (mem_sdiff.mp hh).1
  have hhNo := (mem_sdiff.mp hh).2
  have present (p : ℕ) (hp : p < 16) (hne : p≠h) : p∈F := by
    by_contra! hn
    have hpH : p∈H := mem_sdiff.mpr ⟨mem_range.mpr hp,hn⟩
    exact hne (card_le_one.mp (by omega : H.card ≤ 1) p hpH h hh)
  let dAt : ℕ→ℝ := fun p => if hp : p∈F then Classical.choose (mem_image.mp hp) else 0
  have dSpec (p : ℕ) (hp : p∈F) : dAt p∈T ∧ cell (dAt p)=p := by
    simp only [dAt,dif_pos hp]
    exact Classical.choose_spec (mem_image.mp hp)
  let f : ℕ→ℕ := fun p => if p∈F then ir (dAt p) else 7
  have fSpec (p : ℕ) (hp : p∈F) : f p=ir (dAt p) := by simp [f,hp]
  have coord (p : ℕ) (hp : p∈F) :
      left (p/4)=b (dAt p)-dAt p ∧ mid (p%4)=b (dAt p) ∧
        right (f p)=b (dAt p)+dAt p := by
    have hs := dSpec p hp
    have hc := cellBound (dAt p) hs.1
    rw [hs.2] at hc
    rw [hc.2.1,hc.2.2,fSpec p hp]
    exact ⟨(hil _ hs.1).2,(him _ hs.1).2,(hir _ hs.1).2⟩
  have fBound (p : ℕ) (hp : p∈F) : f p < 7 := by
    rw [fSpec p hp]
    exact (hir _ (dSpec p hp).1).1
  let x : ℕ→ℝ := fun i => if i < 4 then left i else if i < 8 then mid (i-4) else right (i-8)
  have xL (i : ℕ) (hi : i < 4) : x i=left i := by simp [x,hi]
  have xM (i : ℕ) (hi : i < 4) : x (4+i)=mid i := by
    simp [x,show ¬(4+i < 4) by omega,show 4+i < 8 by omega]
  have xR (i : ℕ) (hi : i < 7) : x (8+i)=right i := by
    simp [x,show ¬(8+i < 4) by omega,show ¬(8+i < 8) by omega]
  have markInj (i : ℕ) (hi : i < 15) (j : ℕ) (hj : j < 15) (he : x i=x j) : i=j := by
    by_cases hiL : i < 4
    · by_cases hjL : j < 4
      · rw [xL i hiL,xL j hjL] at he
        by_contra! hh
        rcases lt_or_gt_of_ne hh with h|h
        · exact (ne_of_lt (leftAnti i j hiL hjL h)) he.symm
        · exact (ne_of_lt (leftAnti j i hjL hiL h)) he
      · by_cases hjM : j < 8
        · have h := hleft _ (leftMem i hiL) _ (midMem (j-4) (by omega))
          simp [x,hiL,hjL,hjM] at he
          linarith
        · have h1 := hleft _ (leftMem i hiL) _ (midMem 0 (by decide))
          have h2 := hright _ (midMem 0 (by decide)) _ (rightMem (j-8) (by omega))
          simp [x,hiL,hjL,hjM] at he
          linarith
    · by_cases hiM : i < 8
      · by_cases hjL : j < 4
        · have h := hleft _ (leftMem j hjL) _ (midMem (i-4) (by omega))
          simp [x,hiL,hiM,hjL] at he
          linarith
        · by_cases hjM : j < 8
          · simp [x,hiL,hiM,hjL,hjM] at he
            by_contra! hh
            rcases lt_or_gt_of_ne hh with h|h
            · have h' := midMono (i-4) (j-4) (by omega) (by omega) (by omega)
              linarith
            · have h' := midMono (j-4) (i-4) (by omega) (by omega) (by omega)
              linarith
          · have h := hright _ (midMem (i-4) (by omega)) _ (rightMem (j-8) (by omega))
            simp [x,hiL,hiM,hjL,hjM] at he
            linarith
      · by_cases hjL : j < 4
        · have h1 := hleft _ (leftMem j hjL) _ (midMem 0 (by decide))
          have h2 := hright _ (midMem 0 (by decide)) _ (rightMem (i-8) (by omega))
          simp [x,hiL,hiM,hjL] at he
          linarith
        · by_cases hjM : j < 8
          · have h := hright _ (midMem (j-4) (by omega)) _ (rightMem (i-8) (by omega))
            simp [x,hiL,hiM,hjL,hjM] at he
            linarith
          · simp [x,hiL,hiM,hjL,hjM] at he
            by_contra! hh
            rcases lt_or_gt_of_ne hh with h|h
            · have h' := rightMono (i-8) (j-8) (by omega) (by omega) (by omega)
              linarith
            · have h' := rightMono (j-8) (i-8) (by omega) (by omega) (by omega)
              linarith
  apply rank_exclusion h hhBound f x
  · intro p hp he
    subst p
    simp [f,hhNo]
  · intro p hp hne
    exact fBound p (present p hp hne)
  · intro p q hpq hq hp' hq' hsame
    have hp : p < 16 := by omega
    have hP := present p hp hp'
    have hQ := present q hq hq'
    have hcp := coord p hP
    have hcq := coord q hQ
    have hfp := fBound p hP
    have hfq := fBound q hQ
    have hrightlt : right (f p) < right (f q) := by
      rcases hsame with hrow|hcol
      · have hm := midMono (p%4) (q%4) (by omega) (by omega) (by omega)
        rw [hrow,hcq.1] at hcp
        linarith [hcp.1,hcp.2.1,hcp.2.2,hcq.2.1,hcq.2.2]
      · have hl := leftAnti (p/4) (q/4) (by omega) (by omega) (by omega)
        rw [hcol,hcq.2.1] at hcp
        linarith [hcp.1,hcp.2.1,hcp.2.2,hcq.1,hcq.2.2]
    by_contra! hn
    rcases lt_or_eq_of_le hn with ht|ht
    · exact (lt_asymm hrightlt (rightMono _ _ hfq hfp ht))
    · rw [ht] at hrightlt
      exact lt_irrefl _ hrightlt
  · intro p hp hne
    have hP := present p hp hne
    have hc := coord p hP
    rw [xL _ (by omega),xM _ (by omega),xR _ (fBound p hP)]
    linarith [hc.1,hc.2.1,hc.2.2]
  · exact markInj
  · intro p hp q hq hp' hq' he
    have hP := present p hp hp'
    have hQ := present q hq hq'
    have hcp := coord p hP
    have hcq := coord q hQ
    rw [xM (p%4) (by omega),xL (p/4) (by omega),xM (q%4) (by omega),xL (q/4) (by omega)] at he
    have hde : dAt p=dAt q := by linarith [hcp.1,hcp.2.1,hcq.1,hcq.2.1]
    have h1 := (dSpec p hP).2
    have h2 := (dSpec q hQ).2
    rw [hde] at h1
    exact h1.symm.trans h2

theorem actual_447_fifteen_single {x N : ℝ} {Pool T : Finset ℝ}
    (hL : (Pool.filter fun y => y ≤ x+N).card=4)
    (hM : (Pool.filter fun y => x+N < y ∧ y ≤ x+2*N).card=4)
    (hR : (Pool.filter fun y => x+2*N < y).card=7)
    (hT : T.card=15)
    (hSingle : ∀ d∈T, ∃ b∈Pool, x+N < b ∧ b ≤ x+2*N ∧
      b-d∈Pool ∧ b-d ≤ x+N ∧ b+d∈Pool ∧ x+2*N < b+d) : False := by
  apply band_447_fifteen_single hL hM hR hT
  · intro a ha b hb
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2.1
    linarith
  · intro b hb c hc
    have h1 := (mem_filter.mp hb).2.2
    have h2 := (mem_filter.mp hc).2
    linarith
  · intro d hd
    obtain ⟨b,hb,h1,h2,hl,hl',hr,hr'⟩ := hSingle d hd
    exact ⟨b,mem_filter.mpr ⟨hb,h1,h2⟩,mem_filter.mpr ⟨hl,hl'⟩,mem_filter.mpr ⟨hr,hr'⟩⟩

#print axioms table_coverage
#print axioms table_valid
#print axioms certificate_sound
#print axioms rank_exclusion
#print axioms band_447_fifteen_single
#print axioms actual_447_fifteen_single
end Tyler650.Rank447
