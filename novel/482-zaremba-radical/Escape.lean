module

public import Residues
public import Solution

@[expose] public section

/-!
# Asymmetric folds beyond every finite menu

The positive construction and the obstruction have different quantifiers.
We can iterate the multiplier three and then extract any of six odd
multipliers. Reusing the same scaling after a larger extraction forces a
small signed residue, contradicting the digit bound.
-/

namespace ProofAtlas500.Asymmetric
open ProofAtlas500.Zaremba ZarembaConjecture ProofAtlas500.Publication

set_option maxHeartbeats 1500000

/-- The pure denominators in the simultaneous replacement. -/
def tower (q : ℕ) : ℕ → ℕ
  | 0 => q
  | i+1 => 3*(tower q i)^2

theorem Linked.iterate {q : ℕ} (h : Linked q) (i : ℕ) : Linked (tower q i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.advance

theorem tower_formula (q i : ℕ) : 3*tower q i = (3*q)^(2^i) := by
  induction i with
  | zero => simp [tower]
  | succ i ih =>
    rw [tower,pow_succ 2 i,pow_mul,← ih]
    ring

private theorem grows {q : ℕ} (hq : 2 ≤ q) (i : ℕ) : q ≤ tower q i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [tower]
    have pos : 0 < tower q i := by omega
    exact ih.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))

/-- A linked triple supplies the same digit bound at all six extractions
of every subsequent level, in the minimax formulation. -/
theorem Linked.all_levels {q : ℕ} (h : Linked q) (hq : 2 ≤ q) (i p : ℕ)
    (lo : 3 ≤ p) (hi : p ≤ 13) (odd : p % 2 = 1) :
    minmaxPartialQuotient (p*(tower q i)^2) ≤ 5 := by
  have ht := hq.trans (grows hq i)
  have large : 2 ≤ p*(tower q i)^2 := by
    exact ht.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  apply (match_bound large).mpr
  have hb := (h.iterate i).extract (p/2) (by omega) (by omega)
  rwa [show 2*(p/2)+1=p by omega] at hb

/-- For each fixed menu and each multiplier at least seven there is a
uniform cutoff beyond which none of the menu's symmetric templates hits. -/
theorem cutoff (p : ℕ) (hp : 7 ≤ p) (M : Finset (ℕ × List ℕ)) :
    ∃ L : ℕ, ∀ q ≥ L, ¬ ∃ t ∈ M, Valid 5 t.2 ∧ Hits p t.1 t.2 q := by
  let S : Set ℕ := {q | ∃ t ∈ M, Valid 5 t.2 ∧ Hits p t.1 t.2 q}
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨T,hT,eq⟩ := Set.Infinite.exists_subset_card_eq inf (2*M.card+1)
    have le := menu_capacity hp M T (fun _ h => hT h)
    omega
  obtain ⟨n,hn⟩ := fin.bddAbove
  exact ⟨n+1,fun _ h hit => Nat.not_lt_of_ge (hn (show _ ∈ S from hit)) h⟩

/-- An arbitrary odd residue class contains arbitrarily large initial
denominators. All six extractions work at every level. Each
symmetric template on the given finite menu fails for the large multipliers. -/
theorem escape (M : Finset (ℕ × List ℕ)) (m N r : ℕ) (hm : 0 < m) (hr : r % 2 = 1) :
    ∃ q : ℕ, N ≤ q ∧ 2 ≤ q ∧ q % m = r % m ∧ Linked q ∧
      ∀ i p : ℕ, 3 ≤ p → p ≤ 13 → p % 2 = 1 →
        minmaxPartialQuotient (p*(tower q i)^2) ≤ 5 ∧
        (7 ≤ p → ¬ ∃ t ∈ M, Valid 5 t.2 ∧ Hits p t.1 t.2 (tower q i)) := by
  obtain ⟨a,ha⟩ := cutoff 7 (by decide) M
  obtain ⟨b,hb⟩ := cutoff 9 (by decide) M
  obtain ⟨c,hc⟩ := cutoff 11 (by decide) M
  obtain ⟨d,hd⟩ := cutoff 13 (by decide) M
  obtain ⟨q,hq,e,h⟩ := linked_residue m (N+2+a+b+c+d) r hm hr
  have large : 2 ≤ q := by omega
  refine ⟨q,by omega,large,e,h,?_⟩
  intro i p lo hi odd
  refine ⟨h.all_levels large i p lo hi odd,?_⟩
  intro hp
  have ht := grows large i
  rcases (show p=7 ∨ p=9 ∨ p=11 ∨ p=13 by omega) with rfl|rfl|rfl|rfl
  · exact ha _ (by omega)
  · exact hb _ (by omega)
  · exact hc _ (by omega)
  · exact hd _ (by omega)

private theorem right_gap {q a r s : ℕ} (h : Block q r a s) :
    Transfer.Gap q r 7 := by
  obtain ⟨x,y,w,hx,_,hv,e⟩ := h
  have rev := e.reverse
  rw [List.reverse_append,List.reverse_singleton,List.reverse_cons] at rev
  have hw : Valid 5 (y :: w.reverse) := by
    intro d hd
    apply hv
    simp at hd ⊢
    tauto
  obtain ⟨pos,lt,co,dig⟩ := recover hw hx
  have ee : act ((y :: w.reverse) ++ [x]) (1,0) = (q,r) := rev.1
  simp only [den,num,ee] at pos lt co dig
  apply Transfer.lower (k := 5) pos lt co
  rw [dig]
  intro n hn
  apply (hv n _).2
  simp at hn ⊢
  tauto

/-- A distance of one from a multiple of h*p*q is too small for a right
column of a bounded word of denominator h*p*q² once h*p reaches seven. -/
private theorem exclude {q h p x y v l : ℕ} (hq : 0 < q) (big : 7 ≤ h*p)
    (col : Block (h*(p*q^2)) x y v)
    (near : x = h*p*q*l+1 ∨ x+1 = h*p*q*l) : False := by
  have le : 7*q*q ≤ h*(p*q^2) := by
    calc
      _ ≤ h*p*q*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big)
      _ = _ := by ring
  have lt : q < h*(p*q^2) :=
    (show q < 7*q*q by simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < 7*q) hq).trans_le le
  apply (Nat.not_lt_of_ge le)
  apply right_gap col q q hq lt
  rcases near with eq|eq
  · left
    rw [eq,add_mul,one_mul,show h*p*q*l*q = h*(p*q^2)*l by ring]
    simp [Nat.ModEq]
  · right
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,eq,show h*p*q*l*q = h*(p*q^2)*l by ring]
    simp [Nat.ModEq]

/-- The right word of the extraction has denominator h*q and numerator b
with b + h*c = q. If joining across m produces p*q², its right column
cannot be linked to a new bounded word at the same scale h by a coefficient
congruent to 1 modulo h, once h*p ≥ 7. At scale two this excludes every
positive odd coefficient, independent of the next auxiliary word's length. -/
theorem no_relink {q h p r R b t c m : ℕ} (hq : 0 < q) (big : 7 ≤ h*p)
    (aux : Block (h*q) R b t) (link : b+h*c=q)
    (eq : (q*m+r)*(h*q)+q*R = p*q^2) (d x y v : ℕ)
    (next : Block (h*(p*q^2)) x y v) :
    h*((q*m+r)*b+q*t)+x ≠ (h*d+1)*(p*q^2) := by
  intro bad
  have central : (q*m+r)*h+R=p*q := by
    apply Nat.eq_of_mul_eq_mul_left hq
    linarith
  have e := congrArg (fun j => b*j) central
  have f := congrArg (fun j => (p*q)*j) link
  apply exclude (l := d*q+c) hq big next
  rcases aux.det with det|det
  · right
    linarith
  · left
    linarith

/-- The sharp continuation threshold for the direct join of a given triple.
The new primary is the exact matrix of A joined to reversed B across m.
Even allowing any odd link coefficient and an arbitrary new scale-two
auxiliary, the right-column link can be maintained exactly when m = 1. -/
theorem continuation_iff {q r a s R b t u c v : ℕ} (hq : 0 < q)
    (A : Block q r a s) (B : Block (2*q) R b t) (C : Block q u c v)
    (e : 2*r+R=q) (f : b+2*c=q) (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 5) :
    (let Q := (2*m+1)*q^2
     let r' := (q*m+r)*b+q*t
     Block Q r' ((a*m+s)*(2*q)+a*R) ((a*m+s)*b+a*t) ∧
     ∃ d x y z : ℕ, Block (2*Q) x y z ∧ 2*r'+x=(2*d+1)*Q) ↔ m=1 := by
  dsimp only
  have eq : (q*m+r)*(2*q)+q*R=(2*m+1)*q^2 := by
    linarith [congrArg (fun j => q*j) e]
  constructor
  · rintro ⟨_,d,x,y,z,next,link⟩
    by_contra bad
    exact no_relink hq (by omega : 7 ≤ 2*(2*m+1)) B f eq d x y z next link
  · intro hm
    have first := A.openEnd.join B.openEnd lo hi
    rw [eq] at first
    refine ⟨first,?_⟩
    subst m
    obtain ⟨l,j,L,J,F,G,hl,hj,det⟩ := orient B C
    have next := F.join G (by decide : 1 ≤ 5) le_rfl
    have eqB : (q*5+l)*q+q*L = 2*((2*1+1)*q^2) := by
      linarith [congrArg (fun i => q*i) hl]
    rw [eqB] at next
    refine ⟨0,_,_,_,next,?_⟩
    linarith [congrArg (fun i => b*i) e,congrArg (fun i => q*i) hj,
      congrArg (fun i => q*i) f]

end ProofAtlas500.Asymmetric
