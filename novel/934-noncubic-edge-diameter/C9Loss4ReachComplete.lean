/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Loss4Semantics
@[expose] public section
namespace C9Loss4

/-- Once a bit has been accumulated, spreading through further rows
cannot remove it. -/
theorem spreadAux_preserve (rows : List Nat) (i s acc v : Nat)
    (h : acc.testBit v=true) : (spreadAux rows i s acc).testBit v=true := by
  induction rows generalizing i acc with
  | nil => exact h
  | cons row rs ih =>
    by_cases hi : s.testBit i=true
    · have ha : (acc ||| row).testBit v=true := by simp [Nat.testBit_or,h]
      simpa [spreadAux,hi] using ih (i+1) (acc ||| row) ha
    · simpa [spreadAux,hi] using ih (i+1) acc h

/-- An occupied source bit and a row bit are sufficient to produce the
target bit after one spread, not merely necessary. -/
theorem spreadAux_hit (rows : List Nat) (i s acc v j : Nat)
    (hj : j<rows.length) (hs : s.testBit (i+j)=true)
    (hr : (rows.getD j 0).testBit v=true) :
    (spreadAux rows i s acc).testBit v=true := by
  induction rows generalizing i acc j with
  | nil => simp at hj
  | cons row rs ih =>
    cases j with
    | zero =>
      have hi : s.testBit i=true := by simpa using hs
      have he : row.testBit v=true := by simpa using hr
      have ha : (acc ||| row).testBit v=true := by simp [Nat.testBit_or,he]
      simpa [spreadAux,hi] using spreadAux_preserve rs (i+1) s (acc ||| row) v ha
    | succ j =>
      have hj' : j<rs.length := by simpa using hj
      have hs' : s.testBit (i+1+j)=true := by
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using hs
      have hr' : (rs.getD j 0).testBit v=true := by simpa using hr
      by_cases hi : s.testBit i=true
      · simpa [spreadAux,hi] using ih (i+1) (acc ||| row) j hj' hs' hr'
      · simpa [spreadAux,hi] using ih (i+1) acc j hj' hs' hr'

private theorem getD_zero_of_ge (g : List Nat) (j : Nat) (h : g.length≤j) :
    g.getD j 0=0 := by
  induction g generalizing j with
  | nil => simp
  | cons a g ih =>
    cases j with
    | zero => simp at h
    | succ j =>
      have hj : g.length≤j := by simpa using h
      simpa using ih j hj

/-- A row walk of exactly the padded depth is always recognized. -/
theorem near_complete (g : Graph) (u v depth : Nat)
    (h : RowWithin g u depth v) : near g u v depth=true := by
  induction h with
  | zero => simp [near,reach,bit_testBit_iff]
  | @stay k v h ih =>
    exact spreadAux_preserve g 0 (reach g (bit u) k) (reach g (bit u) k) v ih
  | @edge k w v h hr ih =>
    have hw : w<g.length := by
      by_cases hlt : w<g.length
      · exact hlt
      · have hz := getD_zero_of_ge g w (by omega)
        rw [hz] at hr
        simp at hr
    exact spreadAux_hit g 0 (reach g (bit u) k) (reach g (bit u) k)
      v w hw (by simpa [near] using ih) hr

/-- Exact Boolean graph reachability contract. -/
theorem near_iff_rowWithin (g : Graph) (u v depth : Nat) :
    near g u v depth=true ↔ RowWithin g u depth v :=
  ⟨near_sound g u v depth,near_complete g u v depth⟩

theorem RowWithin.append {g : Graph} {u w v k l : Nat}
    (p : RowWithin g u k w) (q : RowWithin g w l v) :
    RowWithin g u (k+l) v := by
  induction q with
  | zero => rw [Nat.add_zero]; exact p
  | stay q ih =>
    rw [Nat.add_succ]
    exact RowWithin.stay ih
  | edge q he ih =>
    rw [Nat.add_succ]
    exact RowWithin.edge ih he

theorem RowWithin.pad_add {g : Graph} {u v k : Nat}
    (h : RowWithin g u k v) (n : Nat) : RowWithin g u (k+n) v := by
  induction n with
  | zero => rw [Nat.add_zero]; exact h
  | succ n ih =>
    rw [Nat.add_succ]
    exact RowWithin.stay ih

theorem RowWithin.pad {g : Graph} {u v k l : Nat}
    (h : RowWithin g u k v) (hle : k≤l) : RowWithin g u l v := by
  have he : k+(l-k)=l := by omega
  rw [←he]
  exact h.pad_add (l-k)

#print axioms spreadAux_preserve
#print axioms spreadAux_hit
#print axioms near_complete
#print axioms near_iff_rowWithin
#print axioms RowWithin.append
#print axioms RowWithin.pad
end C9Loss4
