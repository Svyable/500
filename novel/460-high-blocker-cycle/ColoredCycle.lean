import UpperHalf

/-! # Ordered low cofactors: no bichromatic high-prime cycles

At quadratic or greater endpoint height, a low prime strictly above the
square-root cutoff reverses the order of actual high pair products.
An even closed chain has equal alternating high-pair products. The two
facts exclude pointwise separated alternating colors, in particular any
proper two-color cycle. Actual adjacent color properness is proved from
the shell width, not assumed. Triangles with three colors are possible.

Only actual triples of distinct prime factors are considered, with the
two high factors above the cube-root cutoff and at most the offset.
No statement about all blocker graphs, greedy ownership or divergence.
-/

namespace HighBlockerCycle
namespace Colored

open Finset
open scoped BigOperators

/-- A raw two-high-factor edge with its low prime cofactor as color. -/
structure TripleEdge (X n l p q : ℕ) : Prop where
  lowPrime : l.Prime
  lowAbove : X < l*l
  lowCube : l^3 ≤ n-X
  leftPrime : p.Prime
  rightPrime : q.Prime
  leftHigh : n-X < p^3
  rightHigh : n-X < q^3
  distinct : p≠q
  witness : ∃ a : ℕ, Shell X a ∧ l≤a ∧ p≤a ∧ q≤a ∧ n-a=l*p*q

theorem TripleEdge.symm {X n l p q : ℕ} (e : TripleEdge X n l p q) :
    TripleEdge X n l q p := by
  obtain ⟨a,ha,hl,hp,hq,hf⟩ := e.witness
  exact ⟨e.lowPrime,e.lowAbove,e.lowCube,e.rightPrime,e.leftPrime,
    e.rightHigh,e.leftHigh,e.distinct.symm,a,ha,hl,hq,hp,by simpa [mul_comm p q,mul_assoc] using hf⟩

/-- A low cofactor pays less than one full endpoint across a shell width. -/
theorem low_width_lt {X n l : ℕ} (hx : 0<X) (hn : X*X≤n)
    (hl : 0<l) (hsq : l*l≤n) : l*(X-1)<n := by
  by_cases h : l≤X
  · have hm := Nat.mul_le_mul_right X h
    exact (Nat.mul_lt_mul_of_pos_left (show X-1<X by omega) hl).trans_le (hm.trans hn)
  · exact (Nat.mul_lt_mul_of_pos_left (show X-1<l by omega) hl).trans_le hsq

/-- The exact arithmetic ordering needs just an integral gap of two
between low colors and a square bound on the smaller color. -/
theorem shell_product_order {X n a b l h P Q : ℕ}
    (hx : 4≤X) (hn : X*X≤n) (hl : 0<l) (hsq : l*l≤n)
    (hgap : l+2≤h) (ha : Shell X a) (hb : Shell X b)
    (hf : n-a=l*P) (hg : n-b=h*Q) : Q<P := by
  have hXn := (Nat.mul_le_mul_right X (show 4≤X by omega)).trans hn
  unfold Shell at ha hb
  have hhalf : n≤2*(n-a) := by omega
  have hcost := low_width_lt (show 0<X by omega) hn hl hsq
  have hna : a≤n := by omega
  have hnb : b≤n := by omega
  have ea : n=a+l*P := by omega
  have eb : n=b+h*Q := by omega
  by_contra! hPQ
  have h₁ := Nat.mul_le_mul_left h hPQ
  have h₂ := Nat.mul_le_mul_right P hgap
  have hsmall : b+2*P≤a := by nlinarith only [h₁,h₂,ea,eb]
  have h₃ : 2*P≤X-1 := by omega
  have h₄ := Nat.mul_le_mul_left l h₃
  nlinarith only [h₄,hcost,hhalf,hf]

/-- In the actual colored graph, larger low colors force strictly smaller
high pair products, uniformly over all offsets. -/
theorem color_product_order {X n l h p q u v : ℕ}
    (hx : 16≤X) (hn : X*X≤n)
    (e : TripleEdge X n l p q) (f : TripleEdge X n h u v)
    (hlt : l<h) : u*v<p*q := by
  have hl2 : l≠2 := by
    intro he
    have h := e.lowAbove
    rw [he] at h
    omega
  have hh2 : h≠2 := by
    intro he
    have hh := f.lowAbove
    rw [he] at hh
    omega
  obtain ⟨i,hi⟩ := e.lowPrime.odd_of_ne_two hl2
  obtain ⟨j,hj⟩ := f.lowPrime.odd_of_ne_two hh2
  have hgap : l+2≤h := by omega
  have hmul := Nat.mul_le_mul_left (l*l) (show 1≤l from e.lowPrime.pos)
  have hsq : l*l≤n := by
    have hcube := e.lowCube.trans (Nat.sub_le n X)
    nlinarith only [hmul,hcube]
  obtain ⟨a,ha,_,_,_,hf⟩ := e.witness
  obtain ⟨b,hb,_,_,_,hg⟩ := f.witness
  exact shell_product_order (by omega) hn e.lowPrime.pos hsq hgap ha hb
    (by simpa [mul_assoc] using hf) (by simpa [mul_assoc] using hg)

/-- A label above the actual cube-root cutoff is above the square-root shell cutoff. -/
theorem high_square {X n p : ℕ} (hx : 16≤X) (hn : X*X≤n)
    (hp : 0<p) (hcube : n-X<p^3) : X<p*p := by
  by_contra! hs
  have h₁ := Nat.mul_le_mul_left p (show 1≤p from hp)
  have hp_le : p≤X := by omega
  have hp_lt : p<X := by
    by_contra! h
    have he : p=X := by omega
    rw [he] at hs
    have h₂ := Nat.mul_le_mul_left X (show 2≤X by omega)
    nlinarith only [h₂,hs,hx]
  have hm := Nat.mul_le_mul_right p hs
  have hm' := Nat.mul_le_mul_left X (show p≤X-1 by omega)
  have hbound : X*(X-1)≤n-X := by
    rw [Nat.mul_sub_left_distrib]
    simp only [mul_one]
    omega
  nlinarith only [hm,hm',hbound,hcube]

/-- Distinct edges at a common high vertex cannot have the same low color:
the two translates would differ by at least the shared high-low product. -/
theorem incident_color_unique {X n l p q r : ℕ}
    (hx : 16≤X) (hn : X*X≤n)
    (e : TripleEdge X n l p q) (f : TripleEdge X n l p r)
    (hne : q≠r) : False := by
  have hps := high_square hx hn e.leftPrime.pos e.leftHigh
  have hlarge : X<l*p := by
    rcases le_total l p with h | h
    · exact e.lowAbove.trans_le (Nat.mul_le_mul_left l h)
    · exact hps.trans_le (Nat.mul_le_mul_right p h)
  obtain ⟨a,ha,_,_,_,hf⟩ := e.witness
  obtain ⟨b,hb,_,_,_,hg⟩ := f.witness
  unfold Shell at ha hb
  have hXn := (Nat.mul_le_mul_right X (show 4≤X by omega)).trans hn
  have ea : n=a+l*p*q := by omega
  have eb : n=b+l*p*r := by omega
  rcases lt_or_gt_of_ne hne with h | h
  · have hm := Nat.mul_le_mul_left (l*p) (show q+1≤r by omega)
    nlinarith only [hm,ea,eb,ha.1,ha.2,hb.1,hb.2,hlarge]
  · have hm := Nat.mul_le_mul_left (l*p) (show r+1≤q by omega)
    nlinarith only [hm,ea,eb,ha.1,ha.2,hb.1,hb.2,hlarge]

/-- Exact equality of the alternating high-pair products on any even
closed chain (no distinctness or primality needed for this identity). -/
theorem alternating_pair_products_eq {r : ℕ} (p : ℕ→ℕ)
    (h0 : 0<p 0) (hc : p (2*r)=p 0) :
    (∏ i∈range r, p (2*i)*p (2*i+1)) =
      ∏ i∈range r, p (2*i+1)*p (2*i+1+1) := by
  have hshift : (∏ i∈range r, p (2*i+1+1)) = ∏ i∈range r, p (2*i) := by
    calc
      _ = ∏ i∈range r, p (2*(i+1)) := by
        apply prod_congr rfl
        intro i _
        congr 1
      _ = _ := Upper.even_product_shift p h0 hc
  rw [prod_mul_distrib,prod_mul_distrib,hshift]
  exact mul_comm _ _

/-- An actual simple colored cycle, with both coordinates closed. -/
structure Cycle (X n m : ℕ) where
  p : ℕ→ℕ
  c : ℕ→ℕ
  p_closed : p m=p 0
  c_closed : c m=c 0
  distinct : ∀ i j, i<m → j<m → i≠j → p i≠p j
  edge : ∀ i<m, TripleEdge X n (c i) (p i) (p (i+1))

/-- Properness of the colors of actual adjacent edges, including wrapping. -/
theorem Cycle.adjacent_color_ne {X n m : ℕ} (C : Cycle X n m)
    (hx : 16≤X) (hn : X*X≤n) (hm : 3≤m) {i : ℕ} (hi : i<m) :
    C.c i≠C.c (i+1) := by
  intro h
  have e₁ := (C.edge i hi).symm
  by_cases hnext : i+1<m
  · have e₂ := C.edge (i+1) hnext
    rw [←h] at e₂
    by_cases hthird : i+2<m
    · exact incident_color_unique hx hn e₁ e₂ (C.distinct i (i+2) hi hthird (by omega))
    · have he : i+1+1=m := by omega
      rw [he,C.p_closed] at e₂
      exact incident_color_unique hx hn e₁ e₂ (C.distinct i 0 hi (by omega) (by omega))
  · have he : i+1=m := by omega
    rw [he,C.p_closed] at e₁
    rw [he,C.c_closed] at h
    have e₂ := C.edge 0 (by omega)
    rw [←h] at e₂
    exact incident_color_unique hx hn e₁ e₂ (C.distinct i 1 hi (by omega) (by omega))

/-- Pointwise separation of paired alternating colors is enough: the
ranges need not be globally separated. Either orientation is excluded. -/
theorem Cycle.alternating_order_impossible {X n r : ℕ} (C : Cycle X n (2*r))
    (hx : 16≤X) (hn : X*X≤n) (hr : 0<r) :
    ¬ ((∀ i<r, C.c (2*i)<C.c (2*i+1)) ∨
      (∀ i<r, C.c (2*i+1)<C.c (2*i))) := by
  have heq := alternating_pair_products_eq C.p (C.edge 0 (by omega)).leftPrime.pos C.p_closed
  intro h
  rcases h with h | h
  · have hlt : (∏ i∈range r, C.p (2*i+1)*C.p (2*i+1+1)) <
        ∏ i∈range r, C.p (2*i)*C.p (2*i+1) := by
      apply prod_lt_prod_of_nonempty₀
        (fun i hi => Nat.mul_pos (C.edge (2*i+1) (by have := mem_range.mp hi; omega)).leftPrime.pos
          (C.edge (2*i+1) (by have := mem_range.mp hi; omega)).rightPrime.pos)
        (fun i hi => color_product_order hx hn (C.edge (2*i) (by have := mem_range.mp hi; omega))
          (C.edge (2*i+1) (by have := mem_range.mp hi; omega)) (h i (mem_range.mp hi)))
        ⟨0,mem_range.mpr hr⟩
    exact (ne_of_lt hlt) heq.symm
  · have hlt : (∏ i∈range r, C.p (2*i)*C.p (2*i+1)) <
        ∏ i∈range r, C.p (2*i+1)*C.p (2*i+1+1) := by
      apply prod_lt_prod_of_nonempty₀
        (fun i hi => Nat.mul_pos (C.edge (2*i) (by have := mem_range.mp hi; omega)).leftPrime.pos
          (C.edge (2*i) (by have := mem_range.mp hi; omega)).rightPrime.pos)
        (fun i hi => color_product_order hx hn (C.edge (2*i+1) (by have := mem_range.mp hi; omega))
          (C.edge (2*i) (by have := mem_range.mp hi; omega)) (h i (mem_range.mp hi)))
        ⟨0,mem_range.mpr hr⟩
    exact (ne_of_lt hlt) heq

/-- The actual simple cycle cannot be colored using just two low primes.
Properness is derived from shell arithmetic; evenness follows from closure. -/
theorem Cycle.no_bichromatic {X n m : ℕ} (C : Cycle X n m)
    (hx : 16≤X) (hn : X*X≤n) (hm : 3≤m) {l h : ℕ} (hlh : l<h) :
    ¬ (∀ i<m, C.c i=l ∨ C.c i=h) := by
  intro hcols
  let z (i : ℕ) : ℕ := if C.c i=l then 0 else 1
  have hcols' (i : ℕ) (hi : i≤m) : C.c i=l ∨ C.c i=h := by
    by_cases hlt : i<m
    · exact hcols i hlt
    · rw [show i=m by omega,C.c_closed]
      exact hcols 0 (by omega)
  have hstep (i : ℕ) (hi : i<m) : z i%2≠z (i+1)%2 := by
    have hne := C.adjacent_color_ne hx hn hm hi
    rcases hcols i hi with ha | ha <;> rcases hcols' (i+1) (by omega) with hb | hb
    · exact (hne (ha.trans hb.symm)).elim
    · simp [z,ha,hb,hlh.ne']
    · simp [z,ha,hb,hlh.ne']
    · exact (hne (ha.trans hb.symm)).elim
  have hw := Upper.parity_walk z m hstep
  have hclose := hw m (by omega)
  have hzc : z m=z 0 := by simp [z,C.c_closed]
  rw [hzc] at hclose
  have heven : m%2=0 := by omega
  obtain ⟨r,hr⟩ := (Nat.dvd_of_mod_eq_zero heven : 2∣m)
  subst m
  apply C.alternating_order_impossible hx hn (by omega)
  rcases hcols 0 (by omega) with h0 | h0
  · left
    have hz0 : z 0=0 := by simp [z,h0]
    intro i hi
    have he : z (2*i)%2=0 := by rw [hw (2*i) (by omega),hz0]; omega
    have ho : z (2*i+1)%2=1 := by rw [hw (2*i+1) (by omega),hz0]; omega
    have hce : C.c (2*i)=l := by by_contra hh; simp [z,hh] at he
    have hcon : C.c (2*i+1)≠l := by intro hh; simp [z,hh] at ho
    rw [hce,(hcols _ (by omega)).resolve_left hcon]
    exact hlh
  · right
    have hz0 : z 0=1 := by simp [z,h0,hlh.ne']
    intro i hi
    have he : z (2*i)%2=1 := by rw [hw (2*i) (by omega),hz0]; omega
    have ho : z (2*i+1)%2=0 := by rw [hw (2*i+1) (by omega),hz0]; omega
    have hcen : C.c (2*i)≠l := by intro hh; simp [z,hh] at he
    have hco : C.c (2*i+1)=l := by by_contra hh; simp [z,hh] at ho
    rw [hco,(hcols _ (by omega)).resolve_left hcen]
    exact hlh

private theorem e43 : TripleEdge 1024 1087763 43 127 199 := by
  refine ⟨by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],
    1024,by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell]⟩

private theorem e53 : TripleEdge 1024 1087763 53 199 103 := by
  refine ⟨by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],
    1422,by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell]⟩

private theorem e83 : TripleEdge 1024 1087763 83 103 127 := by
  refine ⟨by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],
    2040,by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell]⟩

/-- An actual three-color triangle near quadratic height, with all six
factor labels above/below their specified cutoffs. Thus not a forest. -/
theorem triangle_control :
    TripleEdge 1024 1087763 43 127 199 ∧ TripleEdge 1024 1087763 53 199 103 ∧
      TripleEdge 1024 1087763 83 103 127 := ⟨e43,e53,e83⟩

/-- The triangle is a literal cycle in the actual colored packet vocabulary. -/
theorem triangle_cycle_control : Nonempty (Cycle 1024 1087763 3) := by
  let p : ℕ→ℕ := fun i => if i=0 ∨ i=3 then 127 else if i=1 then 199 else 103
  let c : ℕ→ℕ := fun i => if i=0 ∨ i=3 then 43 else if i=1 then 53 else 83
  refine ⟨⟨p,c,by norm_num [p],by norm_num [c],?_,?_⟩⟩
  · intro i j hi hj hne
    interval_cases i <;> interval_cases j <;> norm_num [p] at *
  · intro i hi
    interval_cases i
    · exact e43
    · exact e53
    · exact e83

/-- The same low color can occur at disjoint high edges; no global rainbow assertion. -/
theorem disjoint_color_control :
    TripleEdge 1024 1050255 41 157 163 ∧ TripleEdge 1024 1050255 41 107 239 := by
  constructor
  · exact ⟨by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],
      1024,by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell]⟩
  · exact ⟨by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],
      1762,by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell],by norm_num [Shell]⟩

end Colored
end HighBlockerCycle

#print axioms HighBlockerCycle.Colored.TripleEdge.symm
#print axioms HighBlockerCycle.Colored.low_width_lt
#print axioms HighBlockerCycle.Colored.shell_product_order
#print axioms HighBlockerCycle.Colored.color_product_order
#print axioms HighBlockerCycle.Colored.high_square
#print axioms HighBlockerCycle.Colored.incident_color_unique
#print axioms HighBlockerCycle.Colored.alternating_pair_products_eq
#print axioms HighBlockerCycle.Colored.Cycle.adjacent_color_ne
#print axioms HighBlockerCycle.Colored.Cycle.alternating_order_impossible
#print axioms HighBlockerCycle.Colored.Cycle.no_bichromatic
#print axioms HighBlockerCycle.Colored.triangle_control
#print axioms HighBlockerCycle.Colored.triangle_cycle_control
#print axioms HighBlockerCycle.Colored.disjoint_color_control
