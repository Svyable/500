import Init
set_option autoImplicit false
open Lean.Grind
namespace Dimension

variable {K : Type} [Field K] [IsCharP K 0]
abbrev P (K : Type) := K × K
abbrev Space (K : Type) := K × K × K
def q (x y : P K) : K := (x.1-y.1)^2 + (x.2-y.2)^2
def r (x y : Space K) : K := (x.1-y.1)^2 + (x.2.1-y.2.1)^2 + (x.2.2-y.2.2)^2

theorem cancel (a b : K) (h : a*b=0) (e : a ≠ 0) : b=0 := by
  have := Field.mul_inv_cancel e
  grind

-- A triangle with two different circumcentres is degenerate.
def det (a b c : P K) := (b.1-a.1)*(c.2-a.2)-(c.1-a.1)*(b.2-a.2)
theorem bisectors (a b c u v : P K)
    (ub : q u a = q u b) (uc : q u a = q u c)
    (vb : q v a = q v b) (vc : q v a = q v c)
    (ne : u ≠ v) : det a b c = 0 := by
  have h : (u.1-v.1)*(b.1-a.1)+(u.2-v.2)*(b.2-a.2)=0 := by unfold q at *; grind
  have g : (u.1-v.1)*(c.1-a.1)+(u.2-v.2)*(c.2-a.2)=0 := by unfold q at *; grind
  by_cases e : u.1-v.1 = 0
  · have f : u.2-v.2 ≠ 0 := by intro w; apply ne; apply Prod.ext <;> grind
    apply cancel _ _ _ f
    unfold det
    grind
  · apply cancel _ _ _ e
    unfold det
    grind

omit [IsCharP K 0] in
theorem area (a b c : P K) (h : q a b = q a c) (g : q a b = q b c) :
    4 * (det a b c)^2 = 3 * (q a b)^2 := by
  have id : 4 * (det a b c)^2 = 4*q a b*q a c - (q a b + q a c - q b c)^2 := by
    unfold det q
    grind
  rw [id, ← h, ← g]
  grind

theorem noPlane (a b c u v : P K) (h : q a b = q a c) (g : q a b = q b c)
    (ub : q u a = q u b) (uc : q u a = q u c)
    (vb : q v a = q v b) (vc : q v a = q v c)
    (nz : q a b ≠ 0) (ne : u ≠ v) : False := by
  have t := area a b c h g
  rw [bisectors a b c u v ub uc vb vc ne] at t
  have s : q a b * q a b = 0 := by grind
  exact nz (cancel _ _ s nz)

-- Ordered list of squared distances AB AC BC UA UB UC VA VB VC UV.
def five (a b c u v : Space K) :=
  [r a b,r a c,r b c,r u a,r u b,r u c,r v a,r v b,r v c,r u v]

-- The unique edge is UV. Every nonedge has the same length.
omit [IsCharP K 0] in
theorem bipyramid (s t : K) (hs : s*s=3) (ht : t*t=8) :
    ∃ a b c u v : Space K, five a b c u v = [12,12,12,12,12,12,12,12,12,32] := by
  refine ⟨(2,0,0),(-1,s,0),(-1,-s,0),(0,0,t),(0,0,-t),?_⟩
  simp only [five,r,List.cons.injEq]
  grind

-- Uniform distances on four labels.
theorem tetraLower (a b c u : P K) (h : q a b = q a c) (g : q a b = q b c)
    (ua : q u a = q a b) (ub : q u b = q a b) (uc : q u c = q a b)
    (nz : q a b ≠ 0) : False := by
  let v : P K := (a.1+b.1+c.1-2*u.1,a.2+b.2+c.2-2*u.2)
  have e : q u v = 6*q a b := by simp only [v,q] at *; grind
  have ne : u ≠ v := by
    intro z
    rw [← z] at e
    have f : q u u = 0 := by unfold q; grind
    grind
  apply noPlane a b c u v h g (ua.trans ub.symm) (ua.trans uc.symm) _ _ nz ne
  all_goals simp only [v,q] at *; grind

omit [IsCharP K 0] in
theorem tetraUpper : ∃ a b c d : Space K,
    [r a b,r a c,r a d,r b c,r b d,r c d] = [8,8,8,8,8,8] := by
  refine ⟨(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1),?_⟩
  simp only [r,List.cons.injEq]
  grind
