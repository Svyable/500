import ZongIntegerBridge
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Real.Irrational

/-! Classical finite additive rectification (see Tao's Additive
Combinatorics notes, Lemma 2.4). Use Mathlib's finite torsion-free
PID module basis and the existing integer-vector separator, rather
than a new rational-span or denominator-clearing implementation.
The result preserves finite additive patterns, not order. -/

open Finset

namespace FiniteIntegerPattern

variable {V : Type*} [AddCommGroup V] [Module.IsTorsionFree ℤ V]

/-- A finite set in a torsion-free additive group is separated by
an integer-valued additive homomorphism on its generated subgroup. -/
theorem finite_span_hom (T : Finset V) :
    ∃ h : (Submodule.span ℤ (T : Set V)) →+ ℤ,
      Set.InjOn h {x | (x : V) ∈ T} := by
  classical
  let W := Submodule.span ℤ (T : Set V)
  let : Module.Finite ℤ W := Module.Finite.span_finset ℤ T
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=W)
  let lift (x : T) : W := ⟨x, Submodule.subset_span x.property⟩
  let U : Finset (IntGHZ.Vec (Fin n)) := T.attach.image (fun x => b.equivFun (lift x))
  obtain ⟨f,hf,hi⟩ := ZongIntegerBridge.encode_integer U
  have fzero : f 0 = 0 := by
    have e := hf 0 0
    rw [add_zero] at e
    omega
  let h : W →+ ℤ :=
    { toFun := fun x => f (b.equivFun x)
      map_zero' := by change f (b.equivFun 0) = 0; rw [map_zero,fzero]
      map_add' := by
        intro x y
        change f (b.equivFun (x+y)) = f (b.equivFun x)+f (b.equivFun y)
        rw [map_add,hf] }
  have hU (x : W) (hx : (x:V) ∈ T) : b.equivFun x ∈ U := by
    refine mem_image.mpr ⟨⟨x,hx⟩, mem_attach _ _, ?_⟩
    rfl
  refine ⟨h, ?_⟩
  intro x hx y hy he
  apply b.equivFun.injective
  exact hi (hU x hx) (hU y hy) he

/-- A total extension is additive on the generated subgroup and injective
on the given finite set. No property is claimed off the subgroup. -/
theorem finite_additive_separator (T : Finset V) :
    ∃ f : V → ℤ, Set.InjOn f (T:Set V) ∧
      (∀ x ∈ Submodule.span ℤ (T:Set V), ∀ y ∈ Submodule.span ℤ (T:Set V),
        f (x+y) = f x + f y) ∧
      (∀ x ∈ Submodule.span ℤ (T:Set V), ∀ y ∈ Submodule.span ℤ (T:Set V),
        f (x-y) = f x - f y) := by
  classical
  let W := Submodule.span ℤ (T:Set V)
  obtain ⟨h,hh⟩ := finite_span_hom T
  let f (x : V) : ℤ := if hx : x ∈ W then h ⟨x,hx⟩ else 0
  have hf (x : V) (hx : x ∈ W) : f x = h ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy he
    have hxW : x ∈ W := Submodule.subset_span hx
    have hyW : y ∈ W := Submodule.subset_span hy
    rw [hf x hxW, hf y hyW] at he
    exact congrArg Subtype.val (hh (show (⟨x,hxW⟩:W).val ∈ T from hx)
      (show (⟨y,hyW⟩:W).val ∈ T from hy) he)
  · intro x hx y hy
    rw [hf _ (W.add_mem hx hy), hf x hx, hf y hy]
    exact map_add h ⟨x,hx⟩ ⟨y,hy⟩
  · intro x hx y hy
    rw [hf _ (W.sub_mem hx hy), hf x hx, hf y hy]
    exact map_sub h ⟨x,hx⟩ ⟨y,hy⟩

end FiniteIntegerPattern

namespace FiniteIntegerPattern

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [DecidableEq V] [DecidableEq W]

def pairValues (E : Finset (V×V)) : Finset V :=
  (E.image Prod.fst ∪ E.image Prod.snd) ∪
    (E.image (fun p=>p.1+p.2) ∪ E.image (fun p=>p.1-p.2))

/-- One bookkeeping theorem serves arbitrary locally additive maps, the integer
separator, the reverse integer cast and the irrational regression example. -/
theorem map_pair_pattern (E : Finset (V×V)) (f : V → W)
    (hf : Set.InjOn f (pairValues E : Set V))
    (hadd : ∀ p∈E, f (p.1+p.2) = f p.1+f p.2)
    (hsub : ∀ p∈E, f (p.1-p.2) = f p.1-f p.2) :
    let G := E.image (fun p => (f p.1,f p.2))
    G.card=E.card ∧
      (G.image Prod.fst).card=(E.image Prod.fst).card ∧
      (G.image Prod.snd).card=(E.image Prod.snd).card ∧
      (G.image (fun p=>p.1+p.2)).card=(E.image (fun p=>p.1+p.2)).card ∧
      (G.image (fun p=>p.1-p.2)).card=(E.image (fun p=>p.1-p.2)).card := by
  let G := E.image (fun p => (f p.1,f p.2))
  change G.card=E.card ∧ (G.image Prod.fst).card=(E.image Prod.fst).card ∧
    (G.image Prod.snd).card=(E.image Prod.snd).card ∧
    (G.image (fun p=>p.1+p.2)).card=(E.image (fun p=>p.1+p.2)).card ∧
    (G.image (fun p=>p.1-p.2)).card=(E.image (fun p=>p.1-p.2)).card
  have hx (p : V × V) (hp : p∈E) : p.1∈pairValues E :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem Prod.fst hp))
  have hy (p : V × V) (hp : p∈E) : p.2∈pairValues E :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.snd hp))
  have cardMap (p : V×V → V) (hp : E.image p ⊆ pairValues E) :
      ((E.image p).image f).card = (E.image p).card :=
    card_image_of_injOn (hf.mono hp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold G
    apply card_image_of_injOn
    intro p hp q hq he
    exact Prod.ext (hf (hx p hp) (hx q hq) (congrArg Prod.fst he))
      (hf (hy p hp) (hy q hq) (congrArg Prod.snd he))
  · have he : G.image Prod.fst = (E.image Prod.fst).image f := by
      unfold G; rw [image_image,image_image]; rfl
    rw [he]
    exact cardMap Prod.fst (fun _ hm => mem_union_left _ (mem_union_left _ hm))
  · have he : G.image Prod.snd = (E.image Prod.snd).image f := by
      unfold G; rw [image_image,image_image]; rfl
    rw [he]
    exact cardMap Prod.snd (fun _ hm => mem_union_left _ (mem_union_right _ hm))
  · have he : G.image (fun p=>p.1+p.2) = (E.image (fun p=>p.1+p.2)).image f := by
      unfold G
      rw [image_image,image_image]
      apply image_congr
      intro p hp
      exact (hadd p hp).symm
    rw [he]
    exact cardMap _ (fun _ hm => mem_union_right _ (mem_union_left _ hm))
  · have he : G.image (fun p=>p.1-p.2) = (E.image (fun p=>p.1-p.2)).image f := by
      unfold G
      rw [image_image,image_image]
      apply image_congr
      intro p hp
      exact (hsub p hp).symm
    rw [he]
    exact cardMap _ (fun _ hm => mem_union_right _ (mem_union_right _ hm))

/-- The entire finite edge set and its four image cardinalities are preserved
by one common map into the integers. -/
theorem pair_pattern_transport [Module.IsTorsionFree ℤ V] (E : Finset (V × V)) :
    ∃ G : Finset (ℤ × ℤ), G.card=E.card ∧
      (G.image Prod.fst).card=(E.image Prod.fst).card ∧
      (G.image Prod.snd).card=(E.image Prod.snd).card ∧
      (G.image (fun p=>p.1+p.2)).card=(E.image (fun p=>p.1+p.2)).card ∧
      (G.image (fun p=>p.1-p.2)).card=(E.image (fun p=>p.1-p.2)).card := by
  obtain ⟨f,hf,hadd,hsub⟩ := finite_additive_separator (pairValues E)
  have hx (p : V × V) (hp : p∈E) : p.1∈pairValues E :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem Prod.fst hp))
  have hy (p : V × V) (hp : p∈E) : p.2∈pairValues E :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.snd hp))
  exact ⟨E.image (fun p=>(f p.1,f p.2)), map_pair_pattern E f hf
    (fun p hp => hadd p.1 (Submodule.subset_span (hx p hp)) p.2 (Submodule.subset_span (hy p hp)))
    (fun p hp => hsub p.1 (Submodule.subset_span (hx p hp)) p.2 (Submodule.subset_span (hy p hp)))⟩

end FiniteIntegerPattern

namespace RealIntegerPattern
open FiniteIntegerPattern

/-- The reverse transport is just the injective additive integer cast. -/
theorem integer_to_real_pattern (G : Finset (ℤ×ℤ)) :
    ∃ E : Finset (ℝ×ℝ), E.card=G.card ∧
      (E.image Prod.fst).card=(G.image Prod.fst).card ∧
      (E.image Prod.snd).card=(G.image Prod.snd).card ∧
      (E.image (fun p=>p.1+p.2)).card=(G.image (fun p=>p.1+p.2)).card ∧
      (E.image (fun p=>p.1-p.2)).card=(G.image (fun p=>p.1-p.2)).card := by
  let f (z : ℤ) : ℝ := z
  have hf : Function.Injective f := Int.cast_injective
  exact ⟨G.image (fun p=>(f p.1,f p.2)), map_pair_pattern G f hf.injOn
    (fun p _ => Int.cast_add p.1 p.2) (fun p _ => Int.cast_sub p.1 p.2)⟩

/-- The actual previous real and integer universal exponent predicates agree,
at every real exponent, by exact finite pattern transport. -/
theorem admissible_iff (c : ℝ) :
    IntGHZ.KatzTao.Admissible c ↔ ZongIntegerBridge.IntegerAdmissible c := by
  constructor
  · intro h G hG
    obtain ⟨E,hcard,hx,hy,hs,hd⟩ := integer_to_real_pattern G
    have hE : E.Nonempty := by
      apply Finset.card_pos.mp
      rw [hcard]
      exact Finset.card_pos.mpr hG
    have hh := h E hE
    unfold IntGHZ.KatzTao.differences IntGHZ.KatzTao.width at hh
    rw [hx,hy,hs,hd] at hh
    exact hh
  · intro h E hE
    obtain ⟨G,hcard,hx,hy,hs,hd⟩ := pair_pattern_transport E
    have hG : G.Nonempty := by
      apply Finset.card_pos.mp
      rw [hcard]
      exact Finset.card_pos.mpr hE
    have hh := h G hG
    unfold ZongIntegerBridge.differences ZongIntegerBridge.width at hh
    rw [hx,hy,hs,hd] at hh
    exact hh

#print axioms FiniteIntegerPattern.finite_span_hom
#print axioms FiniteIntegerPattern.finite_additive_separator
#print axioms FiniteIntegerPattern.map_pair_pattern
#print axioms FiniteIntegerPattern.pair_pattern_transport
#print axioms integer_to_real_pattern
#print axioms admissible_iff

end RealIntegerPattern

namespace IrrationalControl
open FiniteIntegerPattern

noncomputable def evaluate (v : ℤ×ℤ) : ℝ := ((v.1:ℝ)+(v.2:ℝ)*Real.sqrt 2)/2

def code (v : ℤ×ℤ) : ℤ := v.1+19*v.2

theorem eval_injective : Function.Injective evaluate := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have he : (a:ℝ)+(b:ℝ)*Real.sqrt 2 = (c:ℝ)+(d:ℝ)*Real.sqrt 2 := by
    unfold evaluate at e
    dsimp only at e
    linarith only [e]
  have hb : b=d := by
    by_contra hne
    have hne0 : b-d ≠ 0 := sub_ne_zero.mpr hne
    have hn : ((↑(b-d) : ℝ)) ≠ 0 := by exact_mod_cast hne0
    apply irrational_sqrt_two.ne_rational (c-a) (b-d)
    apply (eq_div_iff hn).mpr
    push_cast
    nlinarith only [he]
  subst d
  have ha : (a:ℝ)=c := by linarith only [he]
  exact Prod.ext (Int.cast_injective ha) rfl

theorem eval_add (p q : ℤ×ℤ) : evaluate (p+q) = evaluate p + evaluate q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change (((a+c:ℤ):ℝ)+((b+d:ℤ):ℝ)*Real.sqrt 2)/2 =
    ((a:ℝ)+(b:ℝ)*Real.sqrt 2)/2+((c:ℝ)+(d:ℝ)*Real.sqrt 2)/2
  push_cast
  ring

theorem eval_sub (p q : ℤ×ℤ) : evaluate (p-q) = evaluate p - evaluate q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change (((a-c:ℤ):ℝ)+((b-d:ℤ):ℝ)*Real.sqrt 2)/2 =
    ((a:ℝ)+(b:ℝ)*Real.sqrt 2)/2-((c:ℝ)+(d:ℝ)*Real.sqrt 2)/2
  push_cast
  ring

theorem code_add (p q : ℤ×ℤ) : code (p+q) = code p+code q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change a+c+19*(b+d) = a+19*b+(c+19*d)
  ring

theorem code_sub (p q : ℤ×ℤ) : code (p-q) = code p-code q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change a-c+19*(b-d) = a+19*b-(c+19*d)
  ring

def coordinateGraph : Finset ((ℤ×ℤ)×(ℤ×ℤ)) :=
  {((0,2),(1,0)), ((1,2),(-1,0)), ((0,0),(0,2)), ((1,0),(-1,2)), ((4,-2),(0,0))}

noncomputable def realGraph : Finset (ℝ×ℝ) :=
  coordinateGraph.image (fun p => (evaluate p.1,evaluate p.2))

def integerGraph : Finset (ℤ×ℤ) :=
  coordinateGraph.image (fun p => (code p.1,code p.2))

theorem coordinate_counts :
    (coordinateGraph.image Prod.fst).card=5 ∧
    (coordinateGraph.image Prod.snd).card=5 ∧
    (coordinateGraph.image (fun p=>p.1+p.2)).card=3 ∧
    (coordinateGraph.image (fun p=>p.1-p.2)).card=5 := by decide +kernel

theorem real_counts :
    (realGraph.image Prod.fst).card=5 ∧ (realGraph.image Prod.snd).card=5 ∧
    (realGraph.image (fun p=>p.1+p.2)).card=3 ∧
    (realGraph.image (fun p=>p.1-p.2)).card=5 := by
  have h := map_pair_pattern coordinateGraph evaluate eval_injective.injOn
    (fun p _=>eval_add p.1 p.2) (fun p _=>eval_sub p.1 p.2)
  obtain ⟨_,hx,hy,hs,hd⟩ := h
  obtain ⟨cx,cy,cs,cd⟩ := coordinate_counts
  exact ⟨hx.trans cx,hy.trans cy,hs.trans cs,hd.trans cd⟩

theorem integer_counts :
    (integerGraph.image Prod.fst).card=5 ∧ (integerGraph.image Prod.snd).card=5 ∧
    (integerGraph.image (fun p=>p.1+p.2)).card=3 ∧
    (integerGraph.image (fun p=>p.1-p.2)).card=5 := by decide +kernel

/-- These two actual graph projections have the same four image counts, but
the indicated positive real point is sent below zero by the integer code. -/
theorem order_failure :
    evaluate (0,0) < evaluate (4,-2) ∧ code (4,-2) < code (0,0) := by
  have hs : Real.sqrt 2 < 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  constructor
  · change ((0:ℝ)+0*Real.sqrt 2)/2 < (4+(-2)*Real.sqrt 2)/2
    linarith only [hs]
  · decide +kernel

#print axioms eval_injective
#print axioms eval_add
#print axioms eval_sub
#print axioms code_add
#print axioms code_sub
#print axioms coordinate_counts
#print axioms real_counts
#print axioms integer_counts
#print axioms order_failure

end IrrationalControl
