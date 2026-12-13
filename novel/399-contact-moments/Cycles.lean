module

public import Pinning

@[expose] public section

/-! The graph of doubled two-coordinate traces has girth at least five.
The length-five example at the end realizes equality. -/
set_option autoImplicit false
namespace Contact399.TwoHit
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {q x y z : W n} {a b c d : Fin n}

def At (q x : W n) (a b : Fin n) := hits q x = {a,b}

def Single (C : Finset (W n)) (q : W n) (a b : Fin n) :=
  ∃ x ∈ C, At q x a b

def Double (C : Finset (W n)) (q : W n) (a b : Fin n) :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ At q x a b ∧ At q y a b

theorem At.eq (h : At q x a b) (i : Fin n) : x i = q i ↔ i = a ∨ i = b := by
  have e := Finset.ext_iff.mp h i
  simpa [hits,agreements,eq_comm] using e

theorem At.swap (h : At q x a b) : At q x b a := by
  unfold At at *
  rw [h,pair_comm]

theorem Double.single (h : Double C q a b) : Single C q a b := by
  obtain ⟨x,mx,_,_,_,hx,_⟩ := h
  exact ⟨x,mx,hx⟩

theorem neighbors_differ (h : Trifferent C) (mx : x ∈ C) (my : y ∈ C) (ne : x ≠ y)
    (hx : At q x a b) (hy : At q y a b) (ac : a ≠ c) (bc : b ≠ c)
    (s : Single C q b c) : x c ≠ y c := by
  obtain ⟨z,mz,hz⟩ := s
  have nx : z ≠ x := by
    intro e
    subst z
    exact ((hx.eq c).mp ((hz.eq c).mpr (.inr rfl))).elim ac.symm bc.symm
  have ny : z ≠ y := by
    intro e
    subst z
    exact ((hy.eq c).mp ((hz.eq c).mpr (.inr rfl))).elim ac.symm bc.symm
  have p : q ∈ partners x y := mem_filter.mpr ⟨mem_univ _,Eq.trans hx (Eq.symm hy)⟩
  have k := cover h mx my ne p mz nx ny hz
  exact k.resolve_left (not_not.mpr (((hx.eq b).mpr (.inr rfl)).trans
    ((hy.eq b).mpr (.inr rfl)).symm))

theorem no_triangle (h : Trifferent C) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : Single C q a b) (f : Single C q b c) (g : Single C q c a) : False := by
  obtain ⟨x,mx,hx⟩ := e
  obtain ⟨y,my,hy⟩ := f
  obtain ⟨z,mz,hz⟩ := g
  have ha := hx.eq a
  have hb := hy.eq b
  have hc := hz.eq c
  have xy : x ≠ y := by intro r; subst y; have := hy.eq a; grind
  have xz : x ≠ z := by intro r; subst z; have := hz.eq b; have := hx.eq b; grind
  have yz : y ≠ z := by intro r; subst z; have := hy.eq a; have := hz.eq a; grind
  obtain ⟨i,r⟩ := h x mx y my z mz xy xz yz
  have u := hx.eq i
  have v := hy.eq i
  have w := hz.eq i
  have t := three (x i) (y i) (z i) (q i)
  unfold Rainbow at *
  grind

/-- Along a path with two consecutive doubled edges, the two witnesses
of the first edge agree at the far endpoint, even for a single last edge. -/
theorem rigid_path (h : Trifferent C) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (mx : x ∈ C) (my : y ∈ C) (hx : At q x a b) (hy : At q y a b)
    (f : Double C q b c) (g : Single C q c d) : x d = y d := by
  obtain ⟨u,mu,v,mv,uv,hu,hv⟩ := f
  obtain ⟨z,mz,hz⟩ := g
  have diff := neighbors_differ h mu mv uv hu.swap hv.swap ac.symm ab.symm
    ⟨x,mx,hx.swap⟩
  have select : ∃ w ∈ C, At q w b c ∧ w a = z a := by
    have p := (hu.eq a).not.mpr (not_or.mpr ⟨ab,ac⟩)
    have r := (hv.eq a).not.mpr (not_or.mpr ⟨ab,ac⟩)
    have s := (hz.eq a).not.mpr (not_or.mpr ⟨ac,ad⟩)
    rcases two _ _ _ _ p r s with eq|eq|eq
    · contradiction
    · exact ⟨u,mu,hu,eq⟩
    · exact ⟨v,mv,hv,eq⟩
  obtain ⟨w,mw,hw,wa⟩ := select
  have reject (t : W n) (mt : t ∈ C) (ht : At q t a b) : t d ≠ w d := by
    intro td
    have tw : t ≠ w := by intro e; subst t; have := ht.eq a; have := hw.eq a; grind
    have tz : t ≠ z := by intro e; subst t; have := ht.eq a; have := hz.eq a; grind
    have wz : w ≠ z := by intro e; subst w; have := hw.eq b; have := hz.eq b; grind
    obtain ⟨i,r⟩ := h t mt w mw z mz tw tz wz
    have i1 := ht.eq i
    have i2 := hw.eq i
    have i3 := hz.eq i
    have no := three (t i) (w i) (z i) (q i)
    unfold Rainbow at *
    grind
  have k := two _ _ _ _ ((hx.eq d).not.mpr (not_or.mpr ⟨ad.symm,bd.symm⟩))
    ((hy.eq d).not.mpr (not_or.mpr ⟨ad.symm,bd.symm⟩))
    ((hw.eq d).not.mpr (not_or.mpr ⟨bd.symm,cd.symm⟩))
  exact k.resolve_right (not_or.mpr ⟨reject x mx hx,reject y my hy⟩)

/-- Even a four-cycle with just two adjacent doubled edges is impossible. -/
theorem no_square (h : Trifferent C) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (e : Double C q a b) (f : Double C q b c) (g : Single C q c d)
    (k : Single C q a d) : False := by
  obtain ⟨x,mx,y,my,ne,hx,hy⟩ := e
  exact neighbors_differ h mx my ne hx.swap hy.swap bd ad k
    (rigid_path h ab ac ad bc bd cd mx my hx hy f g)

-- Two consecutive rows witness each edge of a five-cycle.
def pentagon (i : Fin 10) (j : Fin 5) : Fin 3 :=
  match i.val with
  | 0 => ([0,0,1,1,1] : List (Fin 3))[j.val]'(by simp)
  | 1 => ([0,0,2,1,2] : List (Fin 3))[j.val]'(by simp)
  | 2 => ([1,0,0,2,1] : List (Fin 3))[j.val]'(by simp)
  | 3 => ([2,0,0,1,1] : List (Fin 3))[j.val]'(by simp)
  | 4 => ([1,1,0,0,1] : List (Fin 3))[j.val]'(by simp)
  | 5 => ([1,2,0,0,2] : List (Fin 3))[j.val]'(by simp)
  | 6 => ([1,2,1,0,0] : List (Fin 3))[j.val]'(by simp)
  | 7 => ([2,2,2,0,0] : List (Fin 3))[j.val]'(by simp)
  | 8 => ([0,1,2,1,0] : List (Fin 3))[j.val]'(by simp)
  | _ => ([0,2,2,2,0] : List (Fin 3))[j.val]'(by simp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem sharp : ∃ C : Finset (W 5), Trifferent C ∧
    ∀ i : Fin 5, Double C (fun _ => 0) i (i+1) := by
  let C := univ.image pentagon
  have test : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      ∃ j, Rainbow (pentagon a j) (pentagon b j) (pentagon c j) := by unfold Rainbow; decide +kernel
  refine ⟨C,?_,?_⟩
  · intro x hx y hy z hz xy xz yz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := mem_image.mp hz
    exact test a b c (mt (congrArg pentagon) xy) (mt (congrArg pentagon) xz)
      (mt (congrArg pentagon) yz)
  · have check : ∀ i : Fin 5, ∃ a b : Fin 10, (∃ j, pentagon a j ≠ pentagon b j) ∧
        hits (fun _ => 0) (pentagon a) = {i,i+1} ∧
        hits (fun _ => 0) (pentagon b) = {i,i+1} := by decide +kernel
    intro i
    obtain ⟨a,b,⟨j,diff⟩,ha,hb⟩ := check i
    exact ⟨pentagon a,mem_image_of_mem _ (mem_univ _),pentagon b,mem_image_of_mem _ (mem_univ _),
      fun eq => diff (congrFun eq j),ha,hb⟩

end Contact399.TwoHit
