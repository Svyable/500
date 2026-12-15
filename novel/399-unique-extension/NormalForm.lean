import Boundary

/-! An explicit four-plane code at the unique normalized shape. -/
namespace TernaryDensity.Normal
open Plane
abbrev Label := Fin 4
abbrev Col := Fin 11
abbrev F := Fin 3

def g (a : Label) (i : Col) : F :=
  let s : F × F × F := match i.val with
    | 0 | 4 => (0,0,0)
    | 1 => (2,2,0)
    | 2 => (2,1,2)
    | 3 => (0,2,2)
    | 5 => (2,0,2)
    | 6 => (1,0,1)
    | 7 => (1,1,2)
    | 8 => (0,0,2)
    | 9 => (0,1,2)
    | _ => (0,0,1)
  match a.val with
  | 0 => 0
  | 1 => s.1
  | 2 => s.2.1
  | _ => s.2.2

def u (p : Point) (i : Col) : F :=
  match i.val with
  | 0 | 1 | 2 | 3 => p.1
  | 4 | 5 | 6 => p.2
  | 7 | 8 => p.1+p.2
  | _ => p.1-p.2

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 512
local instance (p : Point → Prop) [DecidablePred p] : Decidable (∀ x : Point, p x) :=
  decidable_of_iff (∀ x y, p (x,y)) ⟨fun h z => h z.1 z.2,fun h x y => h (x,y)⟩

theorem linear : ∀ x y i, u (diff x y) i = u x i - u y i := by decide

theorem inject (a : Label) (x : Point) (b : Label) (y : Point)
    (eq : word g u a x = word g u b y) : a = b ∧ x = y := by
  have zero : ∀ t : Label, g t 0 = 0 ∧ g t 4 = 0 := by decide
  have xy : x=y := by
    have s := congrFun eq 0
    have t := congrFun eq 4
    simp only [word,(zero a).1,(zero a).2,(zero b).1,(zero b).2] at s t
    have h : ∀ i j : F, 0+i=0+j → i=j := by decide
    exact Prod.ext (h _ _ s) (h _ _ t)
  subst y
  have h (i : Col) : g a i = g b i :=
    (show ∀ p q r : F, p+r=q+r → p=q by decide) _ _ _ (congrFun eq i)
  exact ⟨(show ∀ c d : Label, (∀ i, g c i = g d i) → c=d by decide) a b h,rfl⟩

private theorem table : ∀ (a b c : Label) (p q : Point),
    (a=b → p ≠ (0,0)) → (a=c → q ≠ (0,0)) → (b=c → p ≠ q) →
    ∃ i, g a i ≠ word g u b p i ∧ g a i ≠ word g u c q i ∧
      word g u b p i ≠ word g u c q i := by decide +kernel

theorem separated : Good g u (fun _ _ => true) := by
  intro a x b y c z _ _ _ xy xz yz
  have zro : ∀ i j : F, i-j=0 → i=j := by decide
  have same (d : Label) (v : Point) (h : word g u a x ≠ word g u d v)
      (e : a=d) (zero : diff v x = (0,0)) : False := by
    apply h
    rw [e, show v=x from Prod.ext (zro _ _ (Prod.mk.inj zero).1)
      (zro _ _ (Prod.mk.inj zero).2)]
  have other (e : b=c) (q : diff y x = diff z x) : False := by
    have cancel : ∀ i j k : F, i-k=j-k → i=j := by decide
    apply yz
    rw [e,show y=z from Prod.ext (cancel _ _ _ (Prod.mk.inj q).1) (cancel _ _ _ (Prod.mk.inj q).2)]
  obtain ⟨i,h,k,l⟩ := table a b c (diff y x) (diff z x) (same b y xy) (same c z xz) other
  have first : word g u a x i - u x i = g a i :=
    (show ∀ p q : F, p+q-q=p by decide) _ _
  have rest (d : Label) (v : Point) :
      word g u d v i - u x i = word g u d (diff v x) i := by
    unfold word
    rw [linear]
    exact (show ∀ p q r : F, p+q-r=p+(q-r) by decide) _ _ _
  refine ⟨i,?_,?_,?_⟩
  · intro e;apply h;rw [← first,e,rest]
  · intro e;apply k;rw [← first,e,rest]
  · intro e;apply l;rw [← rest,← rest,e]

/-- Thirty-six distinct words and trifference for every triple. -/
theorem thirty_six :
    (∀ a x b y, word g u a x = word g u b y → a=b ∧ x=y) ∧
    Good g u (fun _ _ => true) := ⟨inject,separated⟩

end TernaryDensity.Normal

#print axioms TernaryDensity.Normal.linear
#print axioms TernaryDensity.Normal.inject
#print axioms TernaryDensity.Normal.separated
#print axioms TernaryDensity.Normal.thirty_six
