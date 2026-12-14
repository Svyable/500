import Dimension
set_option autoImplicit false
open Lean.Grind Dimension
attribute [local instance] Semiring.natCast
namespace CyclicDimension
variable {X K : Type} [Field K]

def Embeds {Y : Type} (T : X → X) (d : Y → Y → K) :=
  ∃ f : X → Y, (∀ x y, f x = f y → x = y) ∧ ∀ x y, d (f (T x)) (f (T y)) = d (f x) (f y)

theorem involution (T : X → X) (ht : ∀ x, T (T x) = x)
    (c : X → K) (hc : ∀ x y, c x = c y → x = y) : Embeds T (q (K := K)) := by
  refine ⟨fun x => (c x,c (T x)), fun x y e => hc x y (congrArg Prod.fst e),?_⟩
  intro x y
  simp only [q,ht]
  grind

theorem triple (T : X → X) (ht : ∀ x, T (T (T x)) = x)
    (c : X → K) (hc : ∀ x y, c x = c y → x = y) : Embeds T (r (K := K)) := by
  refine ⟨fun x => (c x,c (T x),c (T (T x))), fun x y e => hc x y (congrArg Prod.fst e),?_⟩
  intro x y
  simp only [r,ht]
  grind

def OnePole (T : X → X) := ∀ u v, T u = u → T v = v → u = v

variable [IsCharP K 0]
theorem necessary (T : X → X) (ht : ∀ x, T (T (T x)) = x)
    (moves : ∃ a, T a ≠ a) (pos : ∀ a b : P K, a ≠ b → q a b ≠ 0)
    (emb : Embeds T (q (K := K))) : OnePole T := by
  obtain ⟨a,ha⟩ := moves
  obtain ⟨f,inj,iso⟩ := emb
  intro u v hu hv
  have pole (x : X) (hx : T x = x) :
      q (f x) (f a) = q (f x) (f (T a)) ∧ q (f x) (f a) = q (f x) (f (T (T a))) := by
    have e := iso x a
    have g := iso x (T a)
    rw [hx] at e g
    exact ⟨e.symm,e.symm.trans g.symm⟩
  have e := iso (T (T a)) a
  rw [ht] at e
  have g : q (f a) (f (T (T a))) = q (f (T (T a))) (f a) := by unfold q; grind
  by_cases eq : f u = f v
  · exact inj u v eq
  exact False.elim (noPlane _ _ _ _ _ (e.trans g.symm) (iso a (T a)).symm
    (pole u hu).1 (pole u hu).2 (pole v hv).1 (pole v hv).2
    (pos _ _ (fun w => ha (inj _ _ w.symm))) eq)

def code (T : X → X) (n : X → Nat) (x : X) : Nat :=
  if n x ≤ n (T x) ∧ n x ≤ n (T (T x)) then 0 else n x + 1

theorem zeroSlot (T : X → X) (ht : ∀ x, T (T (T x)) = x) (n : X → Nat) (x : X) :
    code T n x = 0 ∨ code T n (T x) = 0 ∨ code T n (T (T x)) = 0 := by
  simp only [code,ht]
  split <;> split <;> split <;> omega

theorem decode (T : X → X) (ht : ∀ x, T (T (T x)) = x) (p : OnePole T)
    (n : X → Nat) (hn : ∀ x y, n x = n y → x = y) (x y : X)
    (a : code T n x = code T n y) (b : code T n (T x) = code T n (T y))
    (c : code T n (T (T x)) = code T n (T (T y))) : x = y := by
  have step (u v : X) (e : code T n u = code T n v) : u = v ∨ (n u ≤ n (T u) ∧ n v ≤ n (T v)) := by
    unfold code at e
    split at e <;> split at e
    · right; omega
    · omega
    · omega
    · left; apply hn; omega
  rcases step _ _ a with z|A
  · exact z
  rcases step _ _ b with z|B
  · simpa only [ht] using congrArg (fun w => T (T w)) z
  rcases step _ _ c with z|C
  · simpa only [ht] using congrArg T z
  simp only [ht] at C
  apply p <;> apply hn <;> omega

def proj (s a b c : K) : P K := (s*(a-b),a+b-2*c)

omit [IsCharP K 0] in
theorem isoProj (s a b c d e f : K) (hs : s*s=3) :
    q (proj s b c a) (proj s e f d) = q (proj s a b c) (proj s d e f) := by
  simp only [q,proj]
  grind

theorem projInj (s : K) (hs : s*s=3) (a b c d e f : Nat)
    (h : proj s a b c = proj s d e f)
    (z : a = 0 ∨ b = 0 ∨ c = 0) (w : d = 0 ∨ e = 0 ∨ f = 0) :
    a = d ∧ b = e ∧ c = f := by
  simp only [proj,Prod.mk.injEq] at h
  have ns : s ≠ 0 := by grind
  have eq : (a:K)-b = (d:K)-e := by
    have hh := cancel s (((a:K)-b)-(d-e:K)) (by grind) ns
    grind
  have h1 : ((a+e : Nat):K) = ((b+d : Nat):K) := by grind
  have h2 : ((a+f : Nat):K) = ((c+d : Nat):K) := by grind
  have x : a+e=b+d := by simpa using (IsCharP.natCast_ext_iff 0).mp h1
  have y : a+f=c+d := by simpa using (IsCharP.natCast_ext_iff 0).mp h2
  omega

theorem planar_iff (T : X → X) (ht : ∀ x, T (T (T x)) = x)
    (moves : ∃ a, T a ≠ a) (pos : ∀ a b : P K, a ≠ b → q a b ≠ 0)
    (n : X → Nat) (hn : ∀ x y, n x = n y → x = y) (s : K) (hs : s*s=3) :
    Embeds T (q (K := K)) ↔ OnePole T := by
  refine ⟨necessary T ht moves pos, fun p => ?_⟩
  let k := code T n
  refine ⟨fun x => proj s (k x) (k (T x)) (k (T (T x))), ?_, ?_⟩
  · intro x y e
    obtain ⟨u,v,w⟩ := projInj s hs _ _ _ _ _ _ e (zeroSlot T ht n x) (zeroSlot T ht n y)
    exact decode T ht p n hn x y u v w
  · intro x y
    simp only [ht]
    exact isoProj _ _ _ _ _ _ _ hs
