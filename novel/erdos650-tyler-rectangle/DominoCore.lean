import OuterTwoCutReplay

/-! # Two-phase cluster pruning: the shared-edge domino
The seven rows in two middle-double rectangles sharing exactly one middle
edge form one small closed cluster. The two outer collision ledgers have
only 22 nontrivial equations. A finite prefix search with signed certificates
proves at most four collision pairs; hence the cluster needs sixteen marks.

Method inspiration: Wu–Peng, Brown–Erdős–Sós (10,8), Hexagon 2612.07701v1,
donor MIT repository zxcipo753/brown-erdos-sos-ten-eight-three-sixteenths
at bb00f2d3688d745272f74887b9dcff643ab083ab. This is a new window-specific
certificate, not their proof or an independent replay of their repository. -/
namespace Tyler650.Domino
open Finset Tyler650.WindowSymmetry Tyler650.ThreeMiddle

abbrev V := ℤ×ℤ×ℤ×ℤ
def vz : V := (0,0,0,0)
def va (a b : V) : V := (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)
def vm (n : ℤ) (a : V) : V := (n*a.1,n*a.2.1,n*a.2.2.1,n*a.2.2.2)
def vs (a b : V) : V := va a (vm (-1) b)
def ev (v x : V) : ℤ := v.1*x.1+v.2.1*x.2.1+v.2.2.1*x.2.2.1+v.2.2.2*x.2.2.2
theorem ev_zero (x : V) : ev vz x=0 := by simp [ev,vz]
theorem ev_add (a b x : V) : ev (va a b) x=ev a x+ev b x := by simp [ev,va]; ring
theorem ev_mul (n : ℤ) (a x : V) : ev (vm n a) x=n*ev a x := by simp [ev,vm]; ring
theorem ev_sub (a b x : V) : ev (vs a b) x=ev a x-ev b x := by
  rw [vs,ev_add,ev_mul]
  ring

def edge : Fin 7 → Fin 3×Fin 3 := ![(0,0),(1,0),(0,1),(1,1),(2,0),(0,2),(2,2)]
def af : Fin 3→V := ![(0,0,0,0),(1,0,0,0),(0,1,0,0)]
def bf : Fin 3→V := ![(0,0,0,0),(0,0,1,0),(0,0,0,1)]
def A (i : Fin 7) : V := af (edge i).1
def B (i : Fin 7) : V := bf (edge i).2
def D (i : Fin 7) : V := vs (B i) (A i)
def L (i : Fin 7) : V := vs (vm 2 (A i)) (B i)
def R (i : Fin 7) : V := vs (vm 2 (B i)) (A i)
def outer (side : Bool) (i : Fin 7) : V := if side then R i else L i

structure Choice where
  side : Bool
  i : Fin 7
  j : Fin 7
  deriving DecidableEq

def choices : List Choice := [
  ⟨false,0,3⟩,
  ⟨false,0,6⟩,
  ⟨false,1,2⟩,
  ⟨false,1,5⟩,
  ⟨false,1,6⟩,
  ⟨false,2,4⟩,
  ⟨false,2,6⟩,
  ⟨false,3,4⟩,
  ⟨false,3,5⟩,
  ⟨false,3,6⟩,
  ⟨false,4,5⟩,
  ⟨true,0,3⟩,
  ⟨true,0,6⟩,
  ⟨true,1,2⟩,
  ⟨true,1,5⟩,
  ⟨true,1,6⟩,
  ⟨true,2,4⟩,
  ⟨true,2,6⟩,
  ⟨true,3,4⟩,
  ⟨true,3,5⟩,
  ⟨true,3,6⟩,
  ⟨true,4,5⟩
]
def choiceAt (c : ℕ) : Choice := (choices[c]?).getD ⟨false,0,0⟩
def formAt (c : ℕ) : V := vs (outer (choiceAt c).side (choiceAt c).i)
  (outer (choiceAt c).side (choiceAt c).j)

theorem choices_complete : ∀ s : Bool, ∀ i j : Fin 7, i < j →
    (edge i).1≠(edge j).1 → (edge i).2≠(edge j).2 →
    ∃ c ∈ range 22, choiceAt c=⟨s,i,j⟩ := by decide +kernel

structure Cert where
  terms : List (ℕ×ℤ)
  i : Fin 7
  j : Fin 7
  scale : ℤ
  deriving DecidableEq

def groups : List (List Cert) := [
  [],
  [],
  [⟨[(0,1),(2,(-1))],0,1,(-4)⟩],
  [⟨[(1,(-1)),(3,(-1))],1,6,2⟩,
    ⟨[(2,(-1)),(3,1)],2,5,(-1)⟩],
  [⟨[(3,(-1)),(4,1)],0,4,(-2)⟩,
    ⟨[(1,(-1)),(4,1)],0,1,2⟩],
  [⟨[(0,1),(5,(-1))],3,4,2⟩,
    ⟨[(2,1),(5,1)],1,4,(-2)⟩],
  [⟨[(5,(-1)),(6,1)],0,5,(-1)⟩,
    ⟨[(1,(-1)),(6,1)],0,2,1⟩,
    ⟨[(0,1),(4,(-1)),(6,1)],0,1,(-4)⟩,
    ⟨[(0,1),(3,1),(6,1)],0,6,(-2)⟩],
  [⟨[(0,(-1)),(7,(-1))],0,4,2⟩,
    ⟨[(2,(-1)),(7,1)],2,4,(-2)⟩,
    ⟨[(5,(-1)),(7,1)],0,1,2⟩,
    ⟨[(3,1),(6,(-1)),(7,1)],0,1,4⟩,
    ⟨[(4,(-1)),(6,(-1)),(7,1)],0,6,2⟩],
  [⟨[(6,(-1)),(8,(-1))],3,6,2⟩,
    ⟨[(3,1),(8,(-1))],0,2,(-1)⟩,
    ⟨[(0,1),(8,1)],0,5,(-1)⟩,
    ⟨[(4,(-1)),(5,1),(8,1)],0,2,2⟩,
    ⟨[(1,(-1)),(7,(-1)),(8,1)],0,4,4⟩,
    ⟨[(4,(-1)),(7,1),(8,1)],0,3,2⟩,
    ⟨[(1,(-1)),(5,1),(8,1)],0,3,2⟩,
    ⟨[(2,1),(4,(-1)),(8,(-1))],3,6,2⟩,
    ⟨[(1,1),(2,(-1)),(8,1)],2,6,(-2)⟩],
  [⟨[(4,1),(9,(-1))],0,2,(-1)⟩,
    ⟨[(7,1),(9,(-1))],0,5,1⟩,
    ⟨[(8,(-1)),(9,1)],0,4,(-2)⟩,
    ⟨[(6,(-1)),(9,1)],0,1,2⟩,
    ⟨[(1,1),(2,(-1)),(9,(-1))],0,1,(-4)⟩,
    ⟨[(0,1),(3,1),(9,1)],1,6,(-2)⟩,
    ⟨[(1,(-1)),(5,1),(9,(-1))],1,6,2⟩],
  [⟨[(1,1),(10,(-1))],0,4,(-4)⟩,
    ⟨[(3,(-1)),(10,1)],1,4,2⟩,
    ⟨[(4,(-1)),(10,(-1))],1,5,2⟩,
    ⟨[(5,(-1)),(10,(-1))],2,5,1⟩,
    ⟨[(0,(-1)),(9,(-1)),(10,1)],0,4,4⟩,
    ⟨[(2,(-1)),(9,(-1)),(10,1)],1,4,4⟩,
    ⟨[(6,1),(7,1),(10,1)],3,6,(-2)⟩,
    ⟨[(0,(-1)),(6,1),(10,1)],3,5,(-2)⟩,
    ⟨[(2,(-1)),(6,(-1)),(10,(-1))],1,5,2⟩,
    ⟨[(2,1),(8,(-1)),(10,1)],2,4,2⟩],
  [⟨[(0,(-2)),(11,(-1))],0,1,3⟩,
    ⟨[(2,(-2)),(11,(-1))],0,1,(-5)⟩],
  [⟨[(10,(-2)),(12,(-1))],0,4,(-5)⟩,
    ⟨[(1,(-2)),(12,(-1))],0,4,3⟩,
    ⟨[(3,(-8)),(5,(-2)),(11,1),(12,(-4))],0,1,(-15)⟩,
    ⟨[(3,(-6)),(6,(-2)),(11,1),(12,(-4))],0,1,(-11)⟩,
    ⟨[(3,(-8)),(7,(-2)),(11,1),(12,(-4))],0,1,(-19)⟩,
    ⟨[(4,(-8)),(5,6),(11,(-3)),(12,(-4))],0,1,(-19)⟩,
    ⟨[(4,2),(8,6),(11,(-3)),(12,4)],0,1,13⟩,
    ⟨[(5,2),(8,8),(11,(-5)),(12,4)],0,1,11⟩,
    ⟨[(6,(-8)),(7,6),(11,1),(12,(-4))],0,1,13⟩],
  [⟨[(11,(-1)),(13,1)],0,1,(-2)⟩,
    ⟨[(0,(-2)),(13,(-1))],0,1,5⟩,
    ⟨[(2,(-2)),(13,(-1))],0,1,(-3)⟩,
    ⟨[(3,8),(5,2),(12,4),(13,(-1))],0,1,17⟩],
  [⟨[(11,1),(14,(-1))],3,5,(-2)⟩,
    ⟨[(13,1),(14,(-1))],2,5,(-2)⟩,
    ⟨[(3,(-2)),(14,(-1))],0,1,(-3)⟩,
    ⟨[(2,2),(8,2),(14,1)],0,1,7⟩,
    ⟨[(4,(-2)),(12,(-4)),(14,3)],0,1,(-7)⟩,
    ⟨[(6,2),(7,(-2)),(14,1)],0,1,(-5)⟩],
  [⟨[(14,1),(15,(-1))],0,4,(-1)⟩,
    ⟨[(12,1),(15,(-1))],0,1,1⟩,
    ⟨[(4,(-1)),(15,(-2))],0,5,(-3)⟩,
    ⟨[(3,(-8)),(5,(-2)),(13,1),(15,(-4))],0,1,(-13)⟩,
    ⟨[(7,2),(8,8),(13,(-5)),(15,4)],0,1,21⟩,
    ⟨[(1,1),(8,1),(15,1)],3,4,(-1)⟩,
    ⟨[(8,1),(11,(-1)),(15,1)],2,6,1⟩,
    ⟨[(1,(-8)),(7,6),(13,(-3)),(15,(-4))],0,1,19⟩,
    ⟨[(3,(-8)),(5,(-2)),(11,1),(15,(-4))],0,1,(-11)⟩,
    ⟨[(3,(-8)),(7,(-2)),(13,1),(15,(-4))],0,1,(-17)⟩,
    ⟨[(5,2),(8,8),(13,(-5)),(15,4)],0,1,17⟩,
    ⟨[(9,10),(10,6),(13,(-5)),(15,8)],0,1,17⟩],
  [⟨[(13,(-1)),(16,(-1))],1,4,(-1)⟩,
    ⟨[(12,1),(16,1)],2,6,2⟩,
    ⟨[(5,1),(16,2)],0,2,(-3)⟩,
    ⟨[(6,(-1)),(10,1),(16,(-4))],0,2,7⟩,
    ⟨[(7,2),(11,3),(16,4)],0,1,7⟩,
    ⟨[(11,1),(15,1),(16,1)],0,6,2⟩,
    ⟨[(0,(-8)),(1,2),(14,1),(16,4)],0,1,15⟩,
    ⟨[(2,(-8)),(4,2),(14,1),(16,4)],0,1,(-13)⟩,
    ⟨[(7,2),(8,6),(14,3),(16,4)],0,1,13⟩,
    ⟨[(4,(-1)),(8,1),(16,(-2))],0,2,5⟩,
    ⟨[(0,(-6)),(1,2),(15,1),(16,3)],0,1,11⟩,
    ⟨[(0,(-8)),(4,2),(14,1),(16,4)],0,1,19⟩,
    ⟨[(0,(-6)),(6,2),(14,1),(16,4)],0,1,11⟩,
    ⟨[(0,8),(10,2),(14,1),(16,(-4))],0,1,(-17)⟩,
    ⟨[(1,(-2)),(2,8),(14,(-1)),(16,(-4))],0,1,17⟩,
    ⟨[(1,(-6)),(7,8),(14,(-3)),(16,4)],0,1,19⟩,
    ⟨[(1,2),(8,8),(14,5),(16,4)],0,1,11⟩,
    ⟨[(7,4),(8,6),(15,3),(16,5)],0,1,17⟩],
  [⟨[(16,1),(17,(-1))],0,5,(-2)⟩,
    ⟨[(6,2),(17,1)],0,4,(-3)⟩,
    ⟨[(12,1),(17,(-1))],0,2,2⟩,
    ⟨[(1,4),(5,(-3)),(17,2)],0,2,(-7)⟩,
    ⟨[(11,1),(15,(-1)),(17,1)],0,1,2⟩,
    ⟨[(1,(-2)),(9,2),(15,(-1)),(17,1)],0,1,5⟩,
    ⟨[(3,(-6)),(9,(-2)),(13,(-3)),(17,(-4))],0,1,(-13)⟩,
    ⟨[(5,(-6)),(9,8),(15,3),(17,1)],0,1,13⟩,
    ⟨[(7,10),(10,8),(13,(-1)),(17,4)],0,1,21⟩,
    ⟨[(8,10),(10,(-2)),(15,(-1)),(17,5)],0,1,21⟩,
    ⟨[(0,(-8)),(1,2),(14,(-3)),(17,4)],0,1,19⟩,
    ⟨[(3,(-8)),(5,(-2)),(11,(-3)),(17,(-4))],0,1,(-19)⟩,
    ⟨[(7,2),(8,8),(11,(-1)),(17,4)],0,1,19⟩,
    ⟨[(7,2),(8,6),(14,(-1)),(17,4)],0,1,17⟩],
  [⟨[(7,(-1)),(18,(-2))],0,2,3⟩,
    ⟨[(16,1),(18,(-1))],0,1,1⟩,
    ⟨[(15,(-1)),(18,(-1))],3,6,(-2)⟩,
    ⟨[(11,1),(18,1)],0,4,1⟩,
    ⟨[(14,1),(17,(-1)),(18,1)],0,1,(-2)⟩,
    ⟨[(5,2),(13,3),(18,4)],0,1,(-7)⟩,
    ⟨[(12,1),(14,(-1)),(18,(-1))],0,3,2⟩,
    ⟨[(13,(-1)),(17,(-1)),(18,(-1))],3,6,(-2)⟩,
    ⟨[(3,(-1)),(13,(-1)),(18,(-1))],4,5,1⟩,
    ⟨[(4,1),(13,1),(18,1)],0,6,(-1)⟩,
    ⟨[(0,1),(6,(-1)),(18,(-1))],1,6,1⟩,
    ⟨[(3,2),(17,1),(18,(-1))],0,1,5⟩,
    ⟨[(6,(-1)),(12,(-1)),(18,(-1))],3,5,(-1)⟩,
    ⟨[(0,(-8)),(1,2),(14,1),(18,4)],0,1,11⟩,
    ⟨[(0,(-8)),(1,2),(17,1),(18,3)],0,1,13⟩,
    ⟨[(2,(-8)),(4,2),(14,1),(18,4)],0,1,(-17)⟩,
    ⟨[(3,(-6)),(5,(-2)),(12,(-3)),(18,(-1))],0,1,(-11)⟩],
  [⟨[(8,2),(19,1)],0,1,3⟩,
    ⟨[(11,(-1)),(19,(-1))],0,5,(-2)⟩,
    ⟨[(13,(-1)),(19,(-1))],1,5,(-2)⟩,
    ⟨[(14,(-1)),(19,1)],0,2,(-2)⟩,
    ⟨[(9,2),(17,4),(19,(-3))],0,1,7⟩,
    ⟨[(15,(-1)),(16,1),(19,1)],0,2,(-4)⟩,
    ⟨[(0,(-2)),(3,2),(19,1)],0,1,7⟩,
    ⟨[(12,(-1)),(18,(-1)),(19,1)],0,4,(-2)⟩,
    ⟨[(15,(-1)),(17,(-1)),(19,1)],0,6,(-2)⟩,
    ⟨[(17,1),(18,(-1)),(19,(-1))],0,3,2⟩,
    ⟨[(0,8),(9,(-2)),(18,(-4)),(19,(-1))],0,1,(-15)⟩,
    ⟨[(2,10),(4,(-2)),(18,(-4)),(19,(-1))],0,1,21⟩,
    ⟨[(3,6),(5,(-2)),(18,(-4)),(19,3)],0,1,13⟩,
    ⟨[(5,(-1)),(15,(-2)),(19,2)],0,2,(-5)⟩,
    ⟨[(0,(-6)),(1,(-2)),(15,(-4)),(19,3)],0,1,13⟩,
    ⟨[(0,10),(1,(-2)),(16,(-4)),(19,(-1))],0,1,(-19)⟩,
    ⟨[(0,10),(4,(-2)),(18,(-4)),(19,(-1))],0,1,(-19)⟩,
    ⟨[(2,(-6)),(4,(-2)),(12,(-4)),(19,3)],0,1,(-19)⟩,
    ⟨[(2,10),(4,(-2)),(16,(-4)),(19,(-1))],0,1,17⟩,
    ⟨[(2,8),(9,(-2)),(18,(-4)),(19,(-1))],0,1,17⟩,
    ⟨[(3,(-10)),(5,(-2)),(12,(-4)),(19,(-1))],0,1,(-19)⟩,
    ⟨[(3,8),(6,(-2)),(18,(-4)),(19,3)],0,1,17⟩,
    ⟨[(4,6),(5,(-10)),(18,(-8)),(19,3)],0,1,17⟩],
  [⟨[(9,(-2)),(20,(-1))],1,4,3⟩,
    ⟨[(15,(-1)),(20,1)],0,2,(-2)⟩,
    ⟨[(19,1),(20,(-1))],0,4,(-1)⟩,
    ⟨[(17,1),(20,(-1))],0,1,1⟩,
    ⟨[(18,(-1)),(20,1)],0,5,2⟩,
    ⟨[(4,(-4)),(7,3),(20,(-2))],0,2,7⟩,
    ⟨[(12,1),(13,(-1)),(20,(-1))],0,1,2⟩,
    ⟨[(11,(-1)),(16,(-1)),(20,(-1))],2,6,(-2)⟩,
    ⟨[(12,1),(14,(-1)),(20,1)],2,6,2⟩,
    ⟨[(2,(-6)),(6,2),(14,(-3)),(20,4)],0,1,(-13)⟩,
    ⟨[(4,(-2)),(6,2),(12,(-1)),(20,1)],0,1,(-5)⟩,
    ⟨[(4,6),(6,(-8)),(16,(-3)),(20,(-1))],0,1,13⟩,
    ⟨[(7,2),(8,8),(11,(-1)),(20,4)],0,1,15⟩,
    ⟨[(7,8),(10,6),(14,(-1)),(20,4)],0,1,13⟩,
    ⟨[(8,(-8)),(10,2),(16,(-1)),(20,(-3))],0,1,(-13)⟩,
    ⟨[(2,(-2)),(10,2),(20,1)],1,4,5⟩,
    ⟨[(7,2),(8,8),(13,(-1)),(20,4)],0,1,17⟩],
  [⟨[(1,(-2)),(21,(-1))],0,4,5⟩,
    ⟨[(10,(-2)),(21,(-1))],0,4,(-3)⟩,
    ⟨[(12,(-1)),(21,1)],0,4,(-2)⟩,
    ⟨[(17,1),(21,(-1))],2,4,2⟩,
    ⟨[(16,1),(21,1)],2,5,2⟩,
    ⟨[(14,1),(21,(-1))],1,4,1⟩,
    ⟨[(3,(-4)),(15,(-1)),(21,(-1))],0,1,(-7)⟩,
    ⟨[(11,(-1)),(20,(-1)),(21,1)],0,4,(-2)⟩,
    ⟨[(13,(-1)),(20,(-1)),(21,1)],1,4,(-2)⟩,
    ⟨[(15,(-1)),(19,(-1)),(21,1)],3,6,(-2)⟩,
    ⟨[(5,(-1)),(15,(-1)),(21,1)],1,2,(-1)⟩,
    ⟨[(7,(-1)),(15,(-1)),(21,1)],0,3,(-1)⟩,
    ⟨[(2,8),(6,(-2)),(18,(-5)),(21,(-1))],0,1,21⟩,
    ⟨[(3,8),(9,(-2)),(18,(-1)),(21,3)],0,1,13⟩,
    ⟨[(4,8),(6,(-10)),(19,(-5)),(21,4)],0,1,21⟩,
    ⟨[(5,8),(9,(-6)),(19,1),(21,(-4))],0,1,(-13)⟩,
    ⟨[(9,2),(13,(-1)),(21,1)],1,4,(-5)⟩,
    ⟨[(2,10),(4,(-4)),(20,(-5)),(21,3)],0,1,17⟩,
    ⟨[(3,(-8)),(5,2),(11,(-1)),(21,(-4))],0,1,(-17)⟩]
]
def groupAt (i : ℕ) : List Cert := (groups[i]?).getD []
def sumV : List (ℕ×ℤ)→V
  | [] => vz
  | p::ps => va (vm p.2 (formAt p.1)) (sumV ps)
def Cert.Valid (c : Cert) : Prop :=
  c.scale≠0 ∧ c.i≠c.j ∧ (∀ p∈c.terms, p.1<22) ∧
    sumV c.terms=vm c.scale (vs (D c.i) (D c.j))
instance (c : Cert) : Decidable c.Valid := by unfold Cert.Valid; infer_instance

theorem groups_valid : ∀ g∈groups, ∀ c∈g, c.Valid := by decide +kernel

theorem group_valid {i : ℕ} {c : Cert} (hc : c∈groupAt i) : c.Valid := by
  cases he : groups[i]? with
  | none => simp [groupAt,he] at hc
  | some g =>
    have hg : g∈groups := List.mem_of_getElem? he
    have hc' : c∈g := by simpa [groupAt,he] using hc
    exact groups_valid g hg c hc'

theorem ev_sum_zero (x : V) (ts : List (ℕ×ℤ))
    (h : ∀ p∈ts, ev (formAt p.1) x=0) : ev (sumV ts) x=0 := by
  induction ts with
  | nil => exact ev_zero x
  | cons p ps ih =>
    rw [sumV,ev_add,ev_mul,h p (by simp),ih (fun q hq => h q (by simp [hq]))]
    ring

theorem cert_sound (x : V) {c : Cert} (hc : c.Valid)
    (hD : Function.Injective fun i : Fin 7 => ev (D i) x)
    (h : ∀ p∈c.terms, ev (formAt p.1) x=0) : False := by
  have hz := ev_sum_zero x c.terms h
  rw [hc.2.2.2,ev_mul,ev_sub] at hz
  have he := (mul_eq_zero.mp hz).resolve_left hc.1
  exact hc.2.1 (hD (sub_eq_zero.mp he))

def safeNext (xs : List ℕ) (i : ℕ) : Bool :=
  !(groupAt i).any (fun c => c.terms.all (fun p => (xs++[i]).contains p.1))
def next (xs : List ℕ) : List (List ℕ) :=
  ((List.range 22).filter fun i => (xs.all fun j => decide (j < i)) && safeNext xs i).map
    (fun i => xs++[i])
def enumerate : ℕ→List (List ℕ)
  | 0 => [[]]
  | n+1 => (enumerate n).flatMap next

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem coverage : enumerate 5=[] := by decide +kernel

theorem safe_of_zero (x : V) (hD : Function.Injective fun i : Fin 7 => ev (D i) x)
    (xs : List ℕ) (i : ℕ) (h : ∀ j∈xs++[i], ev (formAt j) x=0) :
    safeNext xs i=true := by
  unfold safeNext
  cases he : (groupAt i).any (fun c => c.terms.all (fun p => (xs++[i]).contains p.1)) with
  | false => rfl
  | true =>
    obtain ⟨c,hc,ht⟩ := List.any_eq_true.mp he
    exfalso
    apply cert_sound x (group_valid hc) hD
    intro p hp
    have hh := List.all_eq_true.mp ht p hp
    exact h p.1 (List.contains_iff_mem.mp hh)

theorem enum_complete (x : V) (hD : Function.Injective fun i : Fin 7 => ev (D i) x)
    (f : ℕ→ℕ) (hr : ∀ i<5, f i<22)
    (hz : ∀ i<5, ev (formAt (f i)) x=0)
    (hm : ∀ i j : ℕ, i < j → j<5 → f i < f j) :
    ∀ n≤5, (List.range n).map f∈enumerate n := by
  intro n
  induction n with
  | zero => simp [enumerate]
  | succ n ih =>
    intro hn
    rw [enumerate,List.range_succ,List.map_append,List.map_singleton]
    apply List.mem_flatMap.mpr
    refine ⟨(List.range n).map f,ih (by omega),?_⟩
    unfold next
    apply List.mem_map.mpr
    refine ⟨f n,List.mem_filter.mpr ⟨List.mem_range.mpr (hr n (by omega)),?_⟩,rfl⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      exact decide_eq_true (hm i n (List.mem_range.mp hi) (by omega))
    · apply safe_of_zero x hD
      intro j hj
      rcases List.mem_append.mp hj with h|h
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        exact hz i (by have := List.mem_range.mp hi; omega)
      · simp only [List.mem_singleton] at h
        rw [h]
        exact hz n (by omega)

def zeroSet (x : V) : Finset ℕ := (range 22).filter fun i => ev (formAt i) x=0

theorem zeroSet_cap (x : V) (hD : Function.Injective fun i : Fin 7 => ev (D i) x) :
    (zeroSet x).card≤4 := by
  classical
  by_contra! hn
  obtain ⟨U,hU,hCard⟩ := exists_subset_card_eq (show 5≤(zeroSet x).card by omega)
  let e := U.orderEmbOfFin hCard
  let f : ℕ→ℕ := fun i => if hi : i<5 then e ⟨i,hi⟩ else 0
  have hmem (i : ℕ) (hi : i<5) : f i∈zeroSet x := by
    simp only [f,dif_pos hi]
    exact hU (U.orderEmbOfFin_mem hCard _)
  have hr (i : ℕ) (hi : i<5) : f i<22 := mem_range.mp (mem_filter.mp (hmem i hi)).1
  have hz (i : ℕ) (hi : i<5) : ev (formAt (f i)) x=0 := (mem_filter.mp (hmem i hi)).2
  have hm (i j : ℕ) (hij : i < j) (hj : j<5) : f i < f j := by
    have hi : i<5 := by omega
    simp only [f,dif_pos hi,dif_pos hj]
    exact e.strictMono hij
  have hh := enum_complete x hD f hr hz hm 5 le_rfl
  rw [coverage] at hh
  simp at hh

def unorderedColl (f : Fin 7→ℤ) : Finset (Fin 7×Fin 7) :=
  (univ ×ˢ univ).filter fun p => p.1 < p.2 ∧ f p.1=f p.2

/-- Each nonrepresentative of an image fibre pays a distinct unordered collision. -/
theorem image_deficit (f : Fin 7→ℤ) :
    7≤(univ.image f).card+(unorderedColl f).card := by
  classical
  let U : Finset (Fin 7) := univ
  let B := U.filter fun i => ∃ j : Fin 7, j < i ∧ f j=f i
  let G := U\B
  let j : Fin 7→Fin 7 := fun i => if hi : i∈B then Classical.choose (mem_filter.mp hi).2 else 0
  have hj (i : Fin 7) (hi : i∈B) : j i < i ∧ f (j i)=f i := by
    simp only [j,dif_pos hi]
    exact Classical.choose_spec (mem_filter.mp hi).2
  have hB : B.card≤(unorderedColl f).card := by
    apply card_le_card_of_injOn (fun i => (j i,i))
    · intro i hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hj i hi⟩
    · intro i hi k hk he
      exact congrArg Prod.snd he
  have hG : G.card≤(U.image f).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      exact mem_image.mpr ⟨i,(mem_sdiff.mp hi).1,rfl⟩
    · intro i hi k hk he
      by_contra! hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,i,h,he⟩)
      · exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,k,h,he.symm⟩)
  have hsub : B⊆U := fun i hi => (mem_filter.mp hi).1
  have hsum := card_sdiff_add_card_eq_card hsub
  change G.card+B.card=U.card at hsum
  have hu : U.card=7 := by simp [U]
  change 7≤(U.image f).card+(unorderedColl f).card
  omega

theorem coll_has_choice (x : V) (hD : Function.Injective fun i : Fin 7 => ev (D i) x)
    (s : Bool) {p : Fin 7×Fin 7}
    (hp : p∈unorderedColl (fun i => ev (outer s i) x)) :
    ∃ c∈zeroSet x, choiceAt c=⟨s,p.1,p.2⟩ := by
  obtain ⟨_,hlt,he⟩ := mem_filter.mp hp
  have h1 : (edge p.1).1≠(edge p.2).1 := by
    intro hh
    have hA : A p.1=A p.2 := by simp [A,hh]
    have hEq : ev (D p.1) x=ev (D p.2) x := by
      cases s <;> simp [outer,L,R,ev_sub,ev_mul,hA] at he <;>
        simp [D,ev_sub,hA] <;> linarith
    exact (ne_of_lt hlt) (hD hEq)
  have h2 : (edge p.1).2≠(edge p.2).2 := by
    intro hh
    have hB : B p.1=B p.2 := by simp [B,hh]
    have hEq : ev (D p.1) x=ev (D p.2) x := by
      cases s <;> simp [outer,L,R,ev_sub,ev_mul,hB] at he <;>
        simp [D,ev_sub,hB] <;> linarith
    exact (ne_of_lt hlt) (hD hEq)
  obtain ⟨c,hc,hEq⟩ := choices_complete s p.1 p.2 hlt h1 h2
  refine ⟨c,mem_filter.mpr ⟨hc,?_⟩,hEq⟩
  unfold formAt
  rw [hEq,ev_sub]
  exact sub_eq_zero.mpr he

theorem coll_le_zero_side (x : V) (hD : Function.Injective fun i : Fin 7 => ev (D i) x)
    (s : Bool) :
    (unorderedColl (fun i => ev (outer s i) x)).card≤
      ((zeroSet x).filter fun c => (choiceAt c).side=s).card := by
  classical
  let P := unorderedColl (fun i => ev (outer s i) x)
  let f : Fin 7×Fin 7→ℕ := fun p =>
    if hp : p∈P then Classical.choose (coll_has_choice x hD s hp) else 0
  have hf (p : Fin 7×Fin 7) (hp : p∈P) :
      f p∈zeroSet x ∧ choiceAt (f p)=⟨s,p.1,p.2⟩ := by
    simp only [f,dif_pos hp]
    exact Classical.choose_spec (coll_has_choice x hD s hp)
  apply card_le_card_of_injOn f
  · intro p hp
    exact mem_filter.mpr ⟨(hf p hp).1,by rw [(hf p hp).2]⟩
  · intro p hp q hq hh
    have he : (⟨s,p.1,p.2⟩:Choice)=⟨s,q.1,q.2⟩ := by
      rw [←(hf p hp).2,←(hf q hq).2,hh]
    exact Prod.ext (congrArg Choice.i he) (congrArg Choice.j he)

theorem domino_outer_bound (x : V)
    (hD : Function.Injective fun i : Fin 7 => ev (D i) x) :
    10≤(univ.image fun i : Fin 7 => ev (L i) x).card+
      (univ.image fun i : Fin 7 => ev (R i) x).card := by
  classical
  let Z := zeroSet x
  let ZL := Z.filter fun c => (choiceAt c).side=false
  let ZR := Z.filter fun c => (choiceAt c).side=true
  have hDis : Disjoint ZL ZR := disjoint_left.mpr (by
    intro c hl hr
    have h1 := (mem_filter.mp hl).2
    have h2 := (mem_filter.mp hr).2
    rw [h1] at h2
    contradiction)
  have hUnion : ZL∪ZR=Z := by
    ext c
    simp only [ZL,ZR,mem_union,mem_filter]
    cases (choiceAt c).side <;> simp
  have hSum : ZL.card+ZR.card=Z.card := by rw [←card_union_of_disjoint hDis,hUnion]
  have hZ : Z.card≤4 := zeroSet_cap x hD
  have hL := coll_le_zero_side x hD false
  have hR := coll_le_zero_side x hD true
  have hcL := image_deficit (fun i => ev (L i) x)
  have hcR := image_deficit (fun i => ev (R i) x)
  change (unorderedColl (fun i => ev (L i) x)).card ≤ ZL.card at hL
  change (unorderedColl (fun i => ev (R i) x)).card ≤ ZR.card at hR
  omega

#print axioms groups_valid
#print axioms coverage
#print axioms cert_sound
#print axioms zeroSet_cap
#print axioms image_deficit
#print axioms domino_outer_bound

end Tyler650.Domino
