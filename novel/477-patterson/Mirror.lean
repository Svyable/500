import Blocks

/-!
Mirrored pairs of blocks. Vertices are the integers 0 through 2*k*n.
The hub is 0. Spokes go to the last vertex in each block. Each remaining
edge goes from block i to block 2*k-1-i. The two ends have independent
residues, numbered from 0. No individual graceful labeling is assumed.
-/
namespace Patterson.Mirror
open Rofa
set_option maxHeartbeats 4000000

abbrev Tile (n : Nat) := Fin (2*(n-1)) → Fin n × Fin n
abbrev Edges (k n : Nat) := Fin (2*k) ⊕ (Fin k × Fin (2*(n-1)))

variable {k n : Nat}

def Balanced (t : Tile n) : Prop :=
  (∀ d, (t d).1 ≠ (t d).2) ∧
  ∀ d e, (t d).1.val + (t e).2.val = (t d).2.val + (t e).1.val → d=e

def ends (T : Fin k → Tile n) : Edges k n → Nat × Nat
  | .inl j => (0,(j.val+1)*n)
  | .inr (i,d) =>
    (1+i.val*n+(T i d).1.val, 1+(2*k-1-i.val)*n+(T i d).2.val)

def cost (T : Fin k → Tile n) (e : Edges k n) :=
  gap (ends T e).1 (ends T e).2

/-- The vertex labels are the vertices themselves. There are
2*k + k*2*(n-1) = 2*k*n edges for n positive. -/
def Graceful (T : Fin k → Tile n) :=
  (∀ e, (ends T e).1 < (ends T e).2 ∧ (ends T e).2 ≤ 2*k*n) ∧
  ∀ e f, cost T e = cost T f → e=f

private theorem ordered (T : Fin k → Tile n) (hn : 0<n) (e : Edges k n) :
    (ends T e).1 < (ends T e).2 ∧ (ends T e).2 ≤ 2*k*n := by
  cases e with
  | inl j =>
    have := Nat.mul_le_mul_right n (show j.val+1≤2*k from j.isLt)
    simp only [ends]
    exact ⟨Nat.mul_pos (by omega) hn,this⟩
  | inr x =>
    obtain ⟨i,d⟩ := x
    have lo := apart (n:=n) (show i.val<2*k-1-i.val by omega)
    have hi := apart (n:=n) (show 2*k-1-i.val<2*k by omega)
    simp only [ends]
    omega

private theorem spoke (T : Fin k → Tile n) (j : Fin (2*k)) :
    cost T (.inl j)=(j.val+1)*n := by simp [cost,ends,gap]

private theorem inner (T : Fin k → Tile n) (i : Fin k) (d : Fin (2*(n-1))) :
    cost T (.inr (i,d)) =
    gap (i.val*n+(T i d).1.val) ((2*k-1-i.val)*n+(T i d).2.val) := by
  simp only [cost,ends,gap]; omega

private theorem different (T : Fin k → Tile n) (h : ∀ i, Balanced (T i))
    (j : Fin (2*k)) (i : Fin k) (d : Fin (2*(n-1))) :
    cost T (.inl j) ≠ cost T (.inr (i,d)) := by
  rw [spoke,inner]
  have lo := apart (n:=n) (show i.val<2*k-1-i.val by omega)
  unfold gap
  intro eq
  have t := near (i:=i.val+(j.val+1)) (j:=2*k-1-i.val) (n:=n)
    (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
  have z := congrArg (· * n) t
  rw [Nat.add_mul] at z
  exact (h i).1 d (Fin.ext (by omega))

theorem criterion (T : Fin k → Tile n) (hn : 0<n) :
    Graceful T ↔ ∀ i, Balanced (T i) := by
  constructor
  · intro h i
    constructor
    · intro d eq
      let j : Fin (2*k) := ⟨2*k-1-i.val-i.val-1,by omega⟩
      have a : (j.val+1)*n=(2*k-1-i.val)*n-i.val*n := by
        rw [show j.val+1=2*k-1-i.val-i.val by dsimp [j]; omega,Nat.sub_mul]
      have lo := apart (n:=n) (show i.val<2*k-1-i.val by omega)
      have bad := h.2 (.inl j) (.inr (i,d)) (by
        rw [spoke,inner,a,eq]; unfold gap; omega)
      cases bad
    · intro d e eq
      have same := h.2 (.inr (i,d)) (.inr (i,e)) (by
        rw [inner,inner]; unfold gap; omega)
      exact congrArg Prod.snd (Sum.inr.inj same)
  · intro h
    refine ⟨ordered T hn,?_⟩
    rintro (j | ⟨i,d⟩) (l | ⟨v,e⟩) eq
    · rw [spoke,spoke] at eq
      have := near (i:=j.val+1) (j:=l.val+1) (n:=n) (by omega) (by omega)
      rw [show j=l by apply Fin.ext; omega]
    · exact False.elim (different T h j v e eq)
    · exact False.elim (different T h l i d eq.symm)
    · rw [inner,inner] at eq
      have s (u : Fin k) : u.val*n+(2*k-1-u.val)*n=(2*k-1)*n := by
        rw [← Nat.add_mul,show u.val+(2*k-1-u.val)=2*k-1 by omega]
      have z := align ((s i).trans (s v).symm)
        (T i d).1.isLt (T i d).2.isLt (T v e).1.isLt (T v e).2.isLt eq
      rcases z with ⟨a,b⟩ | ⟨a,_⟩
      · have := Fin.ext a
        subst v
        rw [(h i).2 d e b]
      · omega

-- Left block to right block, with the second component's coordinates swapped.
def six (d : Fin 10) : Fin 6 × Fin 6 :=
  match d.val with
  | 0 => (0,4)
  | 1 => (0,5)
  | 2 => (2,5)
  | 3 => (3,1)
  | 4 => (3,5)
  | 5 => (4,0)
  | 6 => (5,0)
  | 7 => (1,2)
  | 8 => (5,2)
  | _ => (4,3)

theorem sixBalanced : Balanced (n:=6) six := by
  unfold Balanced
  decide +kernel

theorem mixedBouquet (k : Nat) : Graceful (k:=k) (n:=6) (fun _ => six) :=
  (criterion _ (by decide)).2 (fun _ => sixBalanced)

#print axioms criterion
#print axioms mixedBouquet
end Patterson.Mirror
