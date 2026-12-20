module
public import Spider

/-!
# Prescribing zero in spiders with short and doubled legs

Number the hub 0, then each leg consecutively from its first vertex to its tip.
Each positive index identifies exactly one edge, to its parent. If the total
length is q, injectivity into 0,…,q makes the vertex labels a bijection.
The endpoints of each edge differ, so q distinct absolute differences fill
1,…,q. The labeling may depend on the prescribed vertex.
-/

@[expose] public section
namespace SpiderResult

/-- Balanced multiplicities, beginning with 1, 3, 11, 43. -/
def sizes : Nat → Nat
  | 0 => 1
  | t+1 => 4*sizes t-1

/-- The first vertex of each leg is the only one on it adjacent to the hub. -/
def first : List Nat → Nat → Bool
  | [], _ => false
  | n::ns, i => if i≤n then i==1 else first ns (i-n)

/-- Absolute label difference across the edge indexed by its child i. -/
def weight (ns : List Nat) (f : Nat → Nat) (i : Nat) :=
  let x := f (if first ns i then 0 else i-1)
  x-f i+(f i-x)

/-- Every prescribed vertex, including the hub, admits a graceful labeling
sending it to zero on the spider with the listed leg lengths. -/
def rotates (ns : List Nat) : Prop :=
  ∀ d, d≤ns.sum → ∃ f : Nat → Nat,
    ((∀ i, i≤ns.sum → f i≤ns.sum) ∧
     (∀ i j, i≤ns.sum → j≤ns.sum → f i=f j → i=j) ∧
     (∀ i j, 0<i → 0<j → i≤ns.sum → j≤ns.sum → weight ns f i=weight ns f j → i=j)) ∧
    f d=0

private theorem same (ns : List Nat) (i : Nat) : first ns i = Mixed.begins ns i := by
  induction ns generalizing i with
  | nil => rfl
  | cons n ns ih => simp [first, Mixed.begins, ih]

private theorem liftLabels (ns : List Nat) (h : Mixed.ZeroRotatable ns) : rotates ns := by
  simpa only [rotates, weight, same, Mixed.ZeroRotatable, Mixed.Graceful, Mixed.edge, Mixed.dist] using h

private theorem sizeEq (t : Nat) : sizes t = Patterson.balanced t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [sizes,Patterson.balanced,ih]

/-- All positive multiplicities of legs of lengths n and 2n. -/
theorem allMultiplicities (n p k : Nat) (hn : 0<n) (hp : 1≤p) (hk : 1≤k) :
    rotates (List.replicate p (2*n) ++ List.replicate k n) :=
  liftLabels _ (Patterson.allDoubledFree n p k hn hp hk)

/-- A logarithmic surplus of short legs suffices. -/
theorem logarithmic (n p k t : Nat) (hn : 0<n) (hp : 1≤p)
    (h : p≤4^t) (hk : p+t≤k) :
    rotates (List.replicate p (2*n) ++ List.replicate k n) := 
  liftLabels _ (Patterson.allDoubledLog n p k t hn hp h hk)

/-- Equal multiplicities suffice on an unbounded sequence. -/
theorem balanced (n t : Nat) (hn : 0<n) :
    t+1 ≤ sizes t ∧ rotates (List.replicate (sizes t) (2*n) ++ List.replicate (sizes t) n) := by
  rw [sizeEq]
  exact ⟨(Patterson.balancedFit t).1, liftLabels _ (Patterson.allDoubledBalanced n t hn)⟩

/-- For every prescribed excess t of doubled legs, one choice of
multiplicities works simultaneously for every positive base length. -/
theorem surplus (t : Nat) :
    ∃ k : Nat, 0<k ∧ 2*(k+t)+(k-1)<4^(t+1) ∧
      ∀ n : Nat, 0<n → rotates (List.replicate (k+t) (2*n) ++ List.replicate k n) := by
  obtain ⟨pos,small,_⟩ := Patterson.surplusFit t
  exact ⟨Patterson.shorts t,pos,small,fun n hn =>
    liftLabels _ (Patterson.allDoubledSurplus n t hn)⟩

end SpiderResult
