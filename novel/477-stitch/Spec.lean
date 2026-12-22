import Init
namespace Stitch
abbrev Edge := Nat × Nat
abbrev Edges := List Edge
def gap (x y : Nat) := x-y+(y-x)
def weight (f : Nat → Nat) (e : Edge) := gap (f e.1) (f e.2)
def Grace (n : Nat) (es : Edges) (f : Nat → Nat) :=
  (∀ e ∈ es, e.1 ≤ n ∧ e.2 ≤ n) ∧
  ((List.range (n+1)).map f).Perm (List.range (n+1)) ∧
  (es.map (weight f)).Perm (List.range' 1 n)

-- The sides have a+1 and b+1 vertices. An edge names its two local indices.
structure Tile where
  a : Nat
  b : Nat
  edges : Edges
  deriving Repr
def total (e : Edge) := e.1+e.2
def Good (T : Tile) :=
  (∀ e ∈ T.edges, e.1 ≤ T.a ∧ e.2 ≤ T.b) ∧
  (T.edges.map total).Perm (List.range (T.a+T.b+1))

def shift (a b : Nat) (e : Edge) : Edge := (a+e.1,b+e.2)
def join (S T : Tile) (i j : Nat) : Tile :=
  ⟨S.a+1+T.a,S.b+1+T.b,S.edges ++ (i,S.b+1+j)::T.edges.map (shift (S.a+1) (S.b+1))⟩
def flip (T : Tile) : Tile :=
  ⟨T.a,T.b,T.edges.map fun e => (T.a-e.1,T.b-e.2)⟩
def graph (T : Tile) := T.edges.map fun e => (e.1,T.a+1+e.2)
def lab (T : Tile) (i : Nat) := if i ≤ T.a then i else T.a+1+(T.a+T.b+1-i)

-- An arbitrary graceful graph occupies the middle interval. One new edge
-- goes from low vertex i to vertex x of the inserted graph.
def fill (T : Tile) (es : Edges) (i x : Nat) :=
  graph T ++ (i,T.a+T.b+2+x)::es.map (shift (T.a+T.b+2) (T.a+T.b+2))
def packed (T : Tile) (n : Nat) (f : Nat → Nat) (i : Nat) :=
  if i ≤ T.a then i else if i ≤ T.a+T.b+1 then lab T i+n+1
  else T.a+1+f (i-(T.a+T.b+2))

-- Insert k new high vertices after high rank y, each joined to low rank x.
def bump (y k j : Nat) := if j ≤ y then j else j+k
def fan (T : Tile) (x y k : Nat) : Tile :=
  ⟨T.a,T.b+k,(T.edges.map fun e => (e.1,bump y k e.2)) ++
    (List.range k).map fun j => (x,y+1+j)⟩
def Cut (T : Tile) (x y : Nat) :=
  x ≤ T.a ∧ y ≤ T.b ∧ ∀ e ∈ T.edges, (e.2 ≤ y ↔ total e ≤ x+y)

def Statement : Prop :=
  (∀ S T i j, Good S → Good T → i+j=S.a → j≤T.b → Good (join S T i j)) ∧
  (∀ T, Good T → Good (flip T)) ∧
  (∀ T x y k, Good T → Cut T x y → Good (fan T x y k)) ∧
  (∀ T, Good T → Grace (T.a+T.b+1) (graph T) (lab T)) ∧
  (∀ T n es f i x, Good T → Grace n es f → x≤n → i≤T.a →
    T.a+f x=i+n → Grace (T.a+T.b+n+2) (fill T es i x) (packed T n f))
end Stitch

namespace Stitch
-- (x,y,k) prescribes k leaves at x immediately after original high rank y.
abbrev Request := Nat × Nat × Nat
def Ready (T : Tile) (R : List Request) := ∀ r ∈ R, Cut T r.1 r.2.1
def after (y k : Nat) (r : Request) : Request :=
  (r.1,if y ≤ r.2.1 then r.2.1+k else r.2.1,r.2.2)
def grow (T : Tile) : List Request → Tile
  | [] => T
  | (x,y,k)::rs => grow (fan T x y k) (rs.map (after y k))
termination_by rs => rs.length
decreasing_by simp

def Batch : Prop := ∀ T rs, Good T → Ready T rs →
  Grace ((grow T rs).a+(grow T rs).b+1) (graph (grow T rs)) (lab (grow T rs))

-- Column c is a path H0,L0,H1,L1,...,Hq,Lq. Its coordinate order
-- reverses in odd columns. Connect consecutive columns at the first
-- row before b and at the last row thereafter.
def path : Nat → Tile
  | 0 => ⟨0,0,[(0,0)]⟩
  | q+1 => ⟨q+1,q+1,(path q).edges ++ [(q,q+1),(q+1,q+1)]⟩
def dir (q c t : Nat) := if c%2=0 then t else q-t
def column (q c : Nat) := if c%2=0 then path q else flip (path q)
def endrow (b q c : Nat) := if c<b then 0 else q
def strip (b q c : Nat) : Nat → Tile
  | 0 => column q c
  | k+1 => join (column q c) (strip b q (c+1) k)
      (dir q c (endrow b q c)) (dir q (c+1) (endrow b q c))
def grid (b q : Nat) := strip b q 0 (2*b)
def GridExtension : Prop := ∀ b q rs,
  (∀ r : Request, r ∈ rs → r.1=r.2.1 ∧ r.1≤q) →
  let T := grow (grid b q) rs
  Grace (T.a+T.b+1) (graph T) (lab T)
end Stitch

namespace Stitch
def width (b : Nat) := 2*b+1
def size (b q : Nat) := width b * (q+1)
def row (b q i : Nat) :=
  width b * dir q (i/(q+1)) (i%(q+1)) + i/(q+1)
def flat (b q : Nat) : Tile :=
  ⟨size b q - 1,size b q - 1,
    (grid b q).edges.map fun e => (row b q e.1,row b q e.2)⟩
def Transpose : Prop := ∀ b q,
  ((List.range (size b q)).map (row b q)).Perm (List.range (size b q)) ∧
  Good (flat b q) ∧
  ∀ x, x ≤ q → row b q x = width b * x
end Stitch

namespace Stitch
-- Before extension the high vertex with local index j has label 2m-1-j.
def liftRank (c i : Nat) := if i<c then i else i+1
def edits (m : Nat) (f : Nat → Nat) : List Nat :=
  (List.range (2*m)).filter fun i =>
    f i != liftRank (f (2*m)) (if i<m then i else 2*m-1-(i-m))
def added (b q x : Nat) :=
  (x,2*size b q)::graph (flat b q)
def Far : Prop := ∀ b q x f, Grace (2*size b q) (added b q x) f →
  let m := size b q
  let c := f (2*m)
  let d := width b
  (d ≤ c ∧ c+d ≤ m ∨ m+d ≤ c ∧ c+d ≤ 2*m) → b ≤ (edits m f).length
def Forced : Prop := ∀ b f, 0<b →
  Grace (2*size b 9) (added b 9 (width b*5)) f →
  0 < (edits (size b 9) f).length
end Stitch

namespace Stitch
def Repair : Prop := ∀ b q t, t≤q →
  ∃ f, Grace (2*size b q) (added b q (width b*t)) f

def Separation : Prop := ∀ b, 0<b →
  let m := size b 9
  let es := added b 9 (width b*5)
  Grace (2*m-1) (graph (flat b 9)) (lab (flat b 9)) ∧
  (∃ f, Grace (2*m) es f) ∧
  (∀ f, Grace (2*m) es f → 0<(edits m f).length)
end Stitch
