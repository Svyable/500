import GraphCuts
import Sharp

namespace CutTwins.Graph
open CutTwins
set_option maxHeartbeats 6000000

/-- Literal ordinary edge mask and vertex colours, stored by vertex
addresses. One constructor at a fork (not two orientations). -/
inductive Painted : Tree → Type where
  | leaf : Nat → Painted .leaf
  | fork : Nat → Bool → Bool → Painted l → Painted r → Painted (.fork l r)

namespace Painted

def colourRoot : Painted t → Nat
  | .leaf c => c
  | .fork c _ _ _ _ => c

def mask : Painted t → Mask t
  | .leaf _ => .tip
  | .fork _ k h p q => .fork (mask p) (mask q) k h

def colour : {t : Tree} → Painted t → V t → Nat
  | _, .leaf c, .tip => c
  | _, .fork c _ _ _ _, .top => c
  | _, .fork _ _ _ p _, .left x => colour p x
  | _, .fork _ _ _ _ q, .right x => colour q x

@[simp] theorem colour_root (p : Painted t) : colour p (root t) = colourRoot p := by
  cases p <;> rfl

def cutBit (k : Bool) : Nat := if k then 0 else 1

def cuts : Painted t → Nat
  | .leaf _ => 0
  | .fork _ k h p q => (cuts p + cutBit k) + (cuts q + cutBit h)

def weight (w : Nat → Nat) : Painted t → Nat
  | .leaf c => w c
  | .fork c _ _ p q => w c * weight w p * weight w q

def Valid (m : Nat) : Painted t → Prop
  | .leaf c => c ≤ m
  | .fork c k h p q => c ≤ m ∧ Valid m p ∧ Valid m q ∧
      (k = true → colourRoot p = c) ∧ (h = true → colourRoot q = c)

theorem valid_of_graph (m : Nat) (p : Painted t)
    (range : ∀ x, colour p x ≤ m)
    (edges : ∀ x y, Adj (mask p) x y → colour p x = colour p y) : Valid m p := by
  induction p with
  | leaf c => exact range .tip
  | @fork l r c k h p q ip iq =>
    refine ⟨range .top, ip ?_ ?_, iq ?_ ?_, ?_, ?_⟩
    · exact fun x => range (.left x)
    · intro x y e
      exact edges _ _ (e.elim (Or.inl ∘ Up.left) (Or.inr ∘ Up.left))
    · exact fun x => range (.right x)
    · intro x y e
      exact edges _ _ (e.elim (Or.inl ∘ Up.right) (Or.inr ∘ Up.right))
    · intro e
      subst k
      simpa only [colour, colour_root] using
        (edges (.left (root l)) .top (Or.inl Up.leftRoot))
    · intro e
      subst h
      simpa only [colour, colour_root] using
        (edges (.right (root r)) .top (Or.inl Up.rightRoot))

theorem range_of_valid (p : Painted t) (h : Valid m p) (x : V t) : colour p x ≤ m := by
  induction p with
  | leaf => cases x; exact h
  | fork c k j p q ip iq =>
    cases x with
    | top => exact h.1
    | left x => exact ip h.2.1 x
    | right x => exact iq h.2.2.1 x

theorem eq_of_up (p : Painted t) (h : Valid m p) {x y : V t} (e : Up (mask p) x y) :
    colour p x = colour p y := by
  induction p with
  | leaf => cases e
  | @fork l r c k j p q ip iq =>
    change Up (.fork (mask p) (mask q) k j) x y at e
    cases e with
    | left e => exact ip h.2.1 e
    | right e => exact iq h.2.2.1 e
    | leftRoot => change colour p (root l) = c; rw [colour_root]; exact h.2.2.2.1 rfl
    | rightRoot => change colour q (root r) = c; rw [colour_root]; exact h.2.2.2.2 rfl

/-- Membership conditions for a painted mask are exactly colour range
and constancy on ordinary graph components. -/
theorem valid_iff (m : Nat) (p : Painted t) :
    Valid m p ↔ (∀ x, colour p x ≤ m) ∧
      (∀ x, colour p x = colour p (representative (mask p) x)) := by
  rw [← component_colour_iff]
  exact ⟨fun h => ⟨range_of_valid p h, fun _ _ e => e.elim
    (eq_of_up p h) (fun e => (eq_of_up p h e).symm)⟩,
    fun ⟨h,e⟩ => valid_of_graph m p h e⟩

/-- Reassemble the record of any ordinary edge mask and vertex colour map. -/
def fromGraph : {t : Tree} → Mask t → (V t → Nat) → Painted t
  | _, .tip, f => .leaf (f .tip)
  | _, .fork l r k h, f => .fork (f .top) k h
      (fromGraph l (fun x => f (.left x))) (fromGraph r (fun x => f (.right x)))

@[simp] theorem fromGraph_mask (m : Mask t) (f : V t → Nat) : mask (fromGraph m f) = m := by
  induction m with
  | tip => rfl
  | fork l r k h il ir => simp only [fromGraph, mask, il, ir]

@[simp] theorem fromGraph_colour (m : Mask t) (f : V t → Nat) (x : V t) :
    colour (fromGraph m f) x = f x := by
  induction m with
  | tip => cases x; rfl
  | fork l r k h il ir =>
    cases x with
    | top => rfl
    | left x => exact il _ x
    | right x => exact ir _ x

@[simp] theorem fromGraph_inverse (p : Painted t) : fromGraph (mask p) (colour p) = p := by
  induction p with
  | leaf => rfl
  | fork c k h p q ip iq => simp only [mask, fromGraph, colour, ip, iq]

end Painted

private theorem total_shift (n : Nat) (f : Nat → Nat) :
    CutTwins.total (n+1) f = f 0 + CutTwins.total n (fun i => f (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CutTwins.total, ih, CutTwins.total]
    omega

private theorem total_reverse (n : Nat) (f : Nat → Nat) :
    CutTwins.total n (fun i => f (n-i)) = CutTwins.total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_shift]
    have h : CutTwins.total n (fun i => f (n+1-(i+1))) =
        CutTwins.total n (fun i => f (n-i)) :=
      CutTwins.mapSum n (fun i hi => congrArg f (by omega))
    change f (n+1-0) + CutTwins.total n (fun i => f (n+1-(i+1))) = _
    rw [h, ih, Nat.sub_zero, CutTwins.total]
    omega

private theorem total_add (n : Nat) (f g : Nat → Nat) :
    CutTwins.total n (fun i => f i + g i) = CutTwins.total n f + CutTwins.total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CutTwins.total, CutTwins.total, CutTwins.total, ih]
    omega

private theorem total_scale (d n : Nat) (f : Nat → Nat) :
    CutTwins.total n (fun i => d * f i) = d * CutTwins.total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CutTwins.total, CutTwins.total, ih, Nat.mul_add]

private theorem convolution_comm (k : Nat) (f g : Nat → Nat) :
    CutTwins.total k (fun i => f i * g (k-i)) =
      CutTwins.total k (fun i => g i * f (k-i)) := by
  rw [← total_reverse k (fun i => g i * f (k-i))]
  apply CutTwins.mapSum
  intro i h
  rw [show k-(k-i)=i by omega, Nat.mul_comm]

/-- The same cut convolution, without counting the two written orientations
of an unordered fork as different edge deletions. -/
def orderedScore (m : Nat) (w : Nat → Nat) : Tree → Sig
  | .leaf => fun c k => if k = 0 then w c else 0
  | .fork l r => fun c k =>
      w c * CutTwins.total k (fun i =>
        edge m (orderedScore m w l) c i * edge m (orderedScore m w r) c (k-i))

/-- Number of redundant syntactic orientation choices in the original score. -/
def orientationFactor : Tree → Nat
  | .leaf => 1
  | .fork l r => 2 * (orientationFactor l * orientationFactor r)

private theorem edge_scale (m d : Nat) (a : Sig) (c k : Nat) :
    edge m (fun j i => d * a j i) c k = d * edge m a c k := by
  cases k with
  | zero => rfl
  | succ k => simp only [edge, total_scale, Nat.mul_add]

theorem score_ordered (m : Nat) (w : Nat → Nat) (t : Tree) (c k : Nat) :
    score m w t c k = orientationFactor t * orderedScore m w t c k := by
  induction t generalizing c k with
  | leaf => simp [orientationFactor, score, orderedScore]
  | fork l r il ir =>
    have ql : score m w l = fun j i => orientationFactor l * orderedScore m w l j i :=
      funext fun j => funext (il j)
    have qr : score m w r = fun j i => orientationFactor r * orderedScore m w r j i :=
      funext fun j => funext (ir j)
    simp only [score, join, ql, qr, term, edge_scale, orientationFactor, orderedScore]
    rw [total_add]
    let f := edge m (orderedScore m w l) c
    let g := edge m (orderedScore m w r) c
    let a := orientationFactor l
    let b := orientationFactor r
    have vl (i : Nat) : (a*f i)*(b*g (k-i)) = (a*b)*(f i*g (k-i)) := by ac_rfl
    have vr (i : Nat) : (b*g i)*(a*f (k-i)) = (a*b)*(g i*f (k-i)) := by ac_rfl
    change w c * (CutTwins.total k (fun i => (a*f i)*(b*g (k-i))) +
      CutTwins.total k (fun i => (b*g i)*(a*f (k-i)))) =
      (2*(a*b))*(w c * CutTwins.total k (fun i => f i*g (k-i)))
    simp only [vl, vr, total_scale, ← convolution_comm k f g]
    rw [← Nat.mul_add, ← Nat.two_mul]
    ac_rfl

theorem orientation_positive (t : Tree) : 0 < orientationFactor t := by
  induction t with
  | leaf => decide
  | fork l r hl hr => exact Nat.mul_pos (by decide) (Nat.mul_pos hl hr)

theorem orientation_size (t : Tree) : orientationFactor t = 2^(size t / 2) := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    have oddSize (t : Tree) : size t % 2 = 1 := by
      induction t with
      | leaf => rfl
      | fork a b ia ib => simp only [size]; omega
    have e : size (.fork l r)/2 = size l/2+size r/2+1 := by
      have hl := oddSize l
      have hr := oddSize r
      simp only [size]
      omega
    rw [e, Nat.pow_add, Nat.pow_add]
    simp only [orientationFactor, il, ir, Nat.pow_one]
    ac_rfl

theorem orderedScore_of_near {X Y : Tree} {r : Nat} (sz : size X = size Y) (agree : ∀ m w, Near r (score m w X) (score m w Y)) (m : Nat) (w : Nat → Nat) (c k : Nat) (h : k < r) :
    orderedScore m w X c k = orderedScore m w Y c k := by
  have en := agree m w c k h
  rw [score_ordered, score_ordered] at en
  have eq : orientationFactor X = orientationFactor Y := by
    rw [orientation_size, orientation_size]
    rw [sz]
  rw [← eq] at en
  exact Nat.eq_of_mul_eq_mul_left (orientation_positive _) en

theorem orderedScore_twins (n m : Nat) (w : Nat → Nat) (c k : Nat) (h : k < depth n) :
    orderedScore m w (twins n).1 c k = orderedScore m w (twins n).2 c k := by
  exact orderedScore_of_near (Nat.add_right_cancel ((twinsSize n).1.trans (twinsSize n).2.symm))
    (fun _ _ => sharpNear n) m w c k h

#print axioms score_ordered
#print axioms orderedScore_twins

namespace Painted

def incoming (m : Nat) (L : Nat → Nat → List (Painted t)) (c : Nat) :
    Nat → List (Bool × Painted t)
  | 0 => (L c 0).map (fun p => (true,p))
  | k+1 => (L c (k+1)).map (fun p => (true,p)) ++
      ((List.range (m+1)).flatMap (fun j => L j k)).map (fun p => (false,p))

/-- Enumerate literal painted masks with the prescribed root colour and cut count. -/
def enumerate (m : Nat) : (t : Tree) → Nat → Nat → List (Painted t)
  | .leaf, c, k => if k = 0 then [.leaf c] else []
  | .fork l r, c, k => (List.range (k+1)).flatMap fun i =>
      (incoming m (enumerate m l) c i).flatMap fun a =>
        (incoming m (enumerate m r) c (k-i)).map fun b =>
          .fork c a.1 b.1 a.2 b.2

private def wsum (L : List α) (f : α → Nat) : Nat := (L.map f).sum

private theorem wsum_append (a b : List α) (f : α → Nat) :
    wsum (a ++ b) f = wsum a f + wsum b f := by
  induction a with
  | nil => simp [wsum]
  | cons x xs ih =>
    change f x + wsum (xs++b) f = (f x + wsum xs f) + wsum b f
    rw [ih, Nat.add_assoc]

private theorem wsum_map (L : List α) (f : α → β) (g : β → Nat) :
    wsum (L.map f) g = wsum L (fun x => g (f x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change g (f x) + wsum (xs.map f) g = g (f x) + wsum xs (fun x => g (f x))
    rw [ih]

private theorem wsum_scale (L : List α) (d : Nat) (f : α → Nat) :
    wsum L (fun x => d * f x) = d * wsum L f := by
  induction L with
  | nil => simp [wsum]
  | cons x xs ih =>
    change d * f x + wsum xs (fun x => d * f x) = d * (f x + wsum xs f)
    rw [ih, Nat.mul_add]

private theorem wsum_flatMap (L : List α) (f : α → List β) (g : β → Nat) :
    wsum (L.flatMap f) g = wsum L (fun x => wsum (f x) g) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change wsum (f x ++ xs.flatMap f) g = wsum (f x) g + wsum xs (fun x => wsum (f x) g)
    rw [wsum_append, ih]

private theorem wsum_range (k : Nat) (f : Nat → Nat) :
    wsum (List.range (k+1)) f = CutTwins.total k f := by
  induction k with
  | zero => change (f 0 + 0) = f 0; omega
  | succ k ih => rw [List.range_succ, wsum_append, ih, CutTwins.total]; simp [wsum]

private theorem wsum_incoming (m : Nat) (L : Nat → Nat → List (Painted t)) (w : Nat → Nat)
    (c k : Nat) : wsum (incoming m L c k) (fun a => weight w a.2) =
      edge m (fun c k => wsum (L c k) (weight w)) c k := by
  cases k with
  | zero => rw [incoming, edge, wsum_map]
  | succ k => rw [incoming, edge, wsum_append, wsum_map, wsum_map, wsum_flatMap, wsum_range]

/-- Inversion of the keep/cut branch. A cut frees the child root colour
and charges exactly one edge. -/
theorem mem_incoming {m c : Nat} (hc : c ≤ m)
    {L : Nat → Nat → List (Painted t)}
    (ih : ∀ j k, j ≤ m → ∀ p, p ∈ L j k ↔ Valid m p ∧ colourRoot p = j ∧ cuts p = k)
    (k : Nat) (b : Bool) (p : Painted t) :
    (b,p) ∈ incoming m L c k ↔
      Valid m p ∧ (b = true → colourRoot p = c) ∧ cuts p + cutBit b = k := by
  cases k with
  | zero =>
    cases b <;> simp [incoming, List.mem_map, ih _ _ hc, cutBit]
  | succ k =>
    cases b with
    | true =>
      simp [incoming, List.mem_append, List.mem_map, ih _ _ hc, cutBit]
    | false =>
      simp only [incoming, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        Prod.mk.injEq, Bool.true_eq_false, false_and, and_false, exists_false, false_or]
      constructor
      · rintro ⟨q, ⟨j, hj, hq⟩, _, e⟩
        subst q
        obtain ⟨v, _, h⟩ := (ih j k (by omega) p).mp hq
        exact ⟨v, by simp, by simp [cutBit, h]⟩
      · rintro ⟨v, _, e⟩
        have h : cuts p = k := by simp [cutBit] at e; omega
        exact ⟨p, ⟨colourRoot p, by have := range_of_valid p v (root t); rw [colour_root] at this; omega,
          (ih _ _ (by simpa using range_of_valid p v (root t)) p).mpr ⟨v,rfl,h⟩⟩, trivial, rfl⟩

/-- The generated records are exactly the ordinary valid painted masks
with the specified number of deleted edges and root colour. -/
theorem mem_enumerate (m : Nat) (t : Tree) (c k : Nat) (hc : c ≤ m) (p : Painted t) :
    p ∈ enumerate m t c k ↔ Valid m p ∧ colourRoot p = c ∧ cuts p = k := by
  induction t generalizing c k with
  | leaf =>
    cases p with
    | leaf a =>
      by_cases e : k = 0
      · subst k
        simp [enumerate, Valid, cuts, colourRoot]
        omega
      · simp [enumerate, Valid, cuts, colourRoot, e, Ne.symm e]
  | fork l r il ir =>
    cases p with
    | fork a b h p q =>
      have hl (i : Nat) (f : Bool) (x : Painted l) := mem_incoming hc il i f x
      have hr (i : Nat) (f : Bool) (x : Painted r) := mem_incoming hc ir i f x
      simp only [enumerate, List.mem_flatMap, List.mem_range, List.mem_map,
        Valid, colourRoot, cuts]
      constructor
      · rintro ⟨i, hi, ⟨⟨bl, p'⟩, ep, ⟨⟨br, q'⟩, eq, same⟩⟩⟩
        simp only [Painted.fork.injEq] at same
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := same
        obtain ⟨vp,hp,cp⟩ := (hl i bl p').mp ep
        obtain ⟨vq,hq,cq⟩ := (hr (k-i) br q').mp eq
        exact ⟨⟨hc,vp,vq,hp,hq⟩,rfl,by omega⟩
      · rintro ⟨⟨_,vp,vq,hp,hq⟩,rfl,e⟩
        let i := cuts p + cutBit b
        exact ⟨i, by dsimp [i]; omega, (b,p), (hl i b p).mpr ⟨vp,hp,rfl⟩,
          (h,q), (hr (k-i) h q).mpr ⟨vq,hq,by dsimp [i]; omega⟩, rfl⟩

private theorem nd_map {L : List α} (n : L.Nodup) (f : α → β)
    (hi : ∀ a b, f a = f b → a = b) : (L.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact n.imp (fun h e => h (hi _ _ e))

private theorem nd_flatMap {L : List α} (n : L.Nodup)
    (f : α → List β) (nf : ∀ x, x ∈ L → (f x).Nodup)
    (d : ∀ x y, x ∈ L → y ∈ L → x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp n
    change ((f x) ++ L.flatMap f).Nodup
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨nf x (by simp), ih hL (fun y h => nf y (by simp [h]))
      (fun y z hy hz => d y z (by simp [hy]) (by simp [hz])), ?_⟩
    intro a ha b hb e
    obtain ⟨y,hy,hb⟩ := List.mem_flatMap.mp hb
    subst b
    exact d x y (by simp) (by simp [hy]) (by intro er; subst y; exact hx hy) a ha hb

private theorem nd_incoming {m c : Nat} (hc : c ≤ m)
    {L : Nat → Nat → List (Painted t)}
    (spec : ∀ j k, j ≤ m → ∀ p, p ∈ L j k ↔ Valid m p ∧ colourRoot p = j ∧ cuts p = k)
    (nd : ∀ j k, j ≤ m → (L j k).Nodup) (k : Nat) :
    (incoming m L c k).Nodup := by
  cases k with
  | zero =>
    exact nd_map (nd c 0 hc) _ (by intro a b e; exact congrArg Prod.snd e)
  | succ k =>
    unfold incoming List.Nodup
    rw [List.pairwise_append]
    refine ⟨nd_map (nd c (k+1) hc) _ (by intro a b e; exact congrArg Prod.snd e), ?_, ?_⟩
    · apply nd_map _ _ (by intro a b e; exact congrArg Prod.snd e)
      refine nd_flatMap List.nodup_range _ (fun x h => nd x k (by rw [List.mem_range] at h; omega)) ?_
      intro x y hrx hry h z hx hy
      have hx' : x ≤ m := by rw [List.mem_range] at hrx; omega
      have hy' : y ≤ m := by rw [List.mem_range] at hry; omega
      exact h (((spec x k hx' z).mp hx).2.1.symm.trans ((spec y k hy' z).mp hy).2.1)
    · rintro a ha b hb e
      obtain ⟨p,_,ep⟩ := List.mem_map.mp ha
      obtain ⟨q,_,eq⟩ := List.mem_map.mp hb
      rw [← ep, ← eq] at e
      exact Bool.noConfusion (congrArg Prod.fst e)

/-- Without artificial orientation multiplicity, the recurrence is the
sum of vertex-weight products over literal ordinary painted masks. -/
theorem enumerate_weight (m : Nat) (w : Nat → Nat) (t : Tree) (c k : Nat) :
    wsum (enumerate m t c k) (weight w) = orderedScore m w t c k := by
  induction t generalizing c k with
  | leaf =>
    by_cases h : k = 0 <;> simp [enumerate, orderedScore, h, wsum, weight]
  | fork l r il ir =>
    rw [enumerate, orderedScore, wsum_flatMap]
    dsimp only
    rw [← wsum_range, ← wsum_scale]
    apply congrArg (wsum (List.range (k+1)))
    funext i
    rw [wsum_flatMap]
    have em (a : Bool × Painted l) :
        wsum ((incoming m (enumerate m r) c (k-i)).map
          (fun b => fork c a.1 b.1 a.2 b.2)) (weight w) =
          (w c * weight w a.2) * edge m (orderedScore m w r) c (k-i) := by
      simp only [wsum_map, weight]
      rw [wsum_scale, wsum_incoming]
      simp only [ir]
    simp only [em]
    have pull (a : Bool × Painted l) :
        w c * weight w a.2 * edge m (orderedScore m w r) c (k-i) =
          (w c * edge m (orderedScore m w r) c (k-i))*weight w a.2 := by ac_rfl
    simp only [pull]
    rw [wsum_scale, wsum_incoming]
    simp only [il]
    rw [Nat.mul_assoc, Nat.mul_comm (edge m (orderedScore m w r) c (k-i))]

/-- Every valid painted edge-deletion graph is counted exactly once. -/
theorem enumerate_nodup (m : Nat) (t : Tree) (c k : Nat) (hc : c ≤ m) :
    (enumerate m t c k).Nodup := by
  induction t generalizing c k with
  | leaf =>
    by_cases e : k = 0 <;> simp [enumerate, e]
  | fork l r il ir =>
    unfold enumerate
    apply nd_flatMap List.nodup_range
    · intro i _
      apply nd_flatMap (nd_incoming hc (mem_enumerate m l) il i)
      · intro a _
        apply nd_map (nd_incoming hc (mem_enumerate m r) ir (k-i))
        intro a' b' e
        cases a'; cases b'
        simp only [fork.injEq] at e
        exact Prod.ext e.2.2.1 e.2.2.2.2
      · rintro ⟨k₁,a⟩ ⟨k₂,b⟩ _ _ diff z hz hz'
        obtain ⟨v,_,e⟩ := List.mem_map.mp hz
        obtain ⟨w,_,e'⟩ := List.mem_map.mp hz'
        rw [← e'] at e
        simp only [fork.injEq] at e
        exact diff (Prod.ext e.2.1 e.2.2.2.1)
    · intro i j hi hj dij z hz hz'
      obtain ⟨a,ha,ea⟩ := List.mem_flatMap.mp hz
      obtain ⟨u,_,e⟩ := List.mem_map.mp ea
      obtain ⟨b,hb,eb⟩ := List.mem_flatMap.mp hz'
      obtain ⟨v,_,e'⟩ := List.mem_map.mp eb
      rw [← e'] at e
      simp only [fork.injEq] at e
      have eq : a = b := Prod.ext e.2.1 e.2.2.2.1
      subst b
      have g := ((mem_incoming hc (mem_enumerate m l) i a.1 a.2).mp ha).2.2
      have h := ((mem_incoming hc (mem_enumerate m l) j a.1 a.2).mp hb).2.2
      exact dij (g.symm.trans h)

/-- Enumerate the address-labelled ordinary vertices, with the root first. -/
def addresses : (t : Tree) → List (V t)
  | .leaf => [.tip]
  | .fork l r => .top :: ((addresses l).map V.left ++ (addresses r).map V.right)

theorem mem_addresses (x : V t) : x ∈ addresses t := by
  induction x with
  | tip => simp [addresses]
  | top => simp [addresses]
  | left x ih => simp [addresses, List.mem_append, List.mem_map, ih]
  | right x ih => simp [addresses, List.mem_append, List.mem_map, ih]

theorem addresses_nodup (t : Tree) : (addresses t).Nodup := by
  induction t with
  | leaf => simp [addresses]
  | fork l r il ir =>
    unfold addresses
    rw [List.nodup_cons]
    constructor
    · simp [List.mem_append, List.mem_map]
    · unfold List.Nodup
      rw [List.pairwise_append]
      refine ⟨nd_map il V.left ?_, nd_map ir V.right ?_, ?_⟩
      · intro a b e; injection e
      · intro a b e; injection e
      · intro a ha b hb e
        obtain ⟨x,_,ex⟩ := List.mem_map.mp ha
        obtain ⟨y,_,ey⟩ := List.mem_map.mp hb
        rw [← ex, ← ey] at e
        cases e

theorem addresses_length (t : Tree) : (addresses t).length = size t := by
  induction t with
  | leaf => rfl
  | fork l r il ir => simp [addresses, size, il, ir]

private def prod (L : List α) (f : α → Nat) : Nat :=
  L.foldr (fun x y => f x * y) 1

private theorem prod_append (a b : List α) (f : α → Nat) :
    prod (a++b) f = prod a f * prod b f := by
  induction a with
  | nil => simp [prod]
  | cons x xs ih =>
    change f x * prod (xs++b) f = (f x * prod xs f) * prod b f
    rw [ih, Nat.mul_assoc]

private theorem prod_map (a : List α) (f : α → β) (g : β → Nat) :
    prod (a.map f) g = prod a (fun x => g (f x)) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change g (f x)*prod (xs.map f) g = g (f x)*prod xs (fun x => g (f x))
    rw [ih]

/-- The weight is the ordinary product of weights over vertices. -/
theorem vertex_weight (w : Nat → Nat) (p : Painted t) :
    weight w p = prod (addresses t) (fun x => w (colour p x)) := by
  induction p with
  | leaf => simp [weight, addresses, colour, prod]
  | @fork l r c k h p q ip iq =>
    change w c * weight w p * weight w q =
      w c * prod ((addresses l).map V.left ++ (addresses r).map V.right) _
    rw [prod_append, prod_map, prod_map, ip, iq, Nat.mul_assoc]
    rfl

def cutCount (m : Mask t) :=
  (addresses t).countP fun x => !atRoot x && !parentKept m x

private theorem count_incoming (m : Mask t) (k : Bool) :
    (addresses t).countP (fun x => !(if atRoot x then k else parentKept m x)) =
      cutCount m + cutBit k := by
  cases m with
  | tip =>
    cases k <;> simp [cutCount, addresses, atRoot, parentKept, cutBit, List.countP_cons]
  | @fork l r m n a b =>
    simp only [addresses, List.countP_cons, atRoot, if_true, cutCount,
      List.countP_append, List.countP_map, Function.comp_def,
      Bool.not_true, Bool.false_and, Bool.not_eq_true]
    cases k <;> simp [cutBit]

/-- The grade of an enumerated plan equals its count of deleted ordinary edges. -/
theorem cuts_eq_count (p : Painted t) : cuts p = cutCount (mask p) := by
  induction p with
  | leaf => rfl
  | @fork l r c k h p q il ir =>
    unfold cuts cutCount
    rw [addresses, List.countP_cons, List.countP_append, List.countP_map, List.countP_map]
    change _ = ((addresses l).countP (fun x => !(if atRoot x then k else parentKept (mask p) x)) +
      (addresses r).countP (fun x => !(if atRoot x then h else parentKept (mask q) x))) + 0
    rw [count_incoming, count_incoming, il, ir, Nat.add_zero]

theorem up_if_parentKept (m : Mask t) (x : V t) (e : parentKept m x = true) :
    Up m x (parent x) := by
  induction m with
  | tip => cases x; cases e
  | @fork l r m n k h il ir =>
    cases x with
    | top => cases e
    | left x =>
      by_cases g : atRoot x = true
      · have ek : k = true := by simpa [parentKept,g] using e
        subst k
        rw [(atRoot_iff x).mp g]
        simp only [parent, atRoot_root, if_true]
        exact .leftRoot
      · simp only [parent, g, if_false]
        exact .left (il x (by simpa [parentKept,g] using e))
    | right x =>
      by_cases g : atRoot x = true
      · have eh : h = true := by simpa [parentKept,g] using e
        subst h
        rw [(atRoot_iff x).mp g]
        simp only [parent, atRoot_root, if_true]
        exact .rightRoot
      · simp only [parent, g, if_false]
        exact .right (ir x (by simpa [parentKept,g] using e))

theorem representative_height (m : Mask t) (x : V t) :
    height (representative m x) ≤ height x := by
  induction m with
  | tip => cases x; exact Nat.le_refl _
  | fork m n k h il ir =>
    cases x with
    | top => exact Nat.le_refl _
    | left x =>
      simp only [representative, leftRep, height]
      split
      · exact Nat.zero_le _
      · simpa [height] using Nat.succ_le_succ (il x)
    | right x =>
      simp only [representative, rightRep, height]
      split
      · exact Nat.zero_le _
      · simpa [height] using Nat.succ_le_succ (ir x)

theorem representative_fixed (m : Mask t) (x : V t) :
    representative m x = x ↔ parentKept m x = false := by
  constructor
  · intro eq
    cases ex : parentKept m x with
    | false => rfl
    | true =>
      have e := up_if_parentKept m x ex
      have h := representative_height m (parent x)
      have hy := up_height e
      rw [← representative_up e, eq] at h
      omega
  · intro e
    induction m with
    | tip => cases x; rfl
    | @fork l r m n k h il ir =>
      cases x with
      | top => rfl
      | left x =>
        by_cases g : atRoot x = true
        · have ek : k = false := by simpa [parentKept,g] using e
          subst k
          rw [(atRoot_iff x).mp g]
          simp [representative,leftRep]
        · have em : parentKept m x = false := by simpa [parentKept,g] using e
          change leftRep k (representative m x) = .left x
          rw [il x em]
          simp [leftRep,g]
      | right x =>
        by_cases g : atRoot x = true
        · have eh : h = false := by simpa [parentKept,g] using e
          subst h
          rw [(atRoot_iff x).mp g]
          simp [representative,rightRep]
        · have en : parentKept n x = false := by simpa [parentKept,g] using e
          change rightRep h (representative n x) = .right x
          rw [ir x en]
          simp [rightRep,g]

/-- Count canonical ordinary connected-component representatives. The original
root is always in the list; all others correspond to a deleted parent edge. -/
def componentCount (m : Mask t) := (addresses t).countP (fun x => !parentKept m x)

theorem component_count (m : Mask t) : componentCount m = cutCount m + 1 := by
  cases m with
  | tip => rfl
  | @fork l r m n k h =>
    simp only [componentCount, cutCount, addresses, List.countP_cons, List.countP_append,
      List.countP_map, Function.comp_def, atRoot, parentKept, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Nat.add_zero]

theorem representative_is_component_root (m : Mask t) (x : V t) :
    parentKept m (representative m x) = false := by
  apply (representative_fixed m _).mp
  exact (representative_of_reach (reach_representative m x)).symm

/-- The count of ordinary graph components is one plus the enumerated cut size. -/
theorem painted_component_count (p : Painted t) : componentCount (mask p) = cuts p + 1 := by
  rw [component_count, cuts_eq_count]

/-- This is the literal weighted graph cut deck: sum over all cut masks with
exactly k deleted edges, colouring the surviving components independently. -/
def ordinaryDeck (t : Tree) (m : Nat) (w : Nat → Nat) (k : Nat) : Nat :=
  wsum ((List.range (m+1)).flatMap (fun c => enumerate m t c k)) (weight w)

/-- The proved weighted-coordinate recurrence counts ordinary graph cuts,
with the exactly known redundant factor for written orientations. -/
theorem deck_ordinary (t : Tree) (m : Nat) (w : Nat → Nat) (k : Nat) :
    deck t m w k = orientationFactor t * ordinaryDeck t m w k := by
  rw [ordinaryDeck, wsum_flatMap, wsum_range, ← total_scale, deck]
  apply CutTwins.mapSum
  intro c _
  rw [score_ordered, enumerate_weight]

/-- Equality of literal graph cut evaluations through the certified depth. -/
theorem ordinaryDeck_of_near {X Y : Tree} {r : Nat} (sz : size X = size Y) (agree : ∀ m w, Near r (score m w X) (score m w Y)) (m : Nat) (w : Nat → Nat) (k : Nat) (h : k < r) :
    ordinaryDeck X m w k = ordinaryDeck Y m w k := by
  simp only [ordinaryDeck, wsum_flatMap, wsum_range, enumerate_weight]
  apply CutTwins.mapSum
  intro c _
  exact orderedScore_of_near sz agree m w c k h

theorem ordinaryDeck_twins (n m : Nat) (w : Nat → Nat) (k : Nat) (h : k < depth n) :
    ordinaryDeck (twins n).1 m w k = ordinaryDeck (twins n).2 m w k := by
  exact ordinaryDeck_of_near (Nat.add_right_cancel ((twinsSize n).1.trans (twinsSize n).2.symm))
    (fun _ _ => sharpNear n) m w k h

private def dropZero : List Nat → List Nat
  | [] => []
  | 0::xs => dropZero xs
  | (n+1)::xs => n :: dropZero xs

private def frequency (L : List Nat) (r : Nat) : Nat := L.countP (fun x => x == r)

private theorem frequency_le (L : List Nat) (r : Nat) : frequency L r ≤ L.length := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    unfold frequency at *
    rw [List.countP_cons, List.length_cons]
    split <;> omega

private theorem drop_length (L : List Nat) : (dropZero L).length ≤ L.length := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a xs ih => cases a <;> simp only [dropZero, List.length_cons] <;> omega

private theorem frequency_drop (L : List Nat) (r : Nat) :
    frequency (dropZero L) r = frequency L (r+1) := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | zero => simp [dropZero, frequency, List.countP_cons] at *; exact ih
    | succ a =>
      simpa [dropZero, frequency, List.countP_cons, BEq.beq] using ih

private def powerSum (b : Nat) (L : List Nat) : Nat := wsum L (b^·)

private theorem powerSum_split (b : Nat) (L : List Nat) :
    powerSum b L = frequency L 0 + b * powerSum b (dropZero L) := by
  induction L with
  | nil => simp [powerSum, frequency, wsum, dropZero]
  | cons a xs ih =>
    cases a with
    | zero =>
      change 1 + powerSum b xs = frequency (0::xs) 0 + b * powerSum b (dropZero xs)
      rw [ih]
      simp only [frequency, List.countP_cons, beq_self_eq_true, if_true]
      omega
    | succ a =>
      change b^(a+1) + powerSum b xs = frequency ((a+1)::xs) 0 +
        b * (b^a + powerSum b (dropZero xs))
      rw [ih, Nat.pow_succ, Nat.mul_add]
      simp only [frequency, List.countP_cons]
      have e : ((a+1) == 0) = false := by simp
      rw [e, Nat.mul_comm (b^a)]
      simp
      omega

/-- With a radix larger than both sample counts, two power sums are equal
only if all ordinary coefficient multiplicities are equal. -/
private theorem powerSum_frequency {b : Nat} (r : Nat) (a z : List Nat)
    (ha : a.length < b) (hz : z.length < b) (e : powerSum b a = powerSum b z) :
    frequency a r = frequency z r := by
  induction r generalizing a z with
  | zero =>
    have h := congrArg (fun x => x % b) e
    rw [powerSum_split b a, powerSum_split b z] at h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (frequency_le a 0) ha),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (frequency_le z 0) hz)] using h
  | succ r ih =>
    have h := congrArg (fun x => x % b) e
    rw [powerSum_split b a, powerSum_split b z] at h e
    have z0 : frequency a 0 = frequency z 0 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (frequency_le a 0) ha),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (frequency_le z 0) hz)] using h
    rw [z0] at e
    have e' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel e)
    rw [← frequency_drop, ← frequency_drop]
    exact ih _ _ (Nat.lt_of_le_of_lt (drop_length _) ha)
      (Nat.lt_of_le_of_lt (drop_length _) hz) e'

private theorem powerSum_perm (b : Nat) {a z : List Nat} (e : a.Perm z) :
    powerSum b a = powerSum b z := by
  induction e with
  | nil => rfl
  | cons x e ih =>
    change b^x + powerSum b _ = b^x + powerSum b _
    rw [ih]
  | swap x y l =>
    change b^y + (b^x + powerSum b l) = b^x + (b^y + powerSum b l)
    omega
  | trans _ _ a z => exact a.trans z

private theorem histCode_iff_perm {b : Nat} {a z : List Nat}
    (ha : a.length < b) (hz : z.length < b) :
    powerSum b a = powerSum b z ↔ a.Perm z := by
  constructor
  · intro e
    apply List.perm_iff_count.mpr
    intro r
    simp only [List.count_eq_countP]
    exact powerSum_frequency r a z ha hz e
  · exact powerSum_perm b

/-- All accepted ordinary painted graphs for one cut size. -/
def ordinaryPaints (t : Tree) (m k : Nat) : List (Painted t) :=
  (List.range (m+1)).flatMap (fun c => enumerate m t c k)

theorem mem_ordinaryPaints (p : Painted t) (m k : Nat) :
    p ∈ ordinaryPaints t m k ↔ Valid m p ∧ cuts p = k := by
  unfold ordinaryPaints
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c,hc,hp⟩
    have h : c ≤ m := by rw [List.mem_range] at hc; omega
    obtain ⟨v,_,e⟩ := (mem_enumerate m t c k h p).mp hp
    exact ⟨v,e⟩
  · rintro ⟨v,e⟩
    have h : colourRoot p ≤ m := by simpa using range_of_valid p v (root t)
    exact ⟨colourRoot p, by rw [List.mem_range]; omega,
      (mem_enumerate m t _ _ h _).mpr ⟨v,rfl,e⟩⟩

theorem ordinaryPaints_nodup (t : Tree) (m k : Nat) : (ordinaryPaints t m k).Nodup := by
  unfold ordinaryPaints
  apply nd_flatMap List.nodup_range
  · intro c hc
    have h : c ≤ m := by rw [List.mem_range] at hc; omega
    exact enumerate_nodup m t c k h
  · intro x y hx hy xy p hp hq
    have h₁ : x ≤ m := by rw [List.mem_range] at hx; omega
    have h₂ : y ≤ m := by rw [List.mem_range] at hy; omega
    exact xy (((mem_enumerate m t x k h₁ p).mp hp).2.1.symm.trans
      ((mem_enumerate m t y k h₂ p).mp hq).2.1)

/-- Colour seen at each numbered vertex. Its permutation class is precisely
the exponent vector of the associated vertex monomial. -/
def colourWord (p : Painted t) : List Nat :=
  (addresses t).map (colour p)

/-- Exact graph-colouring coefficient: the multiplicity of a colour histogram
among the ordinary edge deletions of size k and their component colourings. -/
def histogramCoeff (t : Tree) (m k : Nat) (sample : List Nat) : Nat :=
  (ordinaryPaints t m k).countP (fun p => decide (p.colourWord.Perm sample))

private theorem weight_word (w : Nat → Nat) (p : Painted t) :
    weight w p = prod (colourWord p) w := by
  rw [colourWord, prod_map, vertex_weight]

private theorem prod_encoded (b d : Nat) (L : List Nat) :
    prod L (fun j => b^(d^j)) = b^(powerSum d L) := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    change b^(d^a) * prod xs (fun j => b^(d^j)) = b^(d^a + powerSum d xs)
    rw [ih, Nat.pow_add]

private theorem deck_encoded (t : Tree) (m k b d : Nat) :
    ordinaryDeck t m (fun j => b^(d^j)) k =
      powerSum b ((ordinaryPaints t m k).map (fun p => powerSum d p.colourWord)) := by
  unfold ordinaryDeck powerSum ordinaryPaints
  rw [wsum_map]
  apply congrArg (wsum _)
  funext p
  rw [weight_word, prod_encoded]
  rfl

private theorem histogram_read (t : Tree) (m k d : Nat) (sample : List Nat)
    (ht : size t < d) (hs : sample.length < d) :
    histogramCoeff t m k sample =
      frequency ((ordinaryPaints t m k).map (fun p => powerSum d p.colourWord))
        (powerSum d sample) := by
  unfold histogramCoeff frequency
  rw [List.countP_map]
  apply List.countP_congr
  intro p _
  simp only [Function.comp_def, decide_eq_true_eq, beq_iff_eq]
  exact (histCode_iff_perm (by simpa [colourWord,addresses_length] using ht) hs).symm

/-- Equality of individual, exact multivariate graph-colouring coefficients,
not just equality after a weight substitution. The colour histogram may
reference every colour, including unused colours. -/
theorem histogramCoeff_of_near {X Y : Tree} {r : Nat} (sz : size X = size Y) (agree : ∀ m w, Near r (score m w X) (score m w Y)) (m k : Nat) (sample : List Nat) (h : k < r) :
    histogramCoeff X m k sample = histogramCoeff Y m k sample := by
  let d := max (size X) (max (size Y) sample.length) + 1
  have d1 : size X < d := by dsimp [d]; omega
  have d2 : size Y < d := by dsimp [d]; omega
  have ds : sample.length < d := by dsimp [d]; omega
  rw [histogram_read _ _ _ d _ d1 ds, histogram_read _ _ _ d _ d2 ds]
  let a := (ordinaryPaints X m k).map (fun p => powerSum d p.colourWord)
  let z := (ordinaryPaints Y m k).map (fun p => powerSum d p.colourWord)
  let b := max a.length z.length + 1
  have ha : a.length < b := by dsimp [b]; omega
  have hz : z.length < b := by dsimp [b]; omega
  have e : powerSum b a = powerSum b z := by
    simpa only [deck_encoded] using ordinaryDeck_of_near sz agree m (fun j => b^(d^j)) k h
  exact powerSum_frequency _ a z ha hz e

theorem histogramCoeff_twins (n m k : Nat) (sample : List Nat) (h : k < depth n) :
    histogramCoeff (twins n).1 m k sample = histogramCoeff (twins n).2 m k sample := by
  exact histogramCoeff_of_near (Nat.add_right_cancel ((twinsSize n).1.trans (twinsSize n).2.symm))
    (fun _ _ => sharpNear n) m k sample h

/-- The canonical representatives, one per ordinary connected component. -/
def componentRoots (m : Mask t) : List (V t) :=
  (addresses t).filter (fun v => !parentKept m v)

theorem mem_componentRoots (m : Mask t) (x : V t) :
    x ∈ componentRoots m ↔ parentKept m x = false := by
  simp [componentRoots, mem_addresses]

theorem componentRoots_length (m : Mask t) :
    (componentRoots m).length = componentCount m := by
  unfold componentCount componentRoots
  exact List.countP_eq_length_filter.symm

private theorem perm_of_cover {a b : List Nat} (n : b.Nodup)
    (h : a.length = b.length) (d : ∀ x, x ∈ b → x ∈ a) : a.Perm b := by
  induction b generalizing a with
  | nil =>
    cases a with
    | nil => exact .nil
    | cons x xs => simp at h
  | cons x xs ih =>
    have hx : x ∈ a := d x (by simp)
    have nx := List.nodup_cons.mp n
    have l : (a.erase x).length = xs.length := by rw [List.length_erase_of_mem hx, h]; rfl
    have c : ∀ y, y ∈ xs → y ∈ a.erase x := by
      intro y hy
      have ne : y ≠ x := by intro e; subst y; exact nx.1 hy
      exact (List.mem_erase_of_ne ne).mpr (d y (by simp [hy]))
    exact (List.perm_cons_erase hx).trans (.cons x (ih nx.2 l c))

private theorem inj_on_of_nodup_map {L : List α} {f : α → β}
    (h : (L.map f).Nodup) {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (e : f x = f y) : x = y := by
  induction L with
  | nil => simp at hx
  | cons v L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact ex.trans ey.symm
    · subst x
      exact False.elim (h.1 (List.mem_map.mpr ⟨y,hy',e.symm⟩))
    · subst y
      exact False.elim (h.1 (List.mem_map.mpr ⟨x,hx',e⟩))
    · exact ih h.2 hx' hy'

/-- When all k+1 colours occur, their labels on the ordinary components
are a permutation of 0,…,k; none can be used for two components. -/
theorem roots_colours_perm (p : Painted t) (h : Valid (cuts p) p)
    (surj : ∀ c ≤ cuts p, ∃ x, colour p x = c) :
    ((componentRoots (mask p)).map (colour p)).Perm (List.range (cuts p+1)) := by
  apply perm_of_cover List.nodup_range
  · rw [List.length_map, List.length_range, componentRoots_length, painted_component_count]
  · intro c hc
    rw [List.mem_range] at hc
    obtain ⟨v,hv⟩ := surj c (by omega)
    refine List.mem_map.mpr ⟨representative (mask p) v, ?_, ?_⟩
    · exact (mem_componentRoots _ _).mpr (representative_is_component_root _ _)
    · exact ((valid_iff _ _).mp h).2 v |>.symm.trans hv

/-- For full use of the palette, a colour class is exactly one ordinary
graph component, not a union of components. -/
theorem monochromatic_iff_component (p : Painted t) (h : Valid (cuts p) p)
    (surj : ∀ c ≤ cuts p, ∃ x, colour p x = c) (x y : V t) :
    colour p x = colour p y ↔ Reach (mask p) x y := by
  have v := ((valid_iff _ _).mp h).2
  rw [reach_iff_representative_eq]
  constructor
  · intro e
    have hn : ((componentRoots (mask p)).map (colour p)).Nodup :=
      (roots_colours_perm p h surj).nodup_iff.mpr List.nodup_range
    apply inj_on_of_nodup_map hn
    · exact (mem_componentRoots _ _).mpr (representative_is_component_root _ _)
    · exact (mem_componentRoots _ _).mpr (representative_is_component_root _ _)
    · exact (v x).symm.trans (e.trans (v y))
  · intro e
    exact (v x).trans ((congrArg (colour p) e).trans (v y).symm)

/-- The exponent of the colour of x is exactly the order of its ordinary
connected component, once every colour is used. -/
theorem colour_exponent_eq_component_size (p : Painted t) (h : Valid (cuts p) p)
    (surj : ∀ c ≤ cuts p, ∃ x, colour p x = c) (x : V t) :
    List.count (colour p x) (colourWord p) =
      (addresses t).countP (fun y =>
        rank (representative (mask p) y) == rank (representative (mask p) x)) := by
  rw [List.count_eq_countP, colourWord, List.countP_map]
  apply List.countP_congr
  intro y _
  simp only [Function.comp_def, beq_iff_eq]
  rw [monochromatic_iff_component p h surj, reach_iff_representative_eq]
  exact ⟨congrArg rank, rank_injective⟩

end Painted
#print axioms Painted.colour_exponent_eq_component_size
#print axioms Painted.roots_colours_perm
#print axioms Painted.monochromatic_iff_component
#print axioms Painted.mem_ordinaryPaints
#print axioms Painted.ordinaryPaints_nodup
#print axioms Painted.histogramCoeff_twins
#print axioms Painted.vertex_weight
#print axioms Painted.cuts_eq_count
#print axioms Painted.representative_fixed
#print axioms Painted.component_count
#print axioms Painted.painted_component_count
#print axioms Painted.ordinaryDeck_twins
#print axioms Painted.deck_ordinary
#print axioms Painted.enumerate_nodup
#print axioms Painted.enumerate_weight
#print axioms Painted.mem_enumerate

#print axioms Painted.valid_iff
#print axioms Painted.fromGraph_inverse
end CutTwins.Graph
