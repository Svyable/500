import CutSum
namespace PathTwins
open Tree
set_option maxHeartbeats 2000000

def block (A B C D : List State) :=
  combine ((combine A B).flatMap choices) ((combine C D).flatMap choices)

def four (f : State → Int) (a b c d : State) : Int :=
  let x := fuse a b
  let y := fuse c d
  (f (fuse x y) + f (fuse x (detach y))) +
    (f (fuse (detach x) y) + f (fuse (detach x) (detach y)))

theorem expandBlock (A B C D : List State) (f : State → Int) :
    total (block A B C D) f =
      total A (fun a => total C (fun c => total B (fun b =>
        total D (fun d => four f a b c d)))) := by
  unfold block
  rw [prodTotal, splitTotal, prodTotal]
  apply congrArg (total A)
  funext a
  rw [← swap B C (fun b c => total D (fun d => four f a b c d))]
  apply congrArg (total B)
  funext b
  simp only [prodTotal, splitTotal, four, addTotal]

theorem fuseComm (x y : State) : fuse x y = fuse y x := by
  unfold fuse
  rw [Nat.add_comm x.cuts, Nat.add_comm x.root]
  have e : (fun i => x.bag i + y.bag i) = (fun i => y.bag i + x.bag i) :=
    funext fun _ => Nat.add_comm _ _
  rw [e]

theorem turn (f : State → Int) (a b c d : State) :
    four f a b c d = four f c d a b := by
  let x := fuse a b
  let y := fuse c d
  unfold four
  dsimp only
  rw [fuseComm y x, fuseComm y (detach x), fuseComm (detach y) x, fuseComm (detach y) (detach x)]
  dsimp only [x, y]
  ac_rfl

theorem regroup (a b c d : State) :
    fuse (fuse a b) (fuse c d) = fuse (fuse a d) (fuse c b) := by
  simp only [fuse]
  congr 1
  · omega
  · omega
  · funext i; omega

def delta (f : State → Int) (a c b d : State) :=
  four f a b c d + -four f a d c b

theorem vanish {k : Nat} {f : State → Int} (hf : ∀ x, 2*k+2 < x.cuts → f x = 0)
    (a c b d : State) (u : k < a.cuts ∨ k < c.cuts) (v : k < b.cuts ∨ k < d.cuts) :
    delta f a c b d = 0 := by
  have reduce (x y : State) (h : 2*k+2 ≤ x.cuts + y.cuts) :
      (f (fuse x y) + f (fuse x (detach y))) +
      (f (fuse (detach x) y) + f (fuse (detach x) (detach y))) = f (fuse x y) := by
    rw [hf (fuse x (detach y)) (by change 2*k+2 < x.cuts+(y.cuts+1); omega),
        hf (fuse (detach x) y) (by change 2*k+2 < x.cuts+1+y.cuts; omega),
        hf (fuse (detach x) (detach y)) (by change 2*k+2 < x.cuts+1+(y.cuts+1); omega)]
    omega
  unfold delta four
  dsimp only
  rw [reduce (fuse a b) (fuse c d) (by simp only [fuse]; omega),
      reduce (fuse a d) (fuse c b) (by simp only [fuse]; omega), regroup a b c d]
  omega

theorem amplify {A B : List State} {k : Nat} (eq : Agree k A B) :
    Agree (2*k+2) (block A A B B) (block A B B A) := by
  intro f hf
  let g := fun a c => total A (fun b => total B (delta f a c b))
  have anti (a c : State) : g a c = -g c a := by
    unfold g
    rw [← negTotal]
    apply congrArg (total A)
    funext b
    rw [← negTotal]
    apply congrArg (total B)
    funext d
    unfold delta
    rw [turn f c b a d, turn f c d a b]
    omega
  have high (a c : State) (h : k < a.cuts ∨ k < c.cuts) : g a c = 0 := by
    apply cancel eq (delta f a c)
    · intro b d
      unfold delta
      omega
    · exact fun b d => vanish hf a c b d h
  have zero := cancel eq g anti high
  rw [expandBlock, expandBlock]
  have flip (a c : State) :
      total B (fun b => total A (fun d => four f a b c d)) =
      total A (fun d => total B (fun b => four f a b c d)) :=
    swap B A (fun b d => four f a b c d)
  simp only [flip]
  change total A (fun a => total B (fun c => total A (fun b => total B
    (fun d => four f a b c d + -four f a d c b)))) = 0 at zero
  simp only [addTotal, negTotal] at zero
  have finish (l r : Int) (hr : l + -r = 0) : l = r := by omega
  apply finish
  exact zero

end PathTwins
#print axioms PathTwins.amplify
