module

public import Init

public section

/-! Fixed-size universality of integer tiles at a prescribed least period. -/

/-! Finite sums and the odd-order recurrence. -/
namespace Fixed
set_option maxHeartbeats 3000000
macro "alg" : tactic => `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] <;> omega))
def inv (f : Int → Int) (s : Int) := ∀ t, f (t+s) = f t
variable {f : Int → Int} {s d u : Int} {n : Nat}
theorem inv.mul (h : inv f s) (z : Int) : inv f (s*z) := by
  have p (t : Int) (k : Nat) : f (t+s*k) = f t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, h _, ih]
  intro t
  by_cases e : 0 ≤ z
  · simpa [Int.toNat_of_nonneg e] using p t z.toNat
  have g := p (t+s*z) (-z).toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -z), Int.mul_neg, Int.add_neg_cancel_right] at g
  exact g.symm
theorem inv.add (h : inv f s) (k : inv f d) : inv f (s+d) := by
  intro t
  rw [← Int.add_assoc,k _,h _]
theorem inv.ofdvd (h : inv f s) (k : s ∣ d) : inv f d := by
  obtain ⟨z,rfl⟩ := k
  exact h.mul z
def sm (g : Nat → Int) : Nat → Int
| 0 => 0
| k+1 => sm g k + g k
theorem congS {g h : Nat → Int} (e : ∀ i, i < n → g i = h i) : sm g n = sm h n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sm,sm,ih (fun i hi => e i (by omega)), e k (by omega)]
theorem plusS (g h : Nat → Int) : sm (fun i => g i + h i) n = sm g n + sm h n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sm,ih]; omega
theorem constS (a : Int) : sm (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [sm]
  | succ k ih => rw [sm,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
theorem swapS (g : Nat → Nat → Int) (m : Nat) :
    sm (fun i => sm (g i) m) n = sm (fun j => sm (fun i => g i j) n) m := by
  induction n with
  | zero => simp [sm,constS]
  | succ k ih =>
    rw [sm,ih]
    exact (plusS (fun j => sm (fun i => g i j) k) (g k)).symm
theorem nnS {g : Nat → Int} (p : ∀ i, 0 ≤ g i) : 0 ≤ sm g n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih => exact Int.add_nonneg ih (p k)
theorem boundS {g : Nat → Int} (p : ∀ i, 0 ≤ g i) {i : Nat} (hi : i < n) : g i ≤ sm g n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sm]
    have := nnS (n:=k) p
    have := p k
    by_cases e : i=k
    · subst i; omega
    have := ih (by omega)
    omega
theorem oneS {g : Nat → Int} {i : Nat} (hi : i < n) (h : g i = 1)
    (z : ∀ k, k < n → k ≠ i → g k = 0) : sm g n = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sm]
    by_cases e : k=i
    · subst k
      rw [congS (h:=fun _ => 0) (fun j hj => z j (by omega) (by omega)),constS,h]
      simp
    rw [ih (by omega) (fun j hj => z j (by omega)), z k (by omega) e,Int.add_zero]
def sum (n : Nat) (u : Int) (f : Int → Int) (t : Int) := sm (fun i => f (t+u*i)) n
def off (u d : Int) (i : Nat) := u*i + if i=0 then d else 0
def op (n : Nat) (u d : Int) (f : Int → Int) (t : Int) := sm (fun i => f (t+off u d i)) n
theorem expand (hn : 0 < n) (t : Int) : op n u d f t = sum n u f t - f t + f (t+d) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [op,sum,sm,off]
    | succ k =>
      have h := ih (by omega)
      unfold op sum at *
      simp only [sm] at *
      simp only [off,Nat.succ_ne_zero,ite_false,Int.add_zero] at *
      omega
theorem commute (g h : Nat → Int) (m : Nat) (t : Int) :
    sm (fun i => sm (fun j => f (t+g i+h j)) m) n =
    sm (fun j => sm (fun i => f (t+h j+g i)) n) m := by
  rw [swapS (fun i j => f (t+g i+h j))]
  exact congS fun j _ => congS fun i _ => congrArg f (by omega)
theorem periodic {g : Nat → Int} (h : inv f s) :
    inv (fun t => sm (fun i => f (t+g i)) n) s := by
  intro t
  exact congS fun i _ => by rw [show t+s+g i=t+g i+s by omega,h _]
theorem rotate (h : inv f (u*n)) : inv (sum n u f) u := by
  have tel (k : Nat) (t : Int) : sum k u f (t+u) + f t = sum k u f t + f (t+u*k) := by
    induction k with
    | zero => simp [sum,sm]
    | succ k ih =>
      unfold sum at *
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,
        show t+(u*k+u)=t+u+u*k by omega]
      simp only [sm] at *
      omega
  intro t
  have := tel n t
  rw [h _] at this
  omega
theorem splitOp (hn : 2 ≤ n) (hu : inv f (u*n))
    (odd : ∃ k : Nat, inv f (d*(2*(k:Int)+1)))
    (cov : ∀ t, op n u d f t = 1) : (∀ t, sum n u f t = 1) ∧ inv f d := by
  let F := sum n u f
  have rot : inv F u := rotate hu
  have rel (t : Int) : ((n:Int)-1)*(F t-1) + (F (t+d)-1) = 0 := by
    have h : op n u d F t = n := by
      unfold F op sum
      rw [commute (f:=f) (off u d) (fun i => u*i) n t]
      change sm (fun i => op n u d f (t+u*i)) n = n
      rw [congS (h:=fun _ => 1) (fun i _ => cov (t+u*i)),constS,Int.mul_one]
    rw [expand (by omega)] at h
    have eq : sum n u F t = n*F t := by
      unfold sum
      exact (congS (h:=fun _ => F t) (fun i _ => rot.mul i t)).trans (constS _)
    rw [eq] at h
    rw [Int.sub_mul,Int.mul_sub,Int.mul_one,Int.one_mul]
    omega
  have flip (t : Int) : F (t+d) > 1 ↔ F t < 1 := by
    have h := rel t
    have a (e : F t < 1) := Int.mul_lt_mul_of_pos_left (by omega : F t-1 < 0) (by omega : 0 < (n:Int)-1)
    have b (e : 1 ≤ F t) := Int.mul_le_mul_of_nonneg_left (by omega : 0 ≤ F t-1) (by omega : 0 ≤ (n:Int)-1)
    simp only [Int.mul_zero] at a b
    omega
  have down (t : Int) : F (t+d) < 1 ↔ F t > 1 := by
    have h := rel t
    have a (e : F t > 1) := Int.mul_pos (by omega : 0 < (n:Int)-1) (by omega : 0 < F t-1)
    have b (e : F t ≤ 1) := Int.mul_le_mul_of_nonneg_left (by omega : F t-1 ≤ 0) (by omega : 0 ≤ (n:Int)-1)
    simp only [Int.mul_zero] at b
    omega
  obtain ⟨k,hk⟩ := odd
  have cyc : inv F (d*(2*(k:Int)+1)) := periodic (g:=fun i => u*i) hk
  have all (t : Int) : F t = 1 := by
    have a := flip t
    have z : F (t+d) > 1 ↔ F t > 1 := by
      have aux (l : Nat) : F (t+d+d*(2*(l:Int))) > 1 ↔ F (t+d) > 1 := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [Int.natCast_succ,show t+d+d*(2*((l:Int)+1))=t+d+d*(2*l)+d+d by alg,flip,down,ih]
      have b := aux k
      rw [show t+d+d*(2*(k:Int))=t+d*(2*k+1) by alg,cyc _] at b
      exact b.symm
    omega
  refine ⟨all,fun t => ?_⟩
  have h := cov t
  unfold F at all
  rw [expand (by omega),all t] at h
  omega

theorem sumBound (p : ∀ t, 0 ≤ f t) (hn : 0 < n) (t : Int) : f t ≤ sum n u f t := by
  have h := boundS (g:=fun i => f (t+u*i)) (fun _ => p _) hn
  simpa [sum] using h
theorem uniqS {g : Nat → Int} (p : ∀ i, 0 ≤ g i) (h : sm g n = 1)
    {i j : Nat} (hi : i < n) (hj : j < n) (a : g i > 0) (b : g j > 0) : i=j := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sm] at h
    by_cases z : g k = 0
    · apply ih (by omega) <;> first | omega | skip
      all_goals by_cases e : i=k <;> by_cases d : j=k <;> subst_vars <;> omega
    have := p k
    have := nnS (n:=k) p
    have eq (l : Nat) (hl : l < k+1) (v : g l > 0) : l=k := by
      by_cases e : l<k
      · have := boundS p e
        omega
      omega
    exact (eq i hi a).trans (eq j hj b).symm
theorem existsS {g : Nat → Int} (h : 0 < sm g n) : ∃ i, i<n ∧ g i > 0 := by
  induction n with
  | zero => simp [sm] at h
  | succ k ih =>
    rw [sm] at h
    by_cases e : 0 < g k
    · exact ⟨k,by omega,e⟩
    obtain ⟨i,hi,a⟩ := ih (by omega)
    exact ⟨i,by omega,a⟩
theorem pairSplit {v e : Int} {m : Nat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hu : inv f (u*n)) (hv : inv f (v*m))
    (hd : ∃ k : Nat, inv f (d*(2*(k:Int)+1))) (he : ∃ k : Nat, inv f (e*(2*(k:Int)+1)))
    (cov : ∀ t, op m v e (op n u d f) t = 1) :
    (∀ t, sum n u (sum m v f) t = 1) ∧ inv (sum m v f) d ∧ inv (op n u d f) e := by
  have per {s : Int} (h : inv f s) : inv (op n u d f) s := periodic (g:=off u d) h
  obtain ⟨l,hl⟩ := he
  obtain ⟨a,b⟩ := splitOp hm (per hv) ⟨l,per hl⟩ cov
  have eq (t : Int) : op n u d (sum m v f) t = 1 :=
    (commute (n:=n) (f:=f) (off u d) (fun i => v*i) m t).trans (a t)
  have r {s : Int} (h : inv f s) : inv (sum m v f) s := periodic (g:=fun i => v*i) h
  obtain ⟨k,hk⟩ := hd
  exact ⟨(splitOp hn (r hu) ⟨k,r hk⟩ eq).1,(splitOp hn (r hu) ⟨k,r hk⟩ eq).2,b⟩
end Fixed

/-! Period forced by a generating set of shifts. -/
namespace Fixed
set_option maxHeartbeats 4000000
variable {f F : Int → Int} {n m : Nat} {u v X Y : Int}
theorem along (hn : 2 ≤ n) (p : ∀ t, 0 ≤ f t)
    (q : ∀ t, f t ≤ F t) (mass : ∀ t, sum n u F t = 1)
    (a : inv F Y) (b : inv (sum n u f) Y) : inv f Y := by
  have non (t : Int) := Int.le_trans (p t) (q t)
  have eq (t : Int) (h : 0 < F t) : f t = sum n u f t := by
    have z (i : Nat) (hi : i<n) : f (t+u*i) = if i=0 then f t else 0 := by
      by_cases e : i=0
      · simp [e]
      rw [ite_eq_right e]
      have neg : ¬ F (t+u*i) > 0 := fun g => e (uniqS (g:=fun j => F (t+u*j)) (fun _ => non _)
        (mass t) hi (by omega : 0<n) g (by simpa using h))
      have := p (t+u*i)
      have := q (t+u*i)
      omega
    unfold sum
    rw [congS z]
    have single (l : Nat) : sm (fun i => if i=0 then f t else 0) (l+1) = f t := by
      induction l with
      | zero => simp [sm]
      | succ l ih => rw [sm,ih,ite_eq_right (by omega),Int.add_zero]
    cases n with
    | zero => omega
    | succ k => exact (single k).symm
  intro t
  by_cases e : 0 < F t
  · rw [eq _ (show 0 < F (t+Y) by rwa [a _]),eq t e,b _]
  have := q t
  have := q (t+Y)
  have := p t
  have := p (t+Y)
  have := a t
  omega

def Span (n : Nat) (u v X Y P : Int) := ∀ r : Int, ∃ (i : Nat) (j k l w : Int),
    i<n ∧ r=u*i+v*j+X*k+Y*l+P*w
theorem force (hn : 2 ≤ n) (p : ∀ t, 0 ≤ f t)
    (q : ∀ t, f t ≤ F t) (mass : ∀ t, sum n u F t = 1)
    (hv : inv F v) (hx : inv F X) {P : Int} (hp : inv F P) (span : Span n u v X Y P)
    (b : inv (sum n u f) Y) (bad : ¬inv f Y)
    {d : Int} (hd : inv F d) (e : inv (op n u d f) Y) : inv f d := by
  intro t
  apply Classical.byContradiction
  intro diff
  apply bad
  refine along hn p q mass ?_ b
  have non (s : Int) := Int.le_trans (p s) (q s)
  have hot (l : Int) : 0 < F (t+Y*l) := by
    have a := e.mul l t
    rw [expand (by omega),expand (by omega),b.mul l t] at a
    have z := hd (t+Y*l)
    have := q (t+Y*l)
    have := q (t+Y*l+d)
    have := p (t+Y*l)
    have := p (t+Y*l+d)
    omega
  have line (i : Nat) (hi : i<n) (l : Int) : F (t+Y*l+u*i) = if i=0 then 1 else 0 := by
    let w := t+Y*l
    have g := hot l
    have h := mass w
    have a := sumBound (u:=u) non (by omega : 0<n) w
    by_cases z : i=0
    · simp only [z,ite_true,Int.natCast_zero,Int.mul_zero,Int.add_zero]
      unfold w at h a
      omega
    rw [ite_eq_right z]
    have neg : ¬ F (w+u*i) > 0 := fun r => z (uniqS (g:=fun j => F (w+u*j))
      (fun _ => non _) h hi (by omega : 0<n) r (by simpa [w] using g))
    have := non (w+u*i)
    change F (w+u*i) = 0
    omega
  intro s
  obtain ⟨i,j,k,l,w,hi,r⟩ := span (s-t)
  rw [show s+Y=t+Y*(l+1)+u*i+v*j+X*k+P*w by rw [Int.mul_add,Int.mul_one]; omega,
    show s=t+Y*l+u*i+v*j+X*k+P*w by omega,hp.mul w _,hp.mul w _,hx.mul k _,hx.mul k _,hv.mul j _,hv.mul j _,
    line i hi,line i hi]
end Fixed

/-! Encoding the face list by successive coprime moduli. -/
namespace Fixed
set_option maxHeartbeats 3000000
variable {I : Type}
def Face (fs : List (I → Prop)) (S : I → Prop) :=
  ∃ F ∈ fs, ∀ i, S i → F i
def Gen (M : Int) (a : I → Int) (S : I → Prop) :=
  ∀ (f : Int → Int) (X : Int), inv f (X*M) → (∀ i, S i → inv f (X*a i)) → inv f X
def Code (c M : Int) (a : I → Int) (fs : List (I → Prop)) :=
  1 < M ∧ (∃ t, M = 1+c*t) ∧ ∀ S : I → Prop, (∃ i, S i) →
  (Face fs S → ∃ r : Int, 1<r ∧ r ∣ M ∧ ∀ i, S i → r ∣ a i) ∧
  (¬Face fs S → Gen M a S)
theorem encode (c : Int) (hc : 1 < c) (fs : List (I → Prop)) :
    ∃ M a, Code c M a fs := by
  classical
  induction fs with
  | nil =>
    refine ⟨1+c,fun _ => 1,by omega,⟨1,by simp⟩,?_⟩
    rintro S ⟨i,hi⟩
    exact ⟨by simp [Face],fun _ f X _ h => by simpa using h i hi⟩
  | cons F fs ih =>
    obtain ⟨M,a,hm,⟨t,ht⟩,old⟩ := ih
    let r := 1+c*M
    let b := fun i => r*a i + if F i then 0 else M
    have hr : 1 < r := by
      have := Int.mul_pos (by omega : 0<c) (by omega : 0<M)
      unfold r; omega
    refine ⟨M*r,b,?_,⟨t+M*M,?_⟩,?_⟩
    · have := Int.mul_lt_mul_of_pos_left hr (by omega : 0<M)
      rw [Int.mul_one] at this
      omega
    · unfold r
      rw [Int.mul_add, Int.mul_one, Int.mul_add c t, ← Int.add_assoc, ← ht]
      alg
    intro S ne
    constructor
    · rintro ⟨G,hG,hsub⟩
      rcases List.mem_cons.mp hG with e|h
      · subst G
        refine ⟨r,hr,⟨M,Int.mul_comm _ _⟩,fun i hi => ⟨a i,?_⟩⟩
        simp [b,hsub i hi]
      obtain ⟨p,hp,⟨l,hl⟩,g⟩ := (old S ne).1 ⟨G,h,hsub⟩
      refine ⟨p,hp,⟨l*r,by rw [hl,Int.mul_assoc]⟩,?_⟩
      intro i hi
      obtain ⟨k,hk⟩ := g i hi
      unfold b
      rw [hk]
      split
      · exact ⟨r*k,by alg⟩
      · exact ⟨r*k+l,by rw [hl]; alg⟩
    intro bad f X big h
    have miss : ∃ i, S i ∧ ¬ F i := by
      apply Classical.byContradiction
      intro hn
      exact bad ⟨F,List.mem_cons_self,fun i hi => Classical.byContradiction fun z => hn ⟨i,hi,z⟩⟩
    obtain ⟨i,hi,ni⟩ := miss
    have first := h i hi
    simp only [b,ite_eq_right ni] at first
    have sq : inv f (X*M*M) := by
      have g := (first.mul M).add (big.mul (-a i))
      rwa [show X*(r*a i+M)*M+X*(M*r)* -a i=X*M*M by alg] at g
    have left : inv f (X*M) := by
      have g := big.add (sq.mul (-c))
      rwa [show X*(M*r)+X*M*M* -c=X*M by unfold r; alg] at g
    have right : inv f (X*r) := by
      refine (old S ne).2 (fun z => bad ?_) f (X*r) ?_ ?_
      · obtain ⟨G,hG,hS⟩ := z
        exact ⟨G,List.mem_cons_of_mem _ hG,hS⟩
      · rwa [show X*r*M=X*(M*r) by alg]
      intro j hj
      have g := h j hj
      by_cases hF : F j
      · simp only [b,ite_eq_left hF,Int.add_zero] at g
        rwa [Int.mul_assoc]
      simp only [b,ite_eq_right hF] at g
      have q := g.add (left.mul (-1))
      rwa [show X*(r*a j+M)+X*M* -1=X*r*a j by alg] at q
    have g := right.add (left.mul (-c))
    rwa [show X*r+X*M* -c=X by unfold r; alg] at g
end Fixed

/-! Integer coordinate system. -/
namespace Fixed
set_option maxHeartbeats 3000000
variable {A B M L U V X Y P d s t : Int}
structure Ax (A B M L U V X Y P : Int) : Prop where
  ha : 1 < A
  hb : 1 < B
  hm : 1 < M
  hl : 1 < L
  pp : 0 < P
  one : U+V+X+Y=1
  ua : P ∣ U*A
  vb : P ∣ V*B
  xm : P ∣ X*M
  yl : P ∣ Y*L
  uB : B ∣ U
  uM : M ∣ U
  uL : L ∣ U
  vA : A ∣ V
  vM : M ∣ V
  vL : L ∣ V
  xA : A ∣ X
  xB : B ∣ X
  xL : L ∣ X
  yA : A ∣ Y
  yB : B ∣ Y
  yM : M ∣ Y
  pA : A ∣ P
  pB : B ∣ P
  pM : M ∣ P
  pL : L ∣ P
  oddM : ∃ k : Nat, M=2*(k:Int)+1
  oddL : ∃ k : Nat, L=2*(k:Int)+1
theorem buildAx (ha : 1<A) (hb : 1<B) (hm : 1<M) (hl : 1<L)
    (e : B*s+A*t=1) (l : L=1+2*A*B) (z : ∃ k, M=1+2*A*B*L*k) :
    ∃ U V X Y P, Ax A B M L U V X Y P := by
  obtain ⟨k,hk⟩ := z
  refine ⟨B*s*L*M,A*t*L*M,-(2*A*B*L*k),-(2*A*B*M),A*B*M*L,ha,hb,hm,hl,?_,?_,
    ⟨s,by alg⟩,⟨t,by alg⟩,⟨-(2*k),by alg⟩,⟨-2,by alg⟩,
    ⟨s*L*M,by alg⟩,⟨B*s*L,by alg⟩,⟨B*s*M,by alg⟩,
    ⟨t*L*M,by alg⟩,⟨A*t*L,by alg⟩,⟨A*t*M,by alg⟩,
    ⟨-(2*B*L*k),by alg⟩,⟨-(2*A*L*k),by alg⟩,⟨-(2*A*B*k),by alg⟩,
    ⟨-(2*B*M),by alg⟩,⟨-(2*A*M),by alg⟩,⟨-(2*A*B),by alg⟩,
    ⟨B*M*L,by alg⟩,⟨A*M*L,by alg⟩,⟨A*B*L,by alg⟩,⟨A*B*M,by alg⟩,?_,?_⟩
  · exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  · rw [← Int.add_mul,← Int.add_mul,e,Int.one_mul]
    have h : L*M=M+2*A*B*M := by rw [l,Int.add_mul,Int.one_mul]
    omega
  · rw [show 2*A*B*L*k=2*(A*B*L*k) by alg] at hk
    exact ⟨(A*B*L*k).toNat,by omega⟩
  · rw [show 2*A*B=2*(A*B) by alg] at l
    exact ⟨(A*B).toNat,by omega⟩
theorem dm (h : d ∣ s) (z : Int) : d ∣ s*z := Int.dvd_trans h (Int.dvd_mul_right _ _)
theorem md (z : Int) (h : d ∣ s) : d ∣ z*s := by rw [Int.mul_comm]; exact dm h z
theorem modEq (h : d ∣ s-t) : s%d=t%d :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
theorem modAdd (h : d ∣ s) (w : Int) : (w+s)%d=w%d :=
  modEq (by rwa [show w+s-w=s by omega])
theorem modOff (h : d ∣ s-1) (g : d ∣ t) (i w : Int) :
    (w+(s*i+t))%d=(w+i)%d := by
  apply modEq
  rw [show w+(s*i+t)-(w+i)=(s-1)*i+t by rw [Int.sub_mul,Int.one_mul];omega]
  exact Int.dvd_add (dm h _) g
variable (H : Ax A B M L U V X Y P)
include H
theorem Ax.u1 : A ∣ U-1 := by
  rw [show U-1=0-(V+X+Y) by have := H.one;omega]
  exact Int.dvd_sub (Int.dvd_zero _) (Int.dvd_add (Int.dvd_add H.vA H.xA) H.yA)
theorem Ax.v1 : B ∣ V-1 := by
  rw [show V-1=0-(U+X+Y) by have := H.one;omega]
  exact Int.dvd_sub (Int.dvd_zero _) (Int.dvd_add (Int.dvd_add H.uB H.xB) H.yB)
theorem Ax.x1 : M ∣ X-1 := by
  rw [show X-1=0-(U+V+Y) by have := H.one;omega]
  exact Int.dvd_sub (Int.dvd_zero _) (Int.dvd_add (Int.dvd_add H.uM H.vM) H.yM)
theorem Ax.y1 : L ∣ Y-1 := by
  rw [show Y-1=0-(U+V+X) by have := H.one;omega]
  exact Int.dvd_sub (Int.dvd_zero _) (Int.dvd_add (Int.dvd_add H.uL H.vL) H.xL)
theorem Ax.joint (a : A ∣ s) (b : B ∣ s) (m : M ∣ s) (l : L ∣ s) : P ∣ s := by
  have aux {d w : Int} (h : d ∣ s) (e : P ∣ w*d) : P ∣ w*s := by
    obtain ⟨k,rfl⟩ := h
    rw [← Int.mul_assoc]
    exact dm e k
  have h := Int.dvd_add (Int.dvd_add (Int.dvd_add (aux a H.ua) (aux b H.vb)) (aux m H.xm)) (aux l H.yl)
  rwa [← Int.add_mul,← Int.add_mul,← Int.add_mul,H.one,Int.one_mul] at h
end Fixed

/-! The integer tile and its coverage count. -/
namespace Fixed
set_option maxHeartbeats 3000000
def Tiles (T C : Int → Prop) := ∀ t, ∃ a, (T a ∧ C (t-a)) ∧ ∀ b, T b ∧ C (t-b) → b=a
def Period (C : Int → Prop) (s : Int) := ∀ t, C (t+s) ↔ C t
def Least (C : Int → Prop) (P : Int) := ∀ s, Period C s ↔ P ∣ s
def pt (U V X Y P a z : Int) (i j : Nat) := P*z-(off V Y j+off U (X*a) i)
def tile (n m : Nat) (U V X Y P a z : Int) (w : Int) :=
  ∃ i j, i<n ∧ j<m ∧ w=pt U V X Y P a z i j
def Size (n m : Nat) (T : Int → Prop) :=
  ∃ g : Fin n → Fin m → Int, (∀ i j k l, g i j = g k l → i=k ∧ j=l) ∧
    ∀ w, T w ↔ ∃ i j, w=g i j
variable {n m : Nat} {U V X Y P M L a z : Int} {C : Int → Prop}
theorem offD {d s t : Int} (h : d ∣ s) (k : d ∣ t) (i : Nat) : d ∣ off s t i := by
  refine Int.dvd_add (dm h i) ?_
  split
  · exact k
  exact Int.dvd_zero _
theorem offR {d s t : Int} (h : d ∣ s-1) (k : d ∣ t) (i : Nat) (w : Int) :
    (w+off s t i)%d=(w+i)%d := by
  refine modOff h ?_ _ _
  split
  · exact k
  exact Int.dvd_zero _
theorem cancelMod {d s t w : Int} (h : (w+s)%d=(w+t)%d) : s%d=t%d := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show w+s-(w+t)=s-t by omega] at h
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
variable (H : Ax n m M L U V X Y P)
include H
theorem coords {a b z w : Int} {i j k l : Nat} (hi : i<n) (hj : j<m) (hk : k<n) (hl : l<m)
    (e : pt U V X Y P a z i j = pt U V X Y P b w k l) : i=k ∧ j=l := by
  have eq : P*w+off V Y j+off U (X*a) i=P*z+off V Y l+off U (X*b) k := by
    unfold pt at e; omega
  have fa (c r : Int) (p q : Nat) (hp : p<n) :
      (P*r+off V Y q+off U (X*c) p)%(n:Int)=p := by
    rw [offR H.u1 (dm H.xA _),Int.add_comm,modAdd (Int.dvd_add (dm H.pA _) (offD H.vA H.yA _)),
      Int.emod_eq_of_lt (by omega) (by omega)]
  have fb (c r : Int) (p q : Nat) (hq : q<m) :
      (P*r+off V Y q+off U (X*c) p)%(m:Int)=q := by
    rw [modAdd (offD H.uB (dm H.xB _) _),offR H.v1 H.yB,Int.add_comm,
      modAdd (dm H.pB _),Int.emod_eq_of_lt (by omega) (by omega)]
  have h := fa a w i j hi
  have g := fb a w i j hj
  rw [eq,fa b z k l hk] at h
  rw [eq,fb b z k l hl] at g
  omega
theorem size (a z : Int) : Size n m (tile n m U V X Y P a z) := by
  refine ⟨fun i j => pt U V X Y P a z i j,?_,?_⟩
  · intro i j k l e
    have h := coords H i.isLt j.isLt k.isLt l.isLt e
    exact ⟨Fin.ext h.1,Fin.ext h.2⟩
  intro w
  constructor
  · rintro ⟨i,j,hi,hj,rfl⟩
    exact ⟨⟨i,hi⟩,⟨j,hj⟩,rfl⟩
  rintro ⟨i,j,rfl⟩
  exact ⟨_,_,i.isLt,j.isLt,rfl⟩
theorem separate {b w : Int} (e : tile n m U V X Y P a z = tile n m U V X Y P b w) : z=w := by
  have h := H.ha
  have g := H.hb
  have x : tile n m U V X Y P a z (pt U V X Y P a z 1 1) := ⟨1,1,by omega,by omega,rfl⟩
  rw [e] at x
  obtain ⟨i,j,hi,hj,eq⟩ := x
  obtain ⟨rfl,rfl⟩ := coords H (by omega : 1<n) (by omega : 1<m) hi hj eq
  simp only [pt,off,ite_eq_right (by decide : (1:Nat) ≠ 0)] at eq
  have h0 : P*(z-w)=0 := by rw [Int.mul_sub]; omega
  have := H.pp
  rcases Int.mul_eq_zero.mp h0 with d|d <;> omega
omit H in
theorem atPt (h : Least C P) (t : Int) (i j : Nat) :
    C (t-pt U V X Y P a z i j) ↔ C (t+off V Y j+off U (X*a) i) := by
  rw [show t-pt U V X Y P a z i j=t+off V Y j+off U (X*a) i+P*(-z) by
    unfold pt; rw [Int.mul_neg];omega]
  exact (h _).mpr (Int.dvd_mul_right _ _) _
noncomputable def ind (C : Int → Prop) (t : Int) : Int := by
  classical
  exact if C t then 1 else 0
omit H in
theorem indP (C : Int → Prop) (t : Int) : 0 ≤ ind C t := by
  unfold ind; split <;> omega
omit H in
theorem indPer (C : Int → Prop) (s : Int) : inv (ind C) s ↔ Period C s := by
  classical
  unfold inv Period ind
  constructor
  · intro h t
    specialize h t
    split at h <;> split at h <;> simp_all
  intro h t
  simp only [h t]
theorem counts (h : Least C P) (T : Tiles (tile n m U V X Y P a z) C) (t : Int) :
    op m V Y (op n U (X*a) (ind C)) t = 1 := by
  classical
  obtain ⟨_,⟨⟨i,j,hi,hj,rfl⟩,hit⟩,uniq⟩ := T t
  have bad (k l : Nat) (hk : k<n) (hl : l<m) (ne : ¬(i=k ∧ j=l)) :
      ind C (t+off V Y l+off U (X*a) k) = 0 := by
    have neg : ¬ C (t+off V Y l+off U (X*a) k) := fun q =>
      ne (coords H hi hj hk hl (uniq _ ⟨⟨k,l,hk,hl,rfl⟩,(atPt h _ _ _).mpr q⟩).symm)
    simp [ind,neg]
  unfold op
  apply oneS hj
  · apply oneS hi
    · simp [ind,(atPt h _ _ _).mp hit]
    exact fun k hk ne => bad k j hk hj (fun e => ne e.1.symm)
  intro l hl ne
  rw [congS (h:=fun _ => 0) (fun k hk => bad k l hk hl (fun e => ne e.2.symm)),constS,Int.mul_zero]
end Fixed

/-! Exact periods of the graph witnesses. -/
namespace Fixed
set_option maxHeartbeats 3000000
def p (r L t : Int) : Int := if r ∣ t ∧ L ∣ t then 1 else 0
def q (M t : Int) : Int := if M ∣ t-1 then 1 else 0
def W (A B M L r t : Int) := A ∣ t-p r L t ∧ B ∣ t-q M t
variable {n m : Nat} {U V X Y P M L r a z d s : Int}
theorem dadd (h : d ∣ s) (t : Int) : d ∣ t+s ↔ d ∣ t := by
  constructor
  · intro g
    simpa using Int.dvd_sub g h
  exact fun g => Int.dvd_add g h
theorem pfix (a : r ∣ s) (b : L ∣ s) (t : Int) : p r L (t+s)=p r L t := by
  simp only [p,dadd a t,dadd b t]
theorem qfix (a : M ∣ s) (t : Int) : q M (t+s)=q M t := by
  simp only [q,show t+s-1=t-1+s by omega,dadd a (t-1)]
theorem wper (a : r ∣ M) (b : M ∣ s) (c : L ∣ s) (e : (n:Int) ∣ s) (g : (m:Int) ∣ s) :
    Period (W n m M L r) s := by
  intro t
  unfold W
  rw [pfix (Int.dvd_trans a b) c,qfix b,show t+s-p r L t=t-p r L t+s by omega,
    show t+s-q M t=t-q M t+s by omega,dadd e,dadd g]
theorem noUnit (h : 1<d) : ¬ d ∣ 1 := fun g => by have := Int.le_of_dvd (by decide) g;omega
theorem takeOne (h : 1<d) (b : d ∣ s) (e : d ∣ s-1) : False :=
  noUnit h (by have g := Int.dvd_sub b e; rwa [show s-(s-1)=1 by omega] at g)
variable (H : Ax n m M L U V X Y P) (hr : 1<r) (rm : r ∣ M)
include H hr rm
theorem leastW : Least (W n m M L r) P := by
  have w : W n m M L r U := by
    have a : p r L U=1 := ite_eq_left ⟨Int.dvd_trans rm H.uM,H.uL⟩
    have b : q M U=0 := ite_eq_right (takeOne H.hm H.uM)
    unfold W
    rw [a,b,Int.sub_zero]
    exact ⟨H.u1,H.uB⟩
  intro s
  constructor
  · intro g
    have go (k : Int) : W n m M L r (U+s*k) :=
      ((indPer _ _).mp (((indPer _ _).mpr g).mul k) U).mpr w
    have left (k : Int) (a : M ∣ k) (b : L ∣ k) : (n:Int) ∣ s*k ∧ (m:Int) ∣ s*k := by
      have h := go k
      unfold W at h
      rw [pfix (md s (Int.dvd_trans rm a)) (md s b),qfix (md s a),
        show U+s*k-p r L U=U-p r L U+s*k by omega,
        show U+s*k-q M U=U-q M U+s*k by omega,Int.add_comm (U-p r L U),Int.add_comm (U-q M U),
        dadd w.1,dadd w.2] at h
      exact h
    have A : (n:Int) ∣ s := by
      have h := Int.dvd_sub (left U H.uM H.uL).1 (md s H.u1)
      rwa [Int.mul_sub,Int.mul_one,show s*U-(s*U-s)=s by omega] at h
    have B : (m:Int) ∣ s := by
      have h := Int.dvd_sub (left V H.vM H.vL).2 (md s H.v1)
      rwa [Int.mul_sub,Int.mul_one,show s*V-(s*V-s)=s by omega] at h
    have l : L ∣ s := by
      have a := ((g U).mpr w).1
      unfold p at a
      split at a
      · rename_i k
        exact (dadd H.uL s).mp (by rw [Int.add_comm]; exact k.2)
      rw [Int.sub_zero,dadd A] at a
      exact (takeOne H.ha a H.u1).elim
    have h : M ∣ X+V-1 := by
      rw [show X+V-1=X-1+V by omega]
      exact Int.dvd_add H.x1 H.vM
    have wx : W n m M L r (X+V) := by
      have a : p r L (X+V)=0 := ite_eq_right fun z => takeOne hr z.1 (Int.dvd_trans rm h)
      have b : q M (X+V)=1 := ite_eq_left h
      unfold W
      rw [a,b,Int.sub_zero,show X+V-1=V-1+X by omega]
      exact ⟨Int.dvd_add H.xA H.vA,Int.dvd_add H.v1 H.xB⟩
    have b := ((g (X+V)).mpr wx).2
    refine H.joint A B ?_ l
    unfold q at b
    split at b
    · rename_i k
      rwa [show X+V+s-1=s+(X+V-1) by omega,dadd h] at k
    rw [Int.sub_zero,dadd B,Int.add_comm,dadd H.xB] at b
    exact (takeOne H.hb b H.v1).elim
  intro e
  exact wper rm (Int.dvd_trans H.pM e) (Int.dvd_trans H.pL e) (Int.dvd_trans H.pA e) (Int.dvd_trans H.pB e)
end Fixed

/-! Triangular decoding for every face. -/
namespace Fixed
set_option maxHeartbeats 3000000
def pick (n : Nat) (t v : Int) := ((v-t)%(n:Int)).toNat
variable {n m : Nat} {U V X Y P M L r a z : Int}
theorem small (h : 1<(n:Int)) (t v : Int) : pick n t v < n := by
  have := Int.emod_lt_of_pos (v-t) (by omega : 0<(n:Int))
  unfold pick;omega
theorem solve {d w : Int} (h : 1<(n:Int)) (x : (n:Int) ∣ d-1) (y : (n:Int) ∣ w)
    (t v : Int) {i : Nat} (hi : i<n) :
    (n:Int) ∣ t+off d w i-v ↔ i=pick n t v := by
  have e : (n:Int) ∣ off d w i-i := by
    unfold off
    rw [show d*(i:Int)+(if i=0 then w else 0)-i=(d-1)*i+(if i=0 then w else 0) by
      rw [Int.sub_mul,Int.one_mul];omega]
    refine Int.dvd_add (dm x _) ?_
    split
    · exact y
    exact Int.dvd_zero _
  rw [show t+off d w i-v=((i:Int)-(v-t))+(off d w i-i) by omega,dadd e,
    show ((n:Int) ∣ (i:Int)-(v-t)) ↔ (i:Int)%(n:Int)=(v-t)%(n:Int) from
      ⟨modEq,fun g => Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp g)⟩,
    Int.emod_eq_of_lt (by omega) (by omega)]
  have := Int.emod_nonneg (v-t) (by omega : (n:Int) ≠ 0)
  unfold pick;omega
variable (H : Ax n m M L U V X Y P) (hr : 1<r) (rm : r ∣ M)
include H hr rm
theorem positive (ra : r ∣ a) (z : Int) : Tiles (tile n m U V X Y P a z) (W n m M L r) := by
  intro t
  let D := X*a
  let R := fun i j => W n m M L r (t+off V Y j+off U D i)
  have red (i j : Nat) (hi : i<n) (hj : j<m) :
      R i j ↔ i=pick n t (p r L (t+off V Y j)) ∧ j=pick m t (q M (t+off U D i)) := by
    have A := offD H.vA H.yA j
    have B := offD H.uB (dm H.xB a) i
    have rp := offD (Int.dvd_trans rm H.uM) (md X ra) i
    have lp := offD H.uL (dm H.xL a) i
    have mq := offD H.vM H.yM j
    have eq : q M (t+off V Y j+off U D i) = q M (t+off U D i) := by
      rw [show t+off V Y j+off U D i=t+off U D i+off V Y j by omega,qfix mq]
    unfold R W
    rw [eq,pfix rp lp,
      show t+off V Y j+off U D i-p r L (t+off V Y j)=
        t+off U D i-p r L (t+off V Y j)+off V Y j by omega,
      show t+off V Y j+off U D i-q M (t+off U D i)=
        t+off V Y j-q M (t+off U D i)+off U D i by omega]
    unfold D
    rw [dadd A,dadd B,solve H.ha H.u1 (dm H.xA a) _ _ hi,solve H.hb H.v1 H.yB _ _ hj]
  have ex : ∃ i j, i<n ∧ j<m ∧ R i j ∧ ∀ k l, k<n → l<m → R k l → k=i ∧ l=j := by
    by_cases h : r ∣ t
    · have f (i : Nat) : q M (t+off U D i)=0 := by
        exact ite_eq_right fun g => takeOne hr (Int.dvd_add h (offD (Int.dvd_trans rm H.uM) (md X ra) i))
          (Int.dvd_trans rm g)
      let j := pick m t 0
      let i := pick n t (p r L (t+off V Y j))
      have hi : i<n := small H.ha _ _
      have hj : j<m := small H.hb _ _
      refine ⟨i,j,hi,hj,(red i j hi hj).mpr ⟨rfl,by rw [f]⟩,?_⟩
      intro k l hk hl e
      rw [red k l hk hl,f] at e
      exact ⟨e.1.trans (congrArg (fun b => pick n t (p r L (t+off V Y b))) e.2),e.2⟩
    have f (j : Nat) : p r L (t+off V Y j)=0 := by
      exact ite_eq_right fun e => h ((dadd (Int.dvd_trans rm (offD H.vM H.yM j)) t).mp e.1)
    let i := pick n t 0
    let j := pick m t (q M (t+off U D i))
    have hi : i<n := small H.ha _ _
    have hj : j<m := small H.hb _ _
    refine ⟨i,j,hi,hj,(red i j hi hj).mpr ⟨by rw [f],rfl⟩,?_⟩
    intro k l hk hl e
    rw [red k l hk hl,f] at e
    exact ⟨e.1,e.2.trans (congrArg (fun b => pick m t (q M (t+off U D b))) e.1)⟩
  obtain ⟨i,j,hi,hj,hit,uniq⟩ := ex
  have g := leastW H hr rm
  refine ⟨_,⟨⟨i,j,hi,hj,rfl⟩,(atPt g _ _ _).mpr hit⟩,?_⟩
  rintro _ ⟨⟨k,l,hk,hl,rfl⟩,hc⟩
  obtain ⟨rfl,rfl⟩ := uniq k l hk hl ((atPt g _ _ _).mp hc)
  rfl
end Fixed

/-! No full-period witness on a nonface. -/
namespace Fixed
set_option maxHeartbeats 4000000
variable {n m : Nat} {U V X Y P M L : Int}
variable (H : Ax n m M L U V X Y P)
include H
theorem spans : Span n U V X Y P := by
  intro r
  have h := H.ha
  have g := Int.emod_lt_of_pos r (by omega : 0 < (n:Int))
  have b := Int.emod_nonneg r (by omega : (n:Int) ≠ 0)
  obtain ⟨w,hw⟩ := H.ua
  refine ⟨(r%(n:Int)).toNat,r,r,r,w*(r/n),by omega,?_⟩
  rw [Int.toNat_of_nonneg b,← Int.mul_assoc P w,← hw,Int.mul_assoc U (n:Int)]
  have e := Int.emod_add_mul_ediv r (n:Int)
  have a : U*(r%n)+U*(n*(r/n))=U*r := by rw [← Int.mul_add,e]
  have l := congrArg (fun j : Int => j*r) H.one
  simp only [Int.add_mul,Int.one_mul] at l
  omega
theorem negative {I : Type} {a : I → Int} {S : I → Prop} {z : I → Int} {C : Int → Prop}
    (ne : ∃ i, S i) (gen : Gen M a S) (h : Least C P)
    (T : ∀ i, S i → Tiles (tile n m U V X Y P (a i) (z i)) C) : False := by
  let f := ind C
  have per : inv f P := (indPer _ _).mpr ((h P).mpr (Int.dvd_refl _))
  have hu := per.ofdvd H.ua
  have hv := per.ofdvd H.vb
  have hn : 2 ≤ n := by have := H.ha;omega
  have hm : 2 ≤ m := by have := H.hb;omega
  obtain ⟨k,hk⟩ := H.oddM
  obtain ⟨l,hl⟩ := H.oddL
  have odd (i : I) : ∃ b : Nat, inv f (X*a i*(2*(b:Int)+1)) := by
    refine ⟨k,?_⟩
    rw [← hk,show X*a i*M=X*M*a i by alg]
    exact (per.ofdvd H.xm).mul _
  have oy : ∃ b : Nat, inv f (Y*(2*(b:Int)+1)) := ⟨l,by rw [← hl];exact per.ofdvd H.yl⟩
  have split (i : I) (hi : S i) := pairSplit hn hm hu hv (odd i) oy (counts H h (T i hi))
  obtain ⟨i,hi⟩ := ne
  have cov (t : Int) : op n U (X*a i) (op m V Y f) t = 1 :=
    (commute (n:=n) (f:=f) (off U (X*a i)) (off V Y) m t).trans (counts H h (T i hi) t)
  have vertical := (pairSplit hm hn hv hu oy (odd i) cov).2.1
  let F := sum m V f
  have fp : inv F P := periodic (g:=fun i => V*i) per
  have fx : inv F X := gen F X (fp.ofdvd H.xm) (fun j hj => (split j hj).2.1)
  have bad : ¬ inv f Y := fun g =>
    takeOne H.hl (Int.dvd_trans H.pL ((h Y).mp ((indPer _ _).mp g))) H.y1
  have rig : inv f X := by
    refine gen f X (per.ofdvd H.xm) ?_
    intro j hj
    exact force hn (indP C) (sumBound (by exact indP C) (by omega : 0<m)) (split i hi).1
      (rotate hv) fx fp (spans H) vertical bad (split j hj).2.1 (split j hj).2.2
  exact takeOne H.hm (Int.dvd_trans H.pM ((h X).mp ((indPer _ _).mp rig))) H.x1
end Fixed

/-! Factoring a size that is not a prime power. -/
namespace Fixed
set_option maxHeartbeats 3000000
def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def PrimePower (N : Nat) := ∃ p k : Nat, Prime p ∧ 0 < k ∧ N = p^k
theorem minimum (R : Nat → Prop) (ex : ∃ k, R k) :
    ∃ k, R k ∧ ∀ i, R i → k ≤ i := by
  classical
  obtain ⟨k,h⟩ := ex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃ i, i<k ∧ R i
    · obtain ⟨i,hi,a⟩ := e
      exact ih i hi a
    exact ⟨k,h,fun i g => Nat.le_of_not_lt fun a => e ⟨i,a,g⟩⟩
theorem first (N : Nat) (h : 1<N) : ∃ p, Prime p ∧ p ∣ N := by
  obtain ⟨p,⟨hp,d⟩,lo⟩ := minimum (fun x => 1<x ∧ x ∣ N) ⟨N,h,Nat.dvd_refl _⟩
  refine ⟨p,⟨hp,?_⟩,d⟩
  intro a e
  by_cases g : 1<a
  · have := lo a ⟨g,Nat.dvd_trans e d⟩
    have := Nat.le_of_dvd (by omega : 0<p) e
    omega
  have := Nat.pos_of_dvd_of_pos e (by omega : 0<p)
  omega
theorem strip (p N : Nat) (h : 1<p) (g : 0<N) :
    ∃ k r : Nat, N=p^k*r ∧ 0<r ∧ ¬p ∣ r := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases e : p ∣ N
    · obtain ⟨t,rfl⟩ := e
      have ht : 0<t := Nat.pos_of_mul_pos_left g
      have small := Nat.mul_lt_mul_of_pos_right h ht
      rw [Nat.one_mul] at small
      obtain ⟨k,r,a,b,c⟩ := ih t small ht
      exact ⟨k+1,r,by rw [Nat.pow_succ,Nat.mul_comm (p^k) p,Nat.mul_assoc,← a],b,c⟩
    exact ⟨0,N,by simp,g,e⟩
theorem bez (p r : Nat) (hp : Prime p) (hn : ¬p ∣ r) : ∃ a b : Int, p*a+r*b=1 := by
  let R := fun k : Nat => 0<k ∧ ∃ a b : Int, (k:Int)=p*a+r*b
  obtain ⟨d,⟨hd,a,b,e⟩,low⟩ := minimum R ⟨p,by have := hp.1;omega,1,0,by simp⟩
  have div (s t : Int) : (d:Int) ∣ (p*s+r*t) := by
    let z := p*s+r*t
    have pos : 0<(d:Int) := by omega
    have h := Int.emod_nonneg z (by omega : (d:Int) ≠ 0)
    have l := Int.emod_lt_of_pos z pos
    apply Int.dvd_of_emod_eq_zero
    change z%d=0
    by_cases g : z%d=0
    · exact g
    let w := z/d
    have eq : z%d=z-d*w := by
      have k := Int.emod_add_mul_ediv z (d:Int)
      unfold w;omega
    have m := low (z%d).toNat ⟨by omega,s-a*w,t-b*w,by
      rw [Int.toNat_of_nonneg h,eq,e]
      unfold z
      alg⟩
    omega
  have dp := div 1 0
  have dr := div 0 1
  simp only [Int.mul_one,Int.mul_zero,Int.add_zero,Int.zero_add,Int.ofNat_dvd] at dp dr
  rcases hp.2 d dp with h|h
  · subst d; exact ⟨a,b,e.symm⟩
  subst d;exact (hn dr).elim
theorem powerBez {p r : Nat} (e : ∃ a b : Int, p*a+r*b=1) (k : Nat) :
    ∃ s t : Int, ((p^k:Nat):Int)*s+r*t=1 := by
  obtain ⟨a,b,h⟩ := e
  induction k with
  | zero => exact ⟨1,0,by simp⟩
  | succ k ih =>
    obtain ⟨s,t,g⟩ := ih
    refine ⟨s*a,t+((p^k:Nat):Int)*s*b,?_⟩
    rw [Nat.pow_succ,Int.natCast_mul,
      show ((p^k:Nat):Int)*p*(s*a)+r*(t+((p^k:Nat):Int)*s*b)=
        ((p^k:Nat):Int)*s*(p*a+r*b)+r*t by alg,h,Int.mul_one,g]
theorem factor {N : Nat} (h : 1<N) (bad : ¬PrimePower N) :
    ∃ n m : Nat, 2≤n ∧ 2≤m ∧ N=n*m ∧ ∃ s t : Int, m*s+n*t=1 := by
  obtain ⟨p,hp,d⟩ := first N h
  obtain ⟨k,r,e,hr,nd⟩ := strip p N hp.1 (by omega)
  have hk : 0<k := by
    by_cases z : k=0
    · subst k; simp only [Nat.pow_zero,Nat.one_mul] at e;rw [e] at d;contradiction
    omega
  have large : 1<r := by
    by_cases z : r=1
    · rw [z,Nat.mul_one] at e;exact (bad ⟨p,k,hp,hk,e⟩).elim
    omega
  have big : 1<p^k := by
    cases k with
    | zero => omega
    | succ k =>
      have a := hp.1
      have b := Nat.pow_pos (n:=k) (by omega : 0<p)
      have l := Nat.mul_le_mul_right p (show 1≤p^k by omega)
      rw [Nat.one_mul] at l
      rw [Nat.pow_succ];omega
  exact ⟨r,p^k,large,big,e.trans (Nat.mul_comm _ _),powerBez (bez p r hp nd) k⟩
end Fixed

/-! Cardinality, ordinary lattice and the endpoint. -/
namespace Fixed
set_option maxHeartbeats 4000000
def Cardinality (N : Nat) (T : Int → Prop) :=
  ∃ f : Fin N → Int, (∀ i j, f i = f j → i=j) ∧ ∀ w, T w ↔ ∃ i, w=f i
theorem flatten {n m : Nat} {T : Int → Prop} (hm : 2≤m) (h : Size n m T) :
    Cardinality (n*m) T := by
  obtain ⟨g,inj,eq⟩ := h
  have pos : 0<m := by omega
  let u : Fin (n*m) → Fin n := fun i => ⟨i.val/m,(Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩
  let v : Fin (n*m) → Fin m := fun i => ⟨i.val%m,Nat.mod_lt _ pos⟩
  refine ⟨fun i => g (u i) (v i),?_,?_⟩
  · intro i j e
    obtain ⟨a,b⟩ := inj _ _ _ _ e
    have p : i.val/m=j.val/m := congrArg Fin.val a
    have q : i.val%m=j.val%m := congrArg Fin.val b
    apply Fin.ext
    have h := Nat.div_add_mod i.val m
    rw [p,q,Nat.div_add_mod] at h
    exact h.symm
  intro w
  rw [eq]
  constructor
  · rintro ⟨i,j,rfl⟩
    let k := m*i.val+j.val
    have a : k/m=i.val := by unfold k;rw [Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
    have b : k%m=j.val := by unfold k;rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
    let l : Fin (n*m) := ⟨k,(Nat.div_lt_iff_lt_mul pos).mp (by rw [a];exact i.isLt)⟩
    exact ⟨l,show g i j = g (u l) (v l) by rw [show u l=i from Fin.ext a,show v l=j from Fin.ext b]⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,_,rfl⟩

theorem lattice {n m : Nat} {U V X Y P M L : Int} (H : Ax n m M L U V X Y P)
    (cop : ∃ s t : Int, m*s+n*t=1) (a z : Int) :
    Tiles (tile n m U V X Y P a z) (fun x => ((n*m:Nat):Int) ∣ x) := by
  obtain ⟨s,b,e⟩ := cop
  have crt (x : Int) : ((n*m:Nat):Int) ∣ x ↔ (n:Int) ∣ x ∧ (m:Int) ∣ x := by
    rw [Int.natCast_mul]
    constructor
    · intro h
      exact ⟨Int.dvd_trans (Int.dvd_mul_right _ _) h,Int.dvd_trans (Int.dvd_mul_left _ _) h⟩
    rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    exact ⟨c*s+d*b,calc
      x = x*((m:Int)*s+n*b) := by rw [e,Int.mul_one]
      _ = (n*c)*(m*s)+(m*d)*(n*b) := by rw [Int.mul_add,← hc,← hd]
      _ = (n:Int)*m*(c*s+d*b) := by alg⟩
  intro t
  have ok (i j : Nat) (hi : i<n) (hj : j<m) :
      ((n*m:Nat):Int) ∣ t-pt U V X Y P a z i j ↔ i=pick n t 0 ∧ j=pick m t 0 := by
    rw [crt, ← solve H.ha H.u1 (dm H.xA a) t 0 hi, ← solve H.hb H.v1 H.yB t 0 hj]
    unfold pt
    have A := Int.dvd_sub (offD H.vA H.yA j) (dm H.pA z)
    have B := Int.dvd_sub (offD H.uB (dm H.xB a) i) (dm H.pB z)
    have ha := dadd A (t+off U (X*a) i-0)
    have hb := dadd B (t+off V Y j-0)
    rw [show t+off U (X*a) i-0+(off V Y j-P*z)=t-(P*z-(off V Y j+off U (X*a) i)) by omega] at ha
    rw [show t+off V Y j-0+(off U (X*a) i-P*z)=t-(P*z-(off V Y j+off U (X*a) i)) by omega] at hb
    rw [ha,hb]
  have hi := small H.ha t 0
  have hj := small H.hb t 0
  refine ⟨_,⟨⟨_,_,hi,hj,rfl⟩,(ok _ _ hi hj).mpr ⟨rfl,rfl⟩⟩,?_⟩
  rintro _ ⟨⟨i,j,gi,gj,rfl⟩,h⟩
  obtain ⟨rfl,rfl⟩ := (ok _ _ gi gj).mp h
  rfl

theorem universality {N : Nat} (h : 1<N) (bad : ¬PrimePower N)
    (v : Nat) (fs : List (Fin v → Prop)) :
    ∃ (P : Int) (T : Fin v → Int → Prop), 0 < P ∧ (∀ i, Cardinality N (T i)) ∧
      (∀ i j, T i=T j → i=j) ∧ (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
      ∀ S : Fin v → Prop, (∃ i, S i) →
      (Face fs S ↔ ∃ C, Least C P ∧ ∀ i, S i → Tiles (T i) C) := by
  obtain ⟨n,m,hn,hm,rfl,cp⟩ := factor h bad
  obtain ⟨s,t,e⟩ := cp
  let L := 1+2*(n:Int)*m
  have big := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) (by omega : (0:Int)<n)) (by omega : (0:Int)<m)
  have hl : 1<L := by unfold L;omega
  have c : 1<2*(n:Int)*m*L := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2*(n:Int)*m by omega) (by omega : 0 ≤ L)
    rw [Int.mul_one,Int.mul_comm L] at this
    omega
  obtain ⟨M,a,hM,hz,code⟩ := encode _ c fs
  obtain ⟨U,V,X,Y,P,H⟩ := buildAx (by omega : 1<(n:Int)) (by omega : 1<(m:Int)) hM hl e rfl hz
  refine ⟨P,fun i => tile n m U V X Y P (a i) i.val,H.pp,fun i => flatten hm (size H _ _),?_,fun i => lattice H ⟨s,t,e⟩ _ _,?_⟩
  · intro i j g
    have h := separate H g
    exact Fin.ext (by omega)
  intro S ne
  constructor
  · intro h
    obtain ⟨r,hr,rm,g⟩ := (code S ne).1 h
    exact ⟨W n m M L r,leastW H hr rm,fun i hi => positive H hr rm (g i hi) _⟩
  rintro ⟨C,h,T⟩
  exact Classical.byContradiction fun bad =>
    negative H (z:=fun i => i.val) ne ((code S ne).2 bad) h T

#print axioms universality
end Fixed


namespace Fixed
set_option maxHeartbeats 3000000

def Down {I : Type} (K : (I → Prop) → Prop) :=
  ∀ S T, (∀ i, S i → T i) → K T → K S

def Spectrum {I : Type} (T : I → Int → Prop) (P : Int) (S : I → Prop) :=
  ∃ C, Least C P ∧ ∀ i, S i → Tiles (T i) C

-- Target: choose every tile before seeing even the compatibility rule.
def Selector (N v : Nat) :=
  ∃ (Q : Int) (T : Fin v → Int → Prop), 0 < Q ∧ (∀ i, Cardinality N (T i)) ∧
    (∀ i j, T i = T j → i = j) ∧ (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
    ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S)

variable {I : Type} {c M D : Int} {a b : I → Int} {fs : List (I → Prop)}

theorem changeCode (h : Code c D a fs) (e : ∀ i, D ∣ b i - a i) :
    Code c D b fs := by
  refine ⟨h.1,h.2.1,?_⟩
  intro S ne
  obtain ⟨yes,no⟩ := h.2.2 S ne
  constructor
  · intro f
    obtain ⟨r,hr,rd,g⟩ := yes f
    refine ⟨r,hr,rd,fun i hi => ?_⟩
    simpa using Int.dvd_add (Int.dvd_trans rd (e i)) (g i hi)
  intro f w X per sel
  apply no f w X per
  intro i hi
  have step := per.ofdvd (show X*D ∣ X*(b i-a i) from by obtain ⟨k,hk⟩ := e i; exact ⟨k,by rw [hk,Int.mul_assoc]⟩)
  have p := (sel i hi).add (step.mul (-1))
  rwa [Int.mul_sub,Int.mul_neg_one,show X*b i + -(X*b i-X*a i) = X*a i by omega] at p

-- One new coprime modulus per requested family. The old residues survive.
theorem simultaneous (c : Int) (hc : 1 < c) (F : List (List (I → Prop))) :
    ∃ (M : Int) (a : I → Int), 1 < M ∧ (∃ k, M = 1+c*k) ∧
      ∀ fs ∈ F, ∃ D, D ∣ M ∧ Code c D a fs := by
  induction F with
  | nil => exact ⟨1+c,fun _ => 0,by omega,⟨1,by simp⟩,by simp⟩
  | cons fs F ih =>
    obtain ⟨M,a,hm,⟨t,ht⟩,old⟩ := ih
    have cm : 1 < c*M := by
      have := Int.mul_lt_mul_of_pos_left hm (by omega : 0<c)
      rw [Int.mul_one] at this
      omega
    obtain ⟨R,b,hr,⟨k,hk⟩,new⟩ := encode _ cm fs
    let d := fun i => a i + c*M*k*(a i-b i)
    have big := Int.mul_lt_mul_of_pos_left hr (by omega : 0<M)
    rw [Int.mul_one] at big
    refine ⟨M*R,d,by omega,⟨t+M*M*k,?_⟩,?_⟩
    · rw [hk,Int.mul_add,Int.mul_one,Int.mul_add c t,← Int.add_assoc,← ht]
      alg
    intro g hg
    rcases List.mem_cons.mp hg with rfl | mem
    · refine ⟨R,Int.dvd_mul_left _ _,changeCode ⟨hr,⟨M*k,by rw [hk,Int.mul_assoc]⟩,new⟩ ?_⟩
      intro i
      exact ⟨a i-b i,by unfold d; rw [hk]; alg⟩
    obtain ⟨D,div,hD⟩ := old g mem
    refine ⟨D,dm div R,changeCode hD ?_⟩
    intro i
    unfold d
    rw [show ∀ x : Int, a i + x - a i = x by intro x; omega]
    exact dm (dm (md c div) k) _

variable {A B L U V X Y P Q : Int}

-- The original coordinate shifts still work in every quotient.
theorem project (H : Ax A B M L U V X Y Q)
    {u v x y : Int} (J : Ax A B D L u v x y P) (d : D ∣ M) :
    P ∣ Q ∧ Ax A B D L U V X Y P := by
  have pq := J.joint H.pA H.pB (Int.dvd_trans d H.pM) H.pL
  exact ⟨pq,J.ha,J.hb,J.hm,J.hl,J.pp,H.one,Int.dvd_trans pq H.ua,
    Int.dvd_trans pq H.vb,J.joint (dm H.xA _) (dm H.xB _) (Int.dvd_mul_left _ _) (dm H.xL _),
    Int.dvd_trans pq H.yl,H.uB,Int.dvd_trans d H.uM,H.uL,H.vA,Int.dvd_trans d H.vM,
    H.vL,H.xA,H.xB,H.xL,H.yA,H.yB,Int.dvd_trans d H.yM,J.pA,J.pB,J.pM,J.pL,J.oddM,J.oddL⟩

theorem enumerate (l : List I) :
    ∃ ps : List (I → Prop), ∀ p : I → Prop, (∀ i, p i → i ∈ l) → p ∈ ps := by
  classical
  induction l with
  | nil =>
    refine ⟨[fun _ => False],fun p h => List.mem_singleton.mpr ?_⟩
    funext i
    exact propext ⟨fun hi => by simpa using h i hi,False.elim⟩
  | cons x l ih =>
    obtain ⟨ps,h⟩ := ih
    refine ⟨ps ++ ps.map (fun p i => i=x ∨ p i),fun p hp => ?_⟩
    by_cases hx : p x
    · apply List.mem_append_right
      refine List.mem_map.mpr ⟨fun i => p i ∧ i ≠ x,h _ ?_,?_⟩
      · intro i hi
        exact (List.mem_cons.mp (hp i hi.1)).resolve_left hi.2
      funext i
      apply propext
      constructor
      · rintro (rfl | g)
        · exact hx
        exact g.1
      intro g
      by_cases e : i=x
      · exact .inl e
      exact .inr ⟨g,e⟩
    apply List.mem_append_left
    exact h p fun i hi => (List.mem_cons.mp (hp i hi)).resolve_left (fun e => hx (e ▸ hi))

theorem allRules (v : Nat) :
    ∃ F : List (List (Fin v → Prop)), ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ fs ∈ F, ∀ S, K S ↔ Face fs S := by
  classical
  obtain ⟨ps,h⟩ := enumerate (List.finRange v)
  have full (p : Fin v → Prop) := h p (by simp)
  obtain ⟨ks,g⟩ := enumerate ps
  refine ⟨ks.map (fun K => ps.filter (fun p => decide (K p))),fun K down => ?_⟩
  refine ⟨_,List.mem_map_of_mem (f:=fun K => ps.filter (fun p => decide (K p)))
    (g K (fun i _ => full i)),?_⟩
  intro S
  constructor
  · intro hs
    exact ⟨S,List.mem_filter.mpr ⟨full S,decide_eq_true hs⟩,fun _ hi => hi⟩
  rintro ⟨T,mem,sub⟩
  exact down S T sub (of_decide_eq_true (List.mem_filter.mp mem).2)

-- The singleton tests even distinguish tiles by their sets of complements.
theorem period_selector {N : Nat} (h : 1<N) (bad : ¬PrimePower N) (v : Nat) :
    Selector N v := by
  obtain ⟨n,m,hn,hm,rfl,cp⟩ := factor h bad
  obtain ⟨s,t,e⟩ := cp
  let L := 1+2*(n:Int)*m
  have big := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) (by omega : (0:Int)<n)) (by omega : (0:Int)<m)
  have hl : 1<L := by unfold L;omega
  have c : 1<2*(n:Int)*m*L := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2*(n:Int)*m by omega) (by omega : 0 ≤ L)
    rw [Int.mul_one,Int.mul_comm L] at this
    omega
  obtain ⟨F,cover⟩ := allRules v
  obtain ⟨M,a,hM,hz,codes⟩ := simultaneous _ c F
  obtain ⟨U,V,X,Y,Q,H⟩ := buildAx (by omega : 1<(n:Int)) (by omega : 1<(m:Int)) hM hl e rfl hz
  let T := fun i : Fin v => tile n m U V X Y Q (a i) 0
  have rule (K : (Fin v → Prop) → Prop) (down : Down K) :
      ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S) := by
    obtain ⟨fs,mem,eq⟩ := cover K down
    obtain ⟨D,d,hd,z,code⟩ := codes fs mem
    obtain ⟨u,w,x,y,P,J⟩ := buildAx H.ha H.hb hd hl e rfl z
    obtain ⟨pq,G⟩ := project H J d
    refine ⟨P,J.pp,pq,?_⟩
    intro S ne
    rw [eq S]
    have same (i : Fin v) : T i = tile n m U V X Y P (a i) 0 := by
      funext w
      simp only [T,tile,pt,Int.mul_zero]
    constructor
    · intro f
      obtain ⟨r,hr,rm,g⟩ := (code S ne).1 f
      refine ⟨W n m D L r,leastW G hr rm,fun i hi => ?_⟩
      rw [same]
      exact positive G hr rm (g i hi) _
    rintro ⟨C,least,tiles⟩
    apply Classical.byContradiction
    intro nf
    apply negative G (z:=fun _ => 0) ne ((code S ne).2 nf) least
    intro i hi
    rw [← same]
    exact tiles i hi
  refine ⟨Q,T,H.pp,fun i => flatten hm (size H _ _),?_,fun i => lattice H ⟨s,t,e⟩ _ _,rule⟩
  intro i j eq
  obtain ⟨P,_,_,test⟩ := rule (fun S => ∀ k, S k → i=k)
    (fun _ _ sub yes k hk => yes k (sub k hk))
  obtain ⟨C,least,tiles⟩ := (test (fun k => i=k) ⟨i,rfl⟩).mp (fun _ h => h)
  apply (test (fun k => j=k) ⟨j,rfl⟩).mpr _ j rfl
  refine ⟨C,least,?_⟩
  rintro k rfl
  rw [← eq]
  exact tiles i rfl

#print axioms period_selector

theorem six_selector (v : Nat) : Selector 6 v := by
  apply period_selector (by decide)
  rintro ⟨p,k,hp,_,e⟩
  have div (r : Nat) (hr : r ∣ 6) (big : 1 < r) : p ∣ r := by
    apply Classical.byContradiction
    intro no
    obtain ⟨s,t,eq⟩ := powerBez (bez p r hp no) k
    rw [← e] at eq
    have d : (r:Int) ∣ (1:Int) := by
      rw [← eq]
      exact Int.dvd_add (dm (by exact_mod_cast hr) _) (Int.dvd_mul_right _ _)
    have : r ∣ 1 := Int.ofNat_dvd.mp d
    exact Nat.not_le_of_gt big (Nat.le_of_dvd (by decide) this)
  have two := div 2 (by decide) (by decide)
  have three := div 3 (by decide) (by decide)
  have one : p ∣ 1 := Nat.dvd_sub three two
  exact Nat.not_le_of_gt hp.1 (Nat.le_of_dvd (by decide) one)

#print axioms six_selector
end Fixed

/-! Strengthening from Svyable/500 PR #384, exact head 9fa58d23. -/

namespace Fixed

/-- Translating a tile and its complement in opposite directions preserves tiling. -/
theorem tiles_shift {T C : Int → Prop} (x : Int) (h : Tiles T C) :
    Tiles (fun w => T (w + x)) (fun u => C (u - x)) := by
  intro t
  obtain ⟨a,⟨ta,ca⟩,u⟩ := h t
  refine ⟨a - x,⟨?_,?_⟩,?_⟩
  · show T (a - x + x)
    rwa [show a - x + x = a by omega]
  · show C (t - (a - x) - x)
    rwa [show t - (a - x) - x = t - a by omega]
  rintro b ⟨tb,cb⟩
  have cb' : C (t - (b + x)) := by
    have : C (t - b - x) := cb
    rwa [show t - b - x = t - (b + x) by omega] at this
  have := u (b + x) ⟨tb,cb'⟩
  omega

/-- Translation does not change the group of periods. -/
theorem least_shift {C : Int → Prop} {P : Int} (x : Int) (h : Least C P) :
    Least (fun u => C (u - x)) P := by
  intro s
  rw [← h s]
  constructor
  · intro p t
    have := p (t + x)
    simp only at this
    rwa [show t + x + s - x = t + s by omega, show t + x - x = t by omega] at this
  · intro p t
    show C (t + s - x) ↔ C (t - x)
    rw [show t + s - x = t - x + s by omega]
    exact p _

/-- If a rule-realizing family is fixed, no tile is a translate of another one. -/
theorem translate_distinct {v : Nat} {T : Fin v → Int → Prop}
    (rule : ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ P : Int, 0 < P ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S))
    (i j : Fin v) (x : Int) (hx : ∀ w, T i w ↔ T j (w + x)) : i = j := by
  obtain ⟨P,_,test⟩ := rule (fun S => ∀ k, S k → i = k)
    (fun _ _ sub yes k hk => yes k (sub k hk))
  obtain ⟨C,least,tiles⟩ := (test (fun k => i = k) ⟨i,rfl⟩).mp (fun _ h => h)
  have ti := tiles i rfl
  have same : T i = fun w => T j (w + x) := funext fun w => propext (hx w)
  rw [same] at ti
  have tj := tiles_shift (-x) ti
  simp only [show ∀ w, w + -x + x = w by intro w; omega] at tj
  apply (test (fun k => j = k) ⟨j,rfl⟩).mpr _ j rfl
  refine ⟨_,least_shift (-x) least,?_⟩
  rintro k rfl
  exact tj

/-- The period selector with distinctness strengthened to distinctness up to translation. -/
theorem period_selector_translates {N : Nat} (h : 1 < N) (bad : ¬PrimePower N) (v : Nat) :
    ∃ (Q : Int) (T : Fin v → Int → Prop), 0 < Q ∧ (∀ i, Cardinality N (T i)) ∧
      (∀ i j (x : Int), (∀ w, T i w ↔ T j (w + x)) → i = j) ∧
      (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
      ∀ K : (Fin v → Prop) → Prop, Down K →
        ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S) := by
  obtain ⟨Q,T,q,card,_,lat,rule⟩ := period_selector h bad v
  refine ⟨Q,T,q,card,fun i j x hx => translate_distinct ?_ i j x hx,lat,rule⟩
  intro K down
  obtain ⟨P,p,_,r⟩ := rule K down
  exact ⟨P,p,r⟩

#print axioms period_selector_translates
end Fixed
