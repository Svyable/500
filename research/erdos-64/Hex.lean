import Init

namespace Hex
variable {V : Type}

/-- Between consecutive left vertices put a common right neighbor. -/
def links (E : V → V → Prop) (start : V) : List V → List V → Prop
  | [x], [y] => E x y ∧ E start y
  | x :: z :: xs, y :: ys => E x y ∧ E z y ∧ links E start (z :: xs) ys
  | _, _ => False

/-- A simple cycle in the bipartite graph on two disjoint copies of V.
The two vertex lists may overlap across parts. -/
def Cycle (E : V → V → Prop) : Prop :=
  ∃ (x : V) (xs ys : List V),
    ((x::xs).length = 2 ∨ (x::xs).length = 4 ∨ (x::xs).length = 8) ∧
    (x::xs).Nodup ∧ ys.Nodup ∧ links E x (x::xs) ys

def Edge (a b : V → V) (x y : V) := x = y ∨ a x = y ∨ b x = y
def Good (a b : V → V) (x : V) := a (b x) = b (a x)

structure Separate (a b : V → V) : Prop where
  ia : Function.Injective a
  ib : Function.Injective b
  fa : ∀ x, a x ≠ x
  fb : ∀ x, b x ≠ x
  ab : ∀ x, a x ≠ b x

variable {a b : V → V} {E : V → V → Prop}

theorem square (hn : ¬ Cycle E) {p q x y : V} (hp : p ≠ q) (hx : x ≠ y)
    (h₁ : E p x) (h₂ : E q x) (h₃ : E q y) (h₄ : E p y) : False :=
  hn ⟨p,[q],[x,y],.inl rfl, by simp [hp], by simp [hx], h₁,h₂,h₃,h₄⟩

set_option maxHeartbeats 2000000
theorem boundary (sep : Separate a b) (ed : ∀ i j, Edge a b i j → E i j)
    (p q x y z r s t u v : V)
    (ap : a p = x) (bp : b p = q) (aq : a q = y)
    (ax : a x = r) (bx : b x = y) (ay : a y = s) (byz : b y = z)
    (az : a z = t) (ar : a r = u) (br : b r = s)
    (asv : a s = v) (bs : b s = t) (bu : b u = v) : Cycle E := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨ia, ib, fa, fb, ab⟩ := sep
  have I (i : V) := ed i i (.inl rfl)
  have A (i : V) := ed i (a i) (.inr (.inl rfl))
  have B (i : V) := ed i (b i) (.inr (.inr rfl))
  have epx : E p x := by simpa only [ap] using A p
  have npx : p ≠ x := by have := fa p; grind only
  have eqy : E q y := by simpa only [aq] using A q
  have nqy : q ≠ y := by have := fa q; grind only
  have exr : E x r := by simpa only [ax] using A x
  have nxr : x ≠ r := by have := fa x; grind only
  have eys : E y s := by simpa only [ay] using A y
  have nys : y ≠ s := by have := fa y; grind only
  have ezt : E z t := by simpa only [az] using A z
  have nzt : z ≠ t := by have := fa z; grind only
  have eru : E r u := by simpa only [ar] using A r
  have nru : r ≠ u := by have := fa r; grind only
  have esv : E s v := by simpa only [asv] using A s
  have nsv : s ≠ v := by have := fa s; grind only
  have epq : E p q := by simpa only [bp] using B p
  have npq : p ≠ q := by have := fb p; grind only
  have exy : E x y := by simpa only [bx] using B x
  have nxy : x ≠ y := by have := fb x; grind only
  have eyz : E y z := by simpa only [byz] using B y
  have nyz : y ≠ z := by have := fb y; grind only
  have ers : E r s := by simpa only [br] using B r
  have nrs : r ≠ s := by have := fb r; grind only
  have est : E s t := by simpa only [bs] using B s
  have nst : s ≠ t := by have := fb s; grind only
  have euv : E u v := by simpa only [bu] using B u
  have nuv : u ≠ v := by have := fb u; grind only
  have nxq : x ≠ q := by have := ab p; grind only
  have nus : u ≠ s := by have := ab r; grind only
  have nvt : v ≠ t := by have := ab s; grind only
  have nry : r ≠ y := by have := ab x; grind only
  have nsz : s ≠ z := by have := ab y; grind only
  have npy : p ≠ y := by
    intro he
    exact square hn (p := p) (q := x) (x := x) (y := y) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have npr : p ≠ r := by
    intro he
    exact square hn (p := p) (q := x) (x := x) (y := r) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have nqr : q ≠ r := by
    intro he
    exact square hn (p := p) (q := x) (x := x) (y := q) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have nxz : x ≠ z := by
    intro he
    exact square hn (p := x) (q := y) (x := y) (y := z) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have nxs : x ≠ s := by
    intro he
    exact square hn (p := x) (q := r) (x := r) (y := x) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have nxu : x ≠ u := by
    intro he
    exact square hn (p := x) (q := r) (x := r) (y := u) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have nzr : z ≠ r := by
    intro he
    exact square hn (p := x) (q := y) (x := y) (y := r) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have nzu : z ≠ u := by
    intro he
    exact square hn (p := y) (q := r) (x := z) (y := s) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only) (by grind only)
  have nqz : q ≠ z := by intro h; have := @ib p y; grind only
  have nqs : q ≠ s := by intro h; have := @ib p r; grind only
  have nyt : y ≠ t := by intro h; have := @ia q z; grind only
  have nyu : y ≠ u := by intro h; have := @ia q r; grind only
  have nyv : y ≠ v := by intro h; have := @ia q s; grind only
  have nzv : z ≠ v := by intro h; have := @ib y u; grind only
  have nrt : r ≠ t := by intro h; have := @ia x z; grind only
  have nrv : r ≠ v := by intro h; have := @ia x s; grind only
  have ntu : t ≠ u := by intro h; have := @ia z r; grind only
  have npz : p ≠ z := by
    intro he
    refine hn ⟨p,[q,y,s],[q,y,s,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  have nps : p ≠ s := by
    intro he
    refine hn ⟨p,[z,y,x],[q,z,y,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  have npu : p ≠ u := by
    intro he
    refine hn ⟨p,[s,y,x],[q,s,y,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  have nqu : q ≠ u := by
    intro he
    refine hn ⟨p,[r,y,x],[q,s,y,x], by simp, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
    · simp only [links]; grind only
  refine hn ⟨p,[q,y,z,s,u,r,x],[q,y,z,t,v,u,r,x], by simp, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind only
  · simp only [links]; grind only

/-- Four commutations in a triangle with a tail suffice. -/
theorem patch (sep : Separate a b) (ed : ∀ i j, Edge a b i j → E i j)
    (p x : V) (ap : a p = x) (hp : Good a b p)
    (hx : Good a b x) (hr : Good a b (a x)) (hy : Good a b (b x)) : Cycle E := by
  subst x
  exact boundary sep ed p (b p) (a p) (b (a p)) (b (b (a p))) (a (a p))
    (a (b (a p))) (a (b (b (a p)))) (a (a (a p))) (a (a (b (a p))))
    rfl rfl hp rfl rfl rfl rfl rfl rfl hx.symm rfl hy.symm
    (by unfold Good at *; rw [← hr, ← hx])

theorem Separate.swap (s : Separate a b) : Separate b a :=
  ⟨s.ib, s.ia, s.fb, s.fa, fun x => (s.ab x).symm⟩

variable {A B : V → V}

structure Inverses (a A : V → V) : Prop where
  left : ∀ x, A (a x) = x
  right : ∀ x, a (A x) = x

theorem Inverses.symm (h : Inverses a A) : Inverses A a := ⟨h.right,h.left⟩

theorem mirror (ha : Inverses a A) (hb : Inverses b B) (s : Separate a b) :
    Separate A B := by
  obtain ⟨al,ar⟩ := ha
  obtain ⟨bl,br⟩ := hb
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_⟩
  · exact (ar x).symm.trans ((congrArg a h).trans (ar y))
  · exact (br x).symm.trans ((congrArg b h).trans (br y))
  · apply s.fa x; simpa only [h] using ar x
  · apply s.fb x; simpa only [h] using br x
  · apply s.ab (A x); rw [ar, h, br]

theorem transport (ha : Inverses a A) (hb : Inverses b B) (x : V) :
    Good A B (a (b x)) ↔ Good a b x := by
  unfold Good
  rw [ha.left, hb.left]
  constructor
  · intro h
    have e := congrArg a h
    rw [ha.right] at e
    simpa only [hb.right] using congrArg b e
  · intro h
    rw [h, hb.left, ha.left]

theorem obstruction (s : Separate a b) (ha : Inverses a A) (hb : Inverses b B)
    (ed : ∀ i j, Edge a b i j → E i j) (hn : ¬ Cycle E)
    (x : V) (hx : Good a b x) (hr : Good a b (a x)) (hy : Good a b (b x)) :
    ¬ Good A B (A (a (b x))) ∧ ¬ Good A B (B (a (b x))) := by
  have one {c d C D : V → V} (sc : Separate c d) (hc : Inverses c C)
      (hd : Inverses d D) (e : ∀ i j, Edge c d i j → E i j)
      (h : Good c d x) (r : Good c d (c x)) (y : Good c d (d x))
      (t : Good C D (C (c (d x)))) : False := by
    rw [hc.left] at t
    unfold Good at t
    rw [hd.left] at t
    have u := congrArg d t
    rw [hd.right] at u
    apply hn
    apply patch sc e (C x) x (hc.right x) _ h r y
    unfold Good
    rw [u, hc.right, hc.right]
  constructor
  · exact one s ha hb ed hx hr hy
  · unfold Good at hx
    rw [hx]
    intro h
    apply one s.swap hb ha _ hx.symm hy.symm hr.symm (Eq.symm h)
    intro i j he
    apply ed
    unfold Edge at *
    grind only

def Hit (E : V → V → Prop) := Cycle E ∨ Cycle (fun i j => E j i)

variable [DecidableEq V]

def mark (a b : V → V) (x : V) : Nat := if a (b x) = b (a x) then 1 else 0
def score (a b : V → V) (x : V) : Nat :=
  mark a b x + mark a b (a x) + mark a b (b x)

theorem limit (a b : V → V) (x : V) : score a b x ≤ 3 ∧
    (score a b x = 3 → Good a b x ∧ Good a b (a x) ∧ Good a b (b x)) := by
  unfold score mark Good
  split <;> split <;> split <;> simp_all

theorem discount (s : Separate a b) (ha : Inverses a A) (hb : Inverses b B)
    (ed : ∀ i j, Edge a b i j → E i j) (hn : ¬ Cycle E)
    (x : V) (h : score a b x = 3) : score A B (a (b x)) ≤ 1 := by
  obtain ⟨hx,hr,hy⟩ := (limit a b x).2 h
  obtain ⟨h₁,h₂⟩ := obstruction s ha hb ed hn x hx hr hy
  unfold Good at h₁ h₂
  unfold score mark
  rw [ite_eq_right h₁, ite_eq_right h₂]
  split <;> decide

theorem localBound (s : Separate a b) (ha : Inverses a A) (hb : Inverses b B)
    (hn : ¬ Hit (Edge a b)) (x : V) : score a b x + score A B (a (b x)) ≤ 4 := by
  have f := (limit a b x).1
  have g := limit A B (a (b x))
  have j := discount s ha hb (E := Edge a b) (fun _ _ h => h)
    (fun h => hn (.inl h)) x
  have k : score A B (a (b x)) = 3 → score a b x ≤ 1 := by
    intro h
    have eq := ((g.2 h).1 : A (B (a (b x))) = B (A (a (b x))))
    unfold Good at eq
    rw [ha.left,hb.left] at eq
    have ed : ∀ i j, Edge A B i j → Edge a b j i := by
      rintro i j (rfl | rfl | rfl)
      · exact .inl rfl
      · exact .inr (.inl (ha.right i))
      · exact .inr (.inr (hb.right i))
    have d := discount (mirror ha hb s) ha.symm hb.symm
      (E := fun i j => Edge a b j i) ed (fun t => hn (.inr t)) _ h
    rwa [eq] at d
  omega

def mass (L : List V) (f : V → Nat) := (L.map f).sum

omit [DecidableEq V] in
theorem invariant {L M : List V} (p : L.Perm M) (f : V → Nat) :
    mass L f = mass M f := by
  induction p with
  | nil => rfl
  | cons x h ih => simp only [mass,List.map_cons,List.sum_cons] at *; omega
  | swap x y l => simp [mass]; omega
  | trans _ _ h k => exact h.trans k

omit [DecidableEq V] in
theorem reindex {L : List V} (p : (L.map a).Perm L) (f : V → Nat) :
    mass L (fun x => f (a x)) = mass L f := by
  simpa only [mass, List.map_map, Function.comp_def] using invariant p f

theorem total {L : List V} (pa : (L.map a).Perm L) (pb : (L.map b).Perm L) :
    mass L (score a b) = 3 * mass L (mark a b) := by
  have add (l : List V) : mass l (score a b) = mass l (mark a b) +
      mass l (fun x => mark a b (a x)) + mass l (fun x => mark a b (b x)) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [mass, List.map_cons, List.sum_cons] at *
      unfold score at *
      omega
  rw [add, reindex pa, reindex pb]
  omega

omit [DecidableEq V] in
theorem inversePerm {L : List V} (pa : (L.map a).Perm L) (ha : Inverses a A) :
    (L.map A).Perm L := by
  have he : A ∘ a = id := funext ha.left
  simpa only [List.map_map, he, List.map_id] using (pa.map A).symm

/-- For any finite invariant list, more than two thirds agreement forces
a simple 4-, 8- or 16-cycle in the three-matching graph. -/
theorem twoThirds (s : Separate a b) (ha : Inverses a A) (hb : Inverses b B)
    (L : List V) (pa : (L.map a).Perm L) (pb : (L.map b).Perm L)
    (h : 2 * L.length < 3 * mass L (mark a b)) : Hit (Edge a b) := by
  apply Classical.byContradiction
  intro hn
  have sum (l : List V) : mass l (score a b) +
      mass l (fun x => score A B (a (b x))) ≤ 4 * l.length := by
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x l ih =>
      simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at *
      have := localBound s ha hb hn x
      omega
  have eq : (fun x => mark A B (a (b x))) = mark a b := by
    funext x
    have he := transport ha hb x
    unfold Good at he
    simp only [mark, he]
  have v := reindex pb (fun y => mark A B (a y))
  rw [eq, reindex pa] at v
  have w := sum L
  rw [reindex pb (fun y => score A B (a y)), reindex pa, total pa pb,
    total (inversePerm pa ha) (inversePerm pb hb)] at w
  omega

#print axioms patch
#print axioms localBound
#print axioms twoThirds

variable {n : Nat}

theorem permRange {c C : Fin n → Fin n} (h : Inverses c C) :
    ((List.finRange n).map c).Perm (List.finRange n) := by
  have inj : Function.Injective c := fun x y e =>
    (h.left x).symm.trans ((congrArg C e).trans (h.left y))
  have nd : ((List.finRange n).map c).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp fun ne eq => ne (inj eq))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
  intro x
  exact ⟨fun _ => List.mem_finRange _, fun _ =>
    List.mem_map.mpr ⟨C x,List.mem_finRange _,h.right x⟩⟩

/-- A cubic bipartite graph presented by three disjoint perfect matchings
with no 4-, 8- or 16-cycle must have at least ceil(n/3) defects. -/
theorem defectBound {f g F G : Fin n → Fin n}
    (s : Separate f g) (hf : Inverses f F) (hg : Inverses g G)
    (hn : ¬ Hit (Edge f g)) :
    n ≤ 3 * (List.finRange n).countP (fun x => f (g x) != g (f x)) := by
  have tally (l : List (Fin n)) :
      mass l (mark f g) + l.countP (fun x => f (g x) != g (f x)) = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [mass, List.map_cons, List.sum_cons, List.countP_cons, List.length_cons] at *
      unfold mark at *
      by_cases h : f (g x) = g (f x) <;> simp only [h, bne_iff_ne, ne_eq, ite_true,
        not_true_eq_false, ite_false, not_false_eq_true] <;> omega
  have t := tally (List.finRange n)
  have c := mt (twoThirds s hf hg _ (permRange hf) (permRange hg)) hn
  rw [List.length_finRange] at t c
  omega

#print axioms defectBound
end Hex
