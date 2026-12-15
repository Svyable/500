import CosetArray

namespace TernaryDensity.Compact
open Plane
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

/-- Label 1 has the smallest selection, followed by label 0. -/
def Sorted (r : Nat) (n : Label → Nat) : Prop :=
  n 1 ≤ n 0 ∧ ∀ c, c.val < r → c ≠ 1 → n 0 ≤ n c

def Forces (r N : Nat) (n : Label → Nat) : Prop :=
  ∀ (f : Fin r → Word (Fin N)) (v : Point → Word (Fin N)),
    (∀ x y i, v (diff x y) i = v x i - v y i) →
    (∀ a x b y, word f v a x = word f v b y → a = b ∧ x = y) →
    ∀ keep, (∀ c, size plane keep c = n ⟨c.val % 4, by omega⟩) →
      Good f v keep → Good f v (fun _ _ => true)

variable {r N : Nat}
def lab (c : Fin r) : Label := ⟨c.val % 4,by omega⟩
def col (i : Fin N) : Col := ⟨i.val % 11,by omega⟩

def off (c : Fin r) (i : Fin N) := g (lab c) (col i)
def dirn (x : Point) (i : Fin N) := u x (col i)
abbrev W (r N : Nat) := word (off (r:=r) (N:=N)) dirn

private theorem lv (hr : r ≤ 4) (c : Fin r) : (lab c).val = c.val :=
  Nat.mod_eq_of_lt (by omega)
private theorem atcol (i : Col) (ok : i.val < N) :
    ∃ j : Fin N, col j = i :=
  ⟨⟨i.val,ok⟩, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

private theorem unshifted (a : Fin r) (x : Point) (i : Fin N)
    (zero : col i = 0 ∨ col i = 10) : W r N a x i = g (lab a) (col i) := by
  change g _ _ + u _ _ = _
  rcases zero with h|h <;> rw [h] <;> exact (show ∀ t : F, t+0=t by decide) _

theorem inject (lo : 3 ≤ r) (hr : r ≤ 4) (len : r+7 ≤ N) (a : Fin r) (x : Point)
    (b : Fin r) (y : Point) (eq : W r N a x = W r N b y) : a = b ∧ x = y := by
  have h (i : Col) (hi : i.val < N) : word g u (lab a) x i = word g u (lab b) y i := by
    obtain ⟨j,rfl⟩ := atcol i hi
    exact congrFun eq j
  have z : g (lab a) 0 = g (lab b) 0 := by
    simpa [word,u,show ∀ t : F, t+0=t by decide] using h 0 (by change 0 < N; omega)
  have last : ((lab a).val < 3 ∧ (lab b).val < 3) ∨ g (lab a) 10 = g (lab b) 10 := by
    by_cases lt : r < 4
    · left; rw [lv hr,lv hr]; omega
    right
    exact (show ∀ i j : F, i+0=j+0 → i=j by decide) _ _ (h 10 (by change 10 < N; omega))
  have labels := (show ∀ i j : Label, g i 0 = g j 0 →
    (i.val < 3 ∧ j.val < 3 ∨ g i 10 = g j 10) → i = j by decide) _ _ z last
  have ab : a = b := Fin.ext ((lv hr a).symm.trans ((congrArg Fin.val labels).trans (lv hr b)))
  subst b
  have k (i : Col) (hi : i.val < N) : u x i = u y i :=
    (show ∀ s t v : F, s+t=s+v → t=v by decide) _ _ _ (h i hi)
  exact ⟨rfl,Prod.ext (k 4 (by change 4<N;omega)) (k 1 (by change 1<N;omega))⟩

def keep (n : Label → Nat) (c : Fin r) (x : Point) :=
  decide (rank (lab c == 1) x < n (lab c))

theorem sizes (n : Label → Nat) (hi : ∀ c, n c ≤ 9) (c : Fin r) :
    size plane (keep n) c = n (lab c) := by
  exact (show ∀ (d : Bool) (v : Fin 10),
    (plane.filter (fun x => decide (rank d x < v.val))).length = v.val by decide)
    (lab c == 1) ⟨n (lab c),by have := hi (lab c); omega⟩

private theorem light (n : Label → Nat) (bd : 2*n 0 + n 1 ≤ 18) (ord : n 1 ≤ n 0)
    (c d : Fin r) (x z : Point)
    (hc : keep n c x) (hd : keep n d z) (lc : (lab c).val < 2)
    (ld : (lab d).val < 2) (ne : lab c ≠ lab d) (eq : z.2 = x.2) : x.1 ≠ 2 := by
  have l := (show ∀ i j : Label, i.val < 2 → j.val < 2 → i ≠ j →
    (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by decide) _ _ lc ld ne
  intro h
  unfold keep at hc hd
  rcases l with ⟨l,m⟩ | ⟨l,m⟩ <;>
    simp [rank,l,m,h,eq] at hc hd
  · split at hd <;> omega
  · omega

private theorem sub_diff (a : Fin r) (x y : Point) (i : Fin N) :
    W r N a y i - u x (col i) = word g u (lab a) (diff y x) (col i) := by
  unfold W word off dirn
  rw [linear]
  exact (show ∀ a b c : F, a+b-c = a+(b-c) by decide) _ _ _

private theorem twice (lo : 3 ≤ r) (hr : r ≤ 4) (len : r+7 ≤ N)
    (n : Label → Nat) (bd : 2*n 0 + n 1 ≤ 18) (ord : n 1 ≤ n 0)
    (a b : Fin r) (x y z : Point) (hx : keep n a x) (hy : keep n a y) (hz : keep n b z)
    (xy : W r N a x ≠ W r N a y) (xz : W r N a x ≠ W r N b z)
    (yz : W r N a y ≠ W r N b z) : sep (W r N a x) (W r N a y) (W r N b z) := by
  have d (p q : Point) (h : W r N a p ≠ W r N a q) : diff q p ≠ (0,0) := by
    intro eq
    have zr : ∀ s t : F, s-t=0 → s=t := by decide
    exact h (by rw [show q=p from Prod.ext
      (zr _ _ (Prod.mk.inj eq).1) (zr _ _ (Prod.mk.inj eq).2)])
  have same (eq : lab a = lab b) :
      diff z x ≠ (0,0) ∧ diff y x ≠ diff z x := by
    have ab : a = b := Fin.ext ((lv hr a).symm.trans ((congrArg Fin.val eq).trans (lv hr b)))
    subst b
    refine ⟨d x z xz,fun h => yz ?_⟩
    have cancel : ∀ s t v : F, s-v=t-v → s=t := by decide
    rw [show y=z from Prod.ext (cancel _ _ _ (Prod.mk.inj h).1)
      (cancel _ _ _ (Prod.mk.inj h).2)]
  have mixed (l : (lab a).val < 2) (m : (lab b).val < 2) (ne : lab a ≠ lab b)
      (e : (diff y x).2 = 0) (f : (diff z x).2 = 0) :
      (diff z x).1 = 0 ∨ (diff y x).1 = (diff z x).1 := by
    have zr : ∀ s t : F, s-t=0 → s=t := by decide
    have yx := zr y.2 x.2 e
    have zx := zr z.2 x.2 f
    have u₁ := light n bd ord a b x z hx hz l m ne zx
    have u₂ := light n bd ord a b y z hy hz l m ne (zx.trans yx.symm)
    have u₃ := light n bd ord b a z x hz hx m l ne.symm zx.symm
    have yn : y.1 ≠ x.1 := fun h => xy (by rw [Prod.ext h yx])
    exact (show ∀ x y z : F, x ≠ 2 → y ≠ 2 → z ≠ 2 → y ≠ x →
      z-x=0 ∨ y-x=z-x by decide) _ _ _ u₁ u₂ u₃ yn
  obtain ⟨i,hi,p,q,s⟩ := table (lab a) (lab b) (diff y x).1 (diff y x).2
    (diff z x).1 (diff z x).2 (d x y xy) same mixed
  obtain ⟨j,rfl⟩ := atcol i (by show i.val<N;omega)
  have zero : W r N a x j - u x (col j) = g (lab a) (col j) :=
    (show ∀ t v : F, t+v-v=t by decide) _ _
  refine ⟨j,?_,?_,?_⟩
  · intro h; apply p; rw [← zero,h,sub_diff]
  · intro h; apply q; rw [← zero,h,sub_diff]
  · intro h; apply s
    have := congrArg (fun w => w - u x (col j)) h
    simp only [sub_diff] at this
    exact this

theorem selected (lo : 3 ≤ r) (hr : r ≤ 4) (len : r+7 ≤ N)
    (n : Label → Nat) (bd : 2*n 0 + n 1 ≤ 18) (ord : n 1 ≤ n 0) :
    Good (off (r:=r) (N:=N)) dirn (keep n) := by
  intro a x b y c z hx hy hz xy xz yz
  by_cases ab : a=b
  · subst b; exact twice lo hr len n bd ord a c x y z hx hy hz xy xz yz
  by_cases ac : a=c
  · subst c
    obtain ⟨i,h,k,l⟩ := twice lo hr len n bd ord a b x z y hx hz hy xz xy yz.symm
    exact ⟨i,k,h,l.symm⟩
  by_cases bc : b=c
  · subst c
    obtain ⟨i,h,k,l⟩ := twice lo hr len n bd ord b a y z x hy hz hx yz xy.symm xz.symm
    exact ⟨i,k.symm,l.symm,h⟩
  have d (p q : Fin r) (h : p ≠ q) : lab p ≠ lab q :=
    fun e => h (Fin.ext ((lv hr p).symm.trans ((congrArg Fin.val e).trans (lv hr q))))
  obtain ⟨i,hi,ok,h,k,l⟩ := tag _ _ _ (d _ _ ab) (d _ _ ac) (d _ _ bc)
  have ii : i.val<N := by
    rw [lv hr,lv hr,lv hr] at ok
    omega
  obtain ⟨j,rfl⟩ := atcol i ii
  refine ⟨j,?_⟩
  simp only [unshifted _ _ j hi]
  exact ⟨h,k,l⟩

theorem lower (lo : 3 ≤ r) (hr : r ≤ 4) (len : r+7 ≤ N)
    (n : Label → Nat) (bd : 2*n 0 + n 1 ≤ 18) (ord : n 1 ≤ n 0)
    (hi : ∀ c, n c ≤ 9) : ¬ Forces r N n := by
  intro force
  have all := force off dirn (fun x y j => linear x y (col j))
    (inject lo hr len) (keep n) (sizes n hi) (selected lo hr len n bd ord)
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  have ne : a ≠ b := fun h => (by decide : 0 ≠ 1) (congrArg Fin.val h)
  obtain ⟨i,h,k,l⟩ := all a (0,0) a (1,0) b (2,0) rfl rfl rfl
    (fun e => (by decide : ((0,0) : Point) ≠ (1,0)) (inject lo hr len _ _ _ _ e).2)
    (fun e => ne (inject lo hr len _ _ _ _ e).1)
    (fun e => ne (inject lo hr len _ _ _ _ e).1)
  exact fails ⟨col i,h,k,l⟩

theorem upper (lo : 3 ≤ r) (hr : r ≤ 4)
    (n : Label → Nat) (ord : Sorted r n) (bd : 18 < 2*n 0 + n 1) : Forces r N n := by
  intro f v lin _ p sz good
  apply completion f v plane diff lin left right p good
  · intro a
    by_cases e : a.val = 0
    · exact ⟨⟨1,by omega⟩,fun q => by have := congrArg Fin.val q; simp [e] at this⟩
    exact ⟨⟨0,by omega⟩,fun q => e (congrArg Fin.val q)⟩
  · intro a b ne
    change ∀ c, size plane p c = n (lab c) at sz
    rw [sz,sz,enumeration.1]
    have diff : lab a ≠ lab b :=
      fun h => ne (Fin.ext ((lv hr a).symm.trans ((congrArg Fin.val h).trans (lv hr b))))
    have guard (x : Fin r) : n 1 ≤ n (lab x) ∧ (lab x = 1 ∨ n 0 ≤ n (lab x)) := by
      by_cases e : lab x = 1
      · rw [e]; simp
      have q := ord.2 (lab x) (by rw [lv hr];exact x.isLt) e
      exact ⟨Nat.le_trans ord.1 q,Or.inr q⟩
    have ha := guard a
    have hb := guard b
    rcases ha.2 with e|e
    · have v := hb.2.resolve_left (fun h => diff (e.trans h.symm))
      exact Or.inr (by omega)
    exact Or.inl (by omega)

/-- Exactly the same two-count threshold controls three planes from
length ten onward and four planes from length eleven onward. -/
theorem sharp (lo : 3 ≤ r) (hr : r ≤ 4) (len : r+7 ≤ N)
    (n : Label → Nat) (ord : Sorted r n) (hi : ∀ c, n c ≤ 9) :
    Forces r N n ↔ 18 < 2*n 0 + n 1 := by
  constructor
  · intro force; exact Nat.lt_of_not_ge (fun bd => lower lo hr len n bd ord.1 hi force)
  exact upper lo hr n ord

theorem eleven (n : Label → Nat) (ord : Sorted 4 n) (hi : ∀ c, n c ≤ 9) :
    Forces 4 11 n ↔ 18 < 2*n 0 + n 1 :=
  sharp (by decide) (by decide) (by decide) n ord hi

/-- At least thirty selected words in four planes at length eleven.
Only the 6,6,9,9 profile can fail, and that profile really does fail. -/
theorem thirty (n : Label → Nat) (ord : Sorted 4 n) (hi : ∀ c, n c ≤ 9)
    (total : 30 ≤ n 0 + n 1 + n 2 + n 3) :
    ¬ Forces 4 11 n ↔ n 0 = 6 ∧ n 1 = 6 ∧ n 2 = 9 ∧ n 3 = 9 := by
  rw [eleven n ord hi]
  have ha := ord.1
  have hb := hi 2
  have hc := hi 3
  omega

theorem witness : ¬ Forces 4 11 (fun c => if c.val < 2 then 6 else 9) := by
  apply lower (by decide) (by decide) (by decide) _ (by decide) (by decide) (by decide)

end TernaryDensity.Compact

#print axioms TernaryDensity.Compact.inject
#print axioms TernaryDensity.Compact.selected
#print axioms TernaryDensity.Compact.lower
#print axioms TernaryDensity.Compact.upper
#print axioms TernaryDensity.Compact.sharp
#print axioms TernaryDensity.Compact.eleven
#print axioms TernaryDensity.Compact.thirty
#print axioms TernaryDensity.Compact.witness
