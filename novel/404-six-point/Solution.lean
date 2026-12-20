import Init

/-! A minimal three-tile obstruction to a shared least period at size six. -/
namespace Six

def lift (n i j : Int) : Int := 6*n + 15015*i + 20020*j
def valid (i j : Int) : Prop := 0 ≤ i ∧ i < 2 ∧ 0 ≤ j ∧ j < 3
def shift (a b i j : Int) : Int := (if i = 0 then a else 0) + (if j = 0 then b else 0)
def pt (a b i j : Int) := lift (shift a b i j) i j
def tile (a b : Int) (u : Int) : Prop := ∃ i j, valid i j ∧ u = pt a b i j
def Tiles (A C : Int → Prop) : Prop :=
  ∀ t, ∃ u, (A u ∧ C (t-u)) ∧ ∀ v, A v ∧ C (t-v) → v = u
def Period (C : Int → Prop) (s : Int) : Prop := ∀ t, C (t+s) ↔ C t
def Full (C : Int → Prop) : Prop := ∀ s, Period C s ↔ 30030 ∣ s

theorem inj (a b i j k l : Int) (h : valid i j) (g : valid k l)
    (e : pt a b i j = pt a b k l) : i=k ∧ j=l := by
  unfold pt lift at e
  unfold valid at h g
  omega

def SizeSix (A : Int → Prop) : Prop :=
  ∃ f : Fin 6 → Int, (∀ x y, f x = f y → x = y) ∧ ∀ u, A u ↔ ∃ x, u = f x

theorem six (a b : Int) : SizeSix (tile a b) := by
  refine ⟨fun x => pt a b (x.val / 3) (x.val % 3), ?_, ?_⟩
  · intro x y e
    have r := inj a b (x.val / 3) (x.val % 3) (y.val / 3) (y.val % 3)
      (by unfold valid; omega) (by unfold valid; omega) e
    omega
  · intro u
    constructor
    · rintro ⟨i,j,h,rfl⟩
      unfold valid at h
      refine ⟨⟨(3*i+j).toNat,by omega⟩,?_⟩
      dsimp
      congr 1 <;> omega
    · rintro ⟨x,rfl⟩
      exact ⟨_,_,by unfold valid; omega,rfl⟩

variable {C : Int → Prop} {a b : Int}

theorem same (H : Full C) (n i j k l : Int) (hi : i%2=k%2) (hj : j%3=l%3) :
    C (lift n i j) ↔ C (lift n k l) := by
  have h := (H (30030 * (i/2-k/2 + 2*(j/3-l/3)))).mpr
    (Int.dvd_mul_right _ _) (lift n k l)
  rw [show lift n k l + 30030 * (i/2-k/2 + 2*(j/3-l/3)) = lift n i j by
    unfold lift; omega] at h
  exact h

theorem collide (T : Tiles (tile a b) C) (H : Full C)
    {n m i j k l : Int} (x : C (lift n i j)) (y : C (lift m k l))
    (u v w z : Int) (hu : valid u v) (hw : valid w z)
    (hn : n + shift a b u v = m + shift a b w z)
    (hp : (i+u)%2 = (k+w)%2) (hq : (j+v)%3 = (l+z)%3) : u=w ∧ v=z := by
  let t := lift n i j + pt a b u v
  obtain ⟨r,_,uniq⟩ := T t
  apply inj a b u v w z hu hw
  have ex : pt a b u v = r :=
    uniq _ ⟨⟨u,v,hu,rfl⟩,by dsimp [t]; rwa [Int.add_sub_cancel]⟩
  have ey : pt a b w z = r := by
    apply uniq
    refine ⟨⟨w,z,hw,rfl⟩,?_⟩
    rw [show t - pt a b w z = lift m (i+u-w) (j+v-z) by
      unfold t pt lift; omega]
    exact (same H m _ _ k l (by omega) (by omega)).mpr y
  exact ex.trans ey.symm

/-- The two unshifted ternary labels have all three possible differences. -/
theorem parity (T : Tiles (tile a b) C) (H : Full C)
    {n i j k l : Int} (x : C (lift n i j)) (y : C (lift (n+a) k l)) :
    i%2 = k%2 := by
  apply Classical.byContradiction
  intro h
  have bad (v z : Int) (hv : 1 ≤ v) (hv' : v ≤ 2) (hz : 1 ≤ z) (hz' : z ≤ 2)
      (eq : (j+v)%3 = (l+z)%3) : False := by
    have e := collide T H x y 0 v 1 z (by unfold valid; omega) (by unfold valid; omega)
      (by simp [shift, show v ≠ 0 by omega, show z ≠ 0 by omega]) (by omega) eq
    omega
  by_cases e : j%3=l%3
  · exact bad 1 1 (by decide) (by decide) (by decide) (by decide) (by omega)
  by_cases f : (j+1)%3=(l+2)%3
  · exact bad 1 2 (by decide) (by decide) (by decide) (by decide) f
  exact bad 2 1 (by decide) (by decide) (by decide) (by decide) (by omega)

theorem ternary (T : Tiles (tile a b) C) (H : Full C)
    {n m i j k l : Int} (x : C (lift n i j)) (y : C (lift m k l))
    (u w : Int) (hu : 0 ≤ u ∧ u < 2) (hw : 0 ≤ w ∧ w < 2)
    (hn : n + (if u = 0 then a else 0) + b = m + (if w = 0 then a else 0))
    (hp : (i+u)%2 = (k+w)%2) : j%3=l%3 := by
  apply Classical.byContradiction
  intro h
  let z := (j-l)%3
  have hz : z ≠ 0 := by unfold z; omega
  have r := collide T H x y u 0 w z (by unfold valid; omega) (by unfold valid z; omega)
    (by simp [shift,hz]; omega) hp (by unfold z; omega)
  omega

theorem vertical (T : Tiles (tile 0 b) C) (H : Full C)
    {n i j k l : Int} (x : C (lift n i j)) (y : C (lift (n+b) k l)) :
    j%3=l%3 :=
  ternary T H x y 0 ((i-k)%2) (by decide) (by omega) (by simp) (by omega)

theorem fiber (T : Tiles (tile 0 385) C) (H : Full C)
    (n : Int) : ∃ i j, C (lift n i j) := by
  apply Classical.byContradiction
  intro h
  have forced (l : Int) : ∃ i, C (lift (n-385) i l) := by
    obtain ⟨_,⟨⟨i,j,_,rfl⟩,hc⟩,_⟩ := T (lift n 0 l)
    by_cases e : j = 0
    · refine ⟨-i,?_⟩
      rw [show lift (n-385) (-i) l = lift n 0 l - pt 0 385 i j by
        simp [pt,lift,shift,e]; omega]
      exact hc
    exfalso
    apply h
    refine ⟨-i,l-j,?_⟩
    rw [show lift n (-i) (l-j) = lift n 0 l - pt 0 385 i j by
      simp [pt,lift,shift,e]; omega]
    exact hc
  obtain ⟨i,x⟩ := forced 0
  obtain ⟨k,y⟩ := forced 1
  have hp := parity T H x (by simpa using y : C (lift (n-385+0) k 1))
  have r := collide T H x y 1 2 1 1 (by unfold valid; decide) (by unfold valid; decide) (by simp [shift])
    (by omega) (by decide)
  omega

def inv {α : Sort _} (f : Int → α) (d : Int) := ∀ n, f (n+d) = f n

theorem walk {α : Sort _} {f : Int → α} {d : Int} (h : inv f d) (n r : Int) :
    f (n + d*r) = f n := by
  have pos (m : Int) (k : Nat) : f (m + d*k) = f m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, h _, ih]
  by_cases e : 0 ≤ r
  · simpa [Int.toNat_of_nonneg e] using pos n r.toNat
  have e' : 0 ≤ -r := by omega
  have z := pos (n+d*r) (-r).toNat
  rw [Int.toNat_of_nonneg e',Int.mul_neg,Int.add_neg_cancel_right] at z
  exact z.symm

theorem incompatible (H : Full C) (T : Tiles (tile 1001 715) C)
    (S : Tiles (tile 455 0) C) (U : Tiles (tile 0 385) C) : False := by
  let i := fun n => Classical.choose (fiber U H n)
  let j := fun n => Classical.choose (Classical.choose_spec (fiber U H n))
  have hit (n : Int) : C (lift n (i n) (j n)) :=
    Classical.choose_spec (Classical.choose_spec (fiber U H n))
  let p := fun n => i n % 2
  let q := fun n => j n % 3
  have graph (n r s : Int) : C (lift n r s) ↔ r%2 = p n ∧ s%3 = q n := by
    constructor
    · intro x
      have y : C (lift (n+0) (i n) (j n)) := by simpa using hit n
      have e := parity U H x y
      exact ⟨e, ternary S H x (hit n) 1 1 (by decide) (by decide) (by simp) (by omega)⟩
    · rintro ⟨hr,hs⟩
      exact (same H n r s (i n) (j n) hr hs).mpr (hit n)
  have pa : inv p 1001 := fun n => (parity T H (hit n) (hit (n+1001))).symm
  have pc : inv p 455 := fun n => (parity S H (hit n) (hit (n+455))).symm
  have qd : inv q 385 := fun n => (vertical U H (hit n) (hit (n+385))).symm
  have qr : inv q 5005 := by
    intro n
    have h := (H 30030).mpr (by decide) (lift n (i n) (j n))
    rw [show lift n (i n) (j n) + 30030 = lift (n+5005) (i n) (j n) by
      unfold lift; omega] at h
    exact ((graph _ _ _).mp (h.mpr (hit n))).2.symm
  have flip (n : Int) (e : p (n+715) ≠ p n) :
      q (n+715) = q (n+1001) ∧ q (n+715) = q (n-1001) := by
    have e1 : p (n+715) ≠ p (n+1001) := by rw [pa n]; exact e
    have e2 : p (n+715) ≠ p (n-1001) := by
      have g := pa (n-1001)
      rw [show n-1001+1001=n by omega] at g
      rwa [← g]
    unfold p at e1 e2
    exact ⟨(ternary T H (hit (n+1001)) (hit (n+715)) 1 0 (by decide) (by decide)
        (by simp; omega) (by omega)).symm,
      (ternary T H (hit (n-1001)) (hit (n+715)) 0 1 (by decide) (by decide)
        (by simp) (by omega)).symm⟩
  have even (n : Int) (e : p (n+715) ≠ p n) : q (n+2002) = q n := by
    have g := flip (n+1001) (by
      rw [show n+1001+715=n+715+1001 by omega,pa _,pa _]; exact e)
    rw [show n+1001+1001=n+2002 by omega,show n+1001-1001=n by omega] at g
    exact g.1.symm.trans g.2
  have qb : inv q 715 := by
    intro n
    by_cases e : p (n+715) = p n
    · exact (ternary T H (hit n) (hit (n+715)) 1 1 (by decide) (by decide)
        (by simp) (by unfold p at e; omega)).symm
    have h := even (n+2002) (by
      rw [show n+2002+715=n+715+1001+1001 by omega,
        show n+2002=n+1001+1001 by omega, pa _,pa _,pa _,pa _]; exact e)
    have g := qr (n-1001)
    rw [show n-1001+5005=n+2002+2002 by omega] at g
    exact (flip n e).2.trans (g.symm.trans (h.trans (even n e)))
  have shorten (d : Int) (hp : inv p d) (hq : inv q d) : 30030 ∣ 6*d := by
    apply (H _).mp
    intro t
    let n := -5839*t
    rw [show t+6*d=lift (n+d) t t by unfold lift n; omega]
    have g := graph n t t
    rw [show lift n t t=t by unfold lift n; omega] at g
    rw [graph,hp n,hq n,g]
  have h : inv p 715 := by
    intro n
    apply Classical.byContradiction
    intro e
    have all : inv q 2002 := by
      intro m
      let r := m-n
      let k := n + 1001*r + 455*(3*r)
      have ek : p (k+715) ≠ p k := by
        unfold k
        rw [show n+1001*r+455*(3*r)+715 = n+715+1001*r+455*(3*r) by omega,
          walk pc,walk pa,walk pc,walk pa]
        exact e
      have transport (x : Int) : q (m+x) = q (k+x) := by
        rw [show m+x = k+x+715*r+385*(-8*r) by unfold k r; omega, walk qd, walk qb]
      rw [transport, show q m = q k by simpa using transport 0]
      exact even k ek
    have bad := shorten 2002 (fun n => by
      rw [show n+2002=n+1001+1001 by omega,pa _,pa _]) all
    exact (by decide : ¬ (30030:Int) ∣ 6*2002) bad
  exact (by decide : ¬ (30030:Int) ∣ 6*715) (shorten 715 h qb)

/-- Graphs over the 5005 fibers of the cyclic quotient. -/
def witness (p q : Int → Int) (t : Int) : Prop :=
  t%2 = p (-5839*t) ∧ t%3 = q (-5839*t)

structure Labels (p q : Int → Int) : Prop where
  pRange : ∀ n, 0 ≤ p n ∧ p n < 2
  qRange : ∀ n, 0 ≤ q n ∧ q n < 3
  pPer : inv p 5005
  qPer : inv q 5005

variable {p q : Int → Int}

theorem atLift (L : Labels p q) (n i j : Int) :
    witness p q (lift n i j) ↔ i%2 = p n ∧ j%3 = q n := by
  have e : -5839 * lift n i j = n+5005*(-7*n-17517*i-23356*j) := by unfold lift; omega
  unfold witness
  rw [e,walk L.pPer,walk L.qPer]
  unfold lift
  omega

private theorem divSix (t k : Int) (h : (t+5005*k)%2 = t%2)
    (g : (t+5005*k)%3 = t%3) : 30030 ∣ 5005*k := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.add_comm t (5005*k),Int.add_sub_cancel,Int.mul_emod] at h g
  have a : k%2 = 0 := by simpa using h
  have b : k%3 = 0 := by simpa using g
  exact ⟨k/6,by omega⟩

theorem full (L : Labels p q)
    (rigid : ∀ s, inv p s → inv q s → 5005 ∣ s) : Full (witness p q) := by
  intro s
  constructor
  · intro h
    have eq (n : Int) : p (n+s) = p n ∧ q (n+s) = q n := by
      let t := lift n (p n) (q n)
      have x : witness p q t := (atLift L n _ _).mpr
        ⟨Int.emod_eq_of_lt (L.pRange n).1 (L.pRange n).2,
         Int.emod_eq_of_lt (L.qRange n).1 (L.qRange n).2⟩
      have y : witness p q (lift (n+s) (p n) (q n)) := by
        rw [show lift (n+s) (p n) (q n) = t+s+s+s+s+s+s by unfold t lift; omega]
        exact (h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr x)))))
      have r := (atLift L _ _ _).mp y
      have f := (atLift L _ _ _).mp x
      omega
    obtain ⟨k,rfl⟩ := rigid s (fun n => (eq n).1) (fun n => (eq n).2)
    have x : witness p q (lift 0 (p 0) (q 0)) := (atLift L 0 _ _).mpr
      ⟨Int.emod_eq_of_lt (L.pRange 0).1 (L.pRange 0).2,
       Int.emod_eq_of_lt (L.qRange 0).1 (L.qRange 0).2⟩
    have y := (h _).mpr x
    unfold witness at x y
    rw [show -5839*(lift 0 (p 0) (q 0)+5005*k) =
        -5839*lift 0 (p 0) (q 0)+5005*(-5839*k) by omega, walk L.pPer,walk L.qPer] at y
    exact divSix _ k (y.1.trans x.1.symm) (y.2.trans x.2.symm)
  · rintro ⟨k,rfl⟩ t
    unfold witness
    rw [show -5839*(t+30030*k) = -5839*t+5005*(-35034*k) by omega,
      walk L.pPer, walk L.qPer]
    omega

theorem triangular (L : Labels p q)
    (pa : inv p a) (qb : inv q b)
    (switch : ∀ n, p (n-b) = p n ∨ q (n-a) = q n) : Tiles (tile a b) (witness p q) := by
  intro t
  let n := -5839*t
  let P := fun j : Int => p (n - (if j=0 then b else 0))
  let Q := fun i : Int => q (n - (if i=0 then a else 0))
  have lookup (i j : Int) : witness p q (t-pt a b i j) ↔
      (t-i)%2 = P j ∧ (t-j)%3 = Q i := by
    rw [show t-pt a b i j = lift (n-shift a b i j) (t-i) (t-j) by
      unfold n pt lift; omega, atLift L]
    have ep : p (n-shift a b i j) = P j := by
      unfold shift P
      split
      · rw [← pa (n-(a+_)),show n-(a+(if j=0 then b else 0))+a =
            n-(if j=0 then b else 0) by omega]
      · simp
    have eq : q (n-shift a b i j) = Q i := by
      unfold shift Q
      by_cases e : j=0
      · rw [ite_eq_left e,← qb (n-(_+b)),show n-((if i=0 then a else 0)+b)+b =
              n-(if i=0 then a else 0) by omega]
      · simp [e]
    rw [ep,eq]
  have make (i j : Int) (hi : i = (t-P j)%2) (hj : j = (t-Q i)%3)
      (unique : ∀ u v : Int, u = (t-P v)%2 → v = (t-Q u)%3 → u=i ∧ v=j) :
      ∃ u, (tile a b u ∧ witness p q (t-u)) ∧
        ∀ v, tile a b v ∧ witness p q (t-v) → v=u := by
    have rp : 0 ≤ P j ∧ P j < 2 := L.pRange _
    have rq : 0 ≤ Q i ∧ Q i < 3 := L.qRange _
    refine ⟨pt a b i j, ⟨⟨i,j,by unfold valid; omega,rfl⟩,(lookup i j).mpr (by omega)⟩,?_⟩
    rintro _ ⟨⟨u,v,h,rfl⟩,x⟩
    have g := (lookup u v).mp x
    unfold valid at h
    obtain ⟨rfl,rfl⟩ := unique u v (by omega) (by omega)
    rfl
  rcases switch n with e|e
  · have f (j : Int) : P j = p n := by unfold P; split <;> simp [e]
    let i := (t-p n)%2
    apply make i ((t-Q i)%3) (by rw [f]) rfl
    intro u v hu hv
    rw [f] at hu
    change u=i at hu
    rw [hu] at hv
    exact ⟨hu,hv⟩
  · have f (i : Int) : Q i = q n := by unfold Q; split <;> simp [e]
    let j := (t-q n)%3
    apply make ((t-P j)%2) j rfl (by rw [f])
    intro u v hu hv
    rw [f] at hv
    change v=j at hv
    rw [hv] at hu
    exact ⟨hu,hv⟩

namespace AB

def bit (n : Int) : Int := if n%91=0 then 1 else 0
def trit (n : Int) : Int := if n%13=0 then 0 else if n%55=0 then 1 else 0

theorem labels : Labels bit trit where
  pRange := by intro n; unfold bit; split <;> decide
  qRange := by intro n; unfold trit; split <;> first | decide | (split <;> decide)
  pPer := by intro n; unfold bit; rw [show (n+5005)%91=n%91 by omega]
  qPer := by intro n; unfold trit; rw [show (n+5005)%55=n%55 by omega, show (n+5005)%13=n%13 by omega]

theorem least : Full (witness bit trit) := by
  apply full labels
  intro s h g
  have x := h 0
  have y := g 55
  have hm : s%91=0 := by
    by_cases e : s%91=0
    · exact e
    · simp [bit,e] at x
  have hl : s%55=0 := by
    by_cases e : s%55=0
    · exact e
    · simp [trit,e] at y
  exact ⟨26*(s/55)+(-43)*(s/91),by omega⟩

theorem left : Tiles (tile 1001 715) (witness bit trit) := by
  apply triangular labels
  · intro n
    unfold bit
    rw [show (n+1001)%91=n%91 by omega]
  · intro n
    unfold trit
    rw [show (n+715)%55=n%55 by omega, show (n+715)%13=n%13 by omega]
  · intro n
    by_cases e : n%13=0
    · right
      simp [trit,e,show (n-1001)%13=0 by omega]
    · left
      have f : n%91≠0 := by omega
      have g : (n-715)%91≠0 := by omega
      simp [bit,f,g]
theorem right : Tiles (tile 455 0) (witness bit trit) := by
  apply triangular labels
  · intro n
    unfold bit
    rw [show (n+455)%91=n%91 by omega]
  · intro n
    unfold trit
    rw [show (n+0)%55=n%55 by omega, show (n+0)%13=n%13 by omega]
  · intro n; simp
end AB

namespace AC

def bit (n : Int) : Int := if n%1001=0 then 1 else 0
def trit (n : Int) : Int := if n%11=0 then 0 else if n%5=0 then 1 else 0

theorem labels : Labels bit trit where
  pRange := by intro n; unfold bit; split <;> decide
  qRange := by intro n; unfold trit; split <;> first | decide | (split <;> decide)
  pPer := by intro n; unfold bit; rw [show (n+5005)%1001=n%1001 by omega]
  qPer := by intro n; unfold trit; rw [show (n+5005)%5=n%5 by omega, show (n+5005)%11=n%11 by omega]

theorem least : Full (witness bit trit) := by
  apply full labels
  intro s h g
  have x := h 0
  have y := g 5
  have hm : s%1001=0 := by
    by_cases e : s%1001=0
    · exact e
    · simp [bit,e] at x
  have hl : s%5=0 := by
    by_cases e : s%5=0
    · exact e
    · simp [trit,e] at y
  exact ⟨1*(s/5)+(-200)*(s/1001),by omega⟩

theorem left : Tiles (tile 1001 715) (witness bit trit) := by
  apply triangular labels
  · intro n
    unfold bit
    rw [show (n+1001)%1001=n%1001 by omega]
  · intro n
    unfold trit
    rw [show (n+715)%5=n%5 by omega, show (n+715)%11=n%11 by omega]
  · intro n
    by_cases e : n%11=0
    · right
      simp [trit,e,show (n-1001)%11=0 by omega]
    · left
      have f : n%1001≠0 := by omega
      have g : (n-715)%1001≠0 := by omega
      simp [bit,f,g]
theorem right : Tiles (tile 0 385) (witness bit trit) := by
  apply triangular labels
  · intro n
    unfold bit
    rw [show (n+0)%1001=n%1001 by omega]
  · intro n
    unfold trit
    rw [show (n+385)%5=n%5 by omega, show (n+385)%11=n%11 by omega]
  · intro n; simp
end AC

namespace BC

def bit (n : Int) : Int := if n%13=0 then 1 else 0
def trit (n : Int) : Int := if n%385=0 then 1 else 0

theorem labels : Labels bit trit where
  pRange := by intro n; unfold bit; split <;> decide
  qRange := by intro n; unfold trit; split <;> first | decide | (split <;> decide)
  pPer := by intro n; unfold bit; rw [show (n+5005)%13=n%13 by omega]
  qPer := by intro n; unfold trit; rw [show (n+5005)%385=n%385 by omega]

theorem least : Full (witness bit trit) := by
  apply full labels
  intro s h g
  have x := h 0
  have y := g 385
  have hm : s%13=0 := by
    by_cases e : s%13=0
    · exact e
    · simp [bit,e] at x
  have hl : s%385=0 := by
    by_cases e : s%385=0
    · exact e
    · simp [trit,e] at y
  exact ⟨237*(s/385)+(-8)*(s/13),by omega⟩

theorem left : Tiles (tile 455 0) (witness bit trit) := by
  apply triangular labels
  · intro n
    unfold bit
    rw [show (n+455)%13=n%13 by omega]
  · intro n
    unfold trit
    rw [show (n+0)%385=n%385 by omega]
  · intro n; simp
theorem right : Tiles (tile 0 385) (witness bit trit) := by
  apply triangular labels
  · intro n
    unfold bit
    rw [show (n+0)%13=n%13 by omega]
  · intro n
    unfold trit
    rw [show (n+385)%385=n%385 by omega]
  · intro n; simp
end BC

def Compatible (A B : Int → Prop) : Prop := ∃ C, Full C ∧ Tiles A C ∧ Tiles B C

theorem counterexample :
    ∃ A B D : Int → Prop, SizeSix A ∧ SizeSix B ∧ SizeSix D ∧
      Compatible A B ∧ Compatible A D ∧ Compatible B D ∧
      ¬ ∃ C, Full C ∧ Tiles A C ∧ Tiles B C ∧ Tiles D C := by
  refine ⟨tile 1001 715, tile 455 0, tile 0 385, six _ _, six _ _, six _ _,
    ⟨_,AB.least,AB.left,AB.right⟩,⟨_,AC.least,AC.left,AC.right⟩,
    ⟨_,BC.least,BC.left,BC.right⟩,?_⟩
  rintro ⟨C,H,T,S,U⟩
  exact incompatible H T S U

end Six

#print axioms Six.counterexample
