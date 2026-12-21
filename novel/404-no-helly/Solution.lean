import Init

/-! Unbounded minimal obstructions at fixed size six. See README.md for the construction. -/
namespace Unbounded
section
variable {G : Int}
def R (G : Int) := 1+2310*G
def N (G : Int) := 385*R G
def coef (G : Int) := -(449+1037575*G)
def lift (G n i j : Int) : Int := 6*n + 3*N G*i + 4*N G*j

theorem pair (n i j : Int) : (lift G n i j)%2=i%2 ∧ (lift G n i j)%3=j%3 := by
  rw [show lift G n i j = 6*(n+444675*(G*i)+592900*(G*j)) + 1155*i + 1540*j by
    unfold lift N R; grind only]
  omega

theorem coord (G t : Int) : lift G (coef G*t) t t=t := by
  unfold lift coef N R; grind only

def valid (i j : Int) : Prop := 0 ≤ i ∧ i < 2 ∧ 0 ≤ j ∧ j < 3
def shift (a b i j : Int) : Int := (if i = 0 then a else 0) + (if j = 0 then b else 0)
def pt (G : Int) (a b i j : Int) := lift G (shift a b i j) i j
def tile (G : Int) (a b : Int) (u : Int) : Prop := ∃ i j, valid i j ∧ u = pt G a b i j
def Tiles (A C : Int → Prop) : Prop :=
  ∀ t, ∃ u, (A u ∧ C (t-u)) ∧ ∀ v, A v ∧ C (t-v) → v = u
def Period (C : Int → Prop) (s : Int) : Prop := ∀ t, C (t+s) ↔ C t
def Full (G : Int) (C : Int → Prop) : Prop := ∀ s, Period C s ↔ 6*N G ∣ s

theorem inj (a b i j k l : Int) (h : valid i j) (g : valid k l)
    (e : pt G a b i j = pt G a b k l) : i=k ∧ j=l := by
  have h1 := pair (G:=G) (shift a b i j) i j
  have h2 := pair (G:=G) (shift a b k l) k l
  unfold pt at e
  rw [e] at h1
  unfold valid at h g
  omega

def SizeSix (A : Int → Prop) : Prop :=
  ∃ f : Fin 6 → Int, (∀ x y, f x = f y → x = y) ∧ ∀ u, A u ↔ ∃ x, u = f x

theorem six (G : Int) (a b : Int) : SizeSix (tile G a b) := by
  refine ⟨fun x => pt G a b (x.val / 3) (x.val % 3), ?_, ?_⟩
  · intro x y e
    have r := inj (G:=G) a b (x.val / 3) (x.val % 3) (y.val / 3) (y.val % 3)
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


theorem same (H : Period C (6*N G)) (n i j k l : Int) (hi : i%2=k%2) (hj : j%3=l%3) :
    C (lift G n i j) ↔ C (lift G n k l) := by
  have h := Iff.of_eq (walk (f := C) (fun t => propext (H t)) (lift G n k l)
    (i/2-k/2 + 2*(j/3-l/3)))
  rw [show lift G n k l + (6*N G) * (i/2-k/2 + 2*(j/3-l/3)) = lift G n i j by
    have a : i = k+2*(i/2-k/2) := by omega
    have b : j = l+3*(j/3-l/3) := by omega
    unfold lift
    grind only] at h
  exact h

theorem collide (T : Tiles (tile G a b) C) (H : Period C (6*N G))
    {n m i j k l : Int} (x : C (lift G n i j)) (y : C (lift G m k l))
    (u v w z : Int) (hu : valid u v) (hw : valid w z)
    (hn : n + shift a b u v = m + shift a b w z)
    (hp : (i+u)%2 = (k+w)%2) (hq : (j+v)%3 = (l+z)%3) : u=w ∧ v=z := by
  let t := lift G n i j + pt G a b u v
  obtain ⟨r,_,uniq⟩ := T t
  apply inj (G:=G) a b u v w z hu hw
  have ex : pt G a b u v = r :=
    uniq _ ⟨⟨u,v,hu,rfl⟩,by dsimp [t]; rwa [Int.add_sub_cancel]⟩
  have ey : pt G a b w z = r := by
    apply uniq
    refine ⟨⟨w,z,hw,rfl⟩,?_⟩
    rw [show t - pt G a b w z = lift G m (i+u-w) (j+v-z) by
      unfold t pt lift; grind only]
    exact (same H m _ _ k l (by omega) (by omega)).mpr y
  exact ex.trans ey.symm

/-- The two unshifted ternary labels have all three possible differences. -/
theorem parity (T : Tiles (tile G a b) C) (H : Period C (6*N G))
    {n i j k l : Int} (x : C (lift G n i j)) (y : C (lift G (n+a) k l)) :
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

theorem ternary (T : Tiles (tile G a b) C) (H : Period C (6*N G))
    {n m i j k l : Int} (x : C (lift G n i j)) (y : C (lift G m k l))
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

theorem vertical (T : Tiles (tile G 0 b) C) (H : Period C (6*N G))
    {n i j k l : Int} (x : C (lift G n i j)) (y : C (lift G (n+b) k l)) :
    j%3=l%3 :=
  ternary T H x y 0 ((i-k)%2) (by decide) (by omega) (by simp) (by omega)

theorem fiber (T : Tiles (tile G 0 b) C) (H : Period C (6*N G))
    (n : Int) : ∃ i j, C (lift G n i j) := by
  apply Classical.byContradiction
  intro h
  have forced (l : Int) : ∃ i, C (lift G (n-b) i l) := by
    obtain ⟨_,⟨⟨i,j,_,rfl⟩,hc⟩,_⟩ := T (lift G n 0 l)
    by_cases e : j = 0
    · refine ⟨-i,?_⟩
      rw [show lift G (n-b) (-i) l = lift G n 0 l - pt G 0 b i j by
        simp [pt,lift,shift,e] <;> grind only]
      exact hc
    exfalso
    apply h
    refine ⟨-i,l-j,?_⟩
    rw [show lift G n (-i) (l-j) = lift G n 0 l - pt G 0 b i j by
      simp [pt,lift,shift,e] <;> grind only]
    exact hc
  obtain ⟨i,x⟩ := forced 0
  obtain ⟨k,y⟩ := forced 1
  have hp := parity T H x (by simpa using y : C (lift G (n-b+0) k 1))
  have r := collide T H x y 1 2 1 1 (by unfold valid; decide) (by unfold valid; decide) (by simp [shift])
    (by omega) (by decide)
  omega


end
section
variable {G : Int} {C : Int → Prop}

theorem combine {f : Int → Int} {a b c : Int} (h : inv f a) (g : inv f b)
    (u v : Int) (e : c = a*u+b*v) : inv f c := by
  intro n
  rw [e,← Int.add_assoc,walk g,walk h]

theorem period_dichotomy {k : Nat} {z : Fin (k+1) → Int} 
    (gen : ∀ f : Int → Int, inv f (77*R G) → (∀ i, inv f (z i)) → inv f 77)
    (H : Period C (6*N G)) (T : Tiles (tile G (77*R G) (55*R G)) C)
    (allB : ∀ i, Tiles (tile G (z i) 0) C) (U : Tiles (tile G 0 (35*R G)) C) : Period C (6*(55*R G)) ∨ Period C (6*(77*R G)) := by
  have S := allB 0
  let i := fun n => Classical.choose (fiber U H n)
  let j := fun n => Classical.choose (Classical.choose_spec (fiber U H n))
  have hit (n : Int) : C (lift G n (i n) (j n)) :=
    Classical.choose_spec (Classical.choose_spec (fiber U H n))
  let p := fun n => i n % 2
  let q := fun n => j n % 3
  have graph (n r s : Int) : C (lift G n r s) ↔ r%2 = p n ∧ s%3 = q n := by
    constructor
    · intro x
      have y : C (lift G (n+0) (i n) (j n)) := by simpa using hit n
      have e := parity U H x y
      exact ⟨e, ternary S H x (hit n) 1 1 (by decide) (by decide) (by simp) (by omega)⟩
    · rintro ⟨hr,hs⟩
      exact (same H n r s (i n) (j n) hr hs).mpr (hit n)
  have pa : inv p (77*R G) := fun n => (parity T H (hit n) (hit (n+(77*R G)))).symm
  have pc : inv p 77 := gen p pa (fun i n => (parity (allB i) H (hit n) (hit (n+z i))).symm)
  have qd : inv q (35*R G) := fun n => (vertical U H (hit n) (hit (n+(35*R G)))).symm
  have qr : inv q (385*R G) := by
    intro n
    have h := H (lift G n (i n) (j n))
    rw [show lift G n (i n) (j n) + (6*N G) = lift G (n+(385*R G)) (i n) (j n) by
      unfold lift N; omega] at h
    exact ((graph _ _ _).mp (h.mpr (hit n))).2.symm
  have flip (n : Int) (e : p (n+(55*R G)) ≠ p n) :
      q (n+(55*R G)) = q (n+(77*R G)) ∧ q (n+(55*R G)) = q (n-(77*R G)) := by
    have e1 : p (n+(55*R G)) ≠ p (n+(77*R G)) := by rw [pa n]; exact e
    have e2 : p (n+(55*R G)) ≠ p (n-(77*R G)) := by
      have g := pa (n-(77*R G))
      rw [show n-(77*R G)+(77*R G)=n by omega] at g
      rwa [← g]
    unfold p at e1 e2
    exact ⟨(ternary T H (hit (n+(77*R G))) (hit (n+(55*R G))) 1 0 (by decide) (by decide)
        (by simp; omega) (by omega)).symm,
      (ternary T H (hit (n-(77*R G))) (hit (n+(55*R G))) 0 1 (by decide) (by decide)
        (by simp) (by omega)).symm⟩
  have even (n : Int) (e : p (n+(55*R G)) ≠ p n) : q (n+(154*R G)) = q n := by
    have g := flip (n+(77*R G)) (by
      rw [show n+(77*R G)+(55*R G)=n+(55*R G)+(77*R G) by omega,pa _,pa _]; exact e)
    rw [show n+(77*R G)+(77*R G)=n+(154*R G) by omega,show n+(77*R G)-(77*R G)=n by omega] at g
    exact g.1.symm.trans g.2
  have qb : inv q (55*R G) := by
    intro n
    by_cases e : p (n+(55*R G)) = p n
    · exact (ternary T H (hit n) (hit (n+(55*R G))) 1 1 (by decide) (by decide)
        (by simp) (by unfold p at e; omega)).symm
    have h := even (n+(154*R G)) (by
      rw [show n+(154*R G)+(55*R G)=n+(55*R G)+(77*R G)+(77*R G) by omega,
        show n+(154*R G)=n+(77*R G)+(77*R G) by omega, pa _,pa _,pa _,pa _]; exact e)
    have g := qr (n-(77*R G))
    rw [show n-(77*R G)+(385*R G)=n+(154*R G)+(154*R G) by omega] at g
    exact (flip n e).2.trans (g.symm.trans (h.trans (even n e)))
  have shorten (d : Int) (hp : inv p d) (hq : inv q d) : Period C (6*d) := by
    intro t
    let n := coef G*t
    rw [show t+6*d=lift G (n+d) t t by unfold lift n coef N R; grind only]
    have g := graph n t t
    rw [show lift G n t t=t by exact coord G t] at g
    rw [graph,hp n,hq n,g]
  have qc : inv q (5*R G) := combine qb qd 2 (-3) (by omega)
  by_cases h : inv p (55*R G)
  · exact Or.inl (shorten _ h qb)
  · obtain ⟨n, e⟩ := Classical.not_forall.mp h
    change p (n+55*R G) ≠ p n at e
    have all : inv q (154*R G) := by
      intro m
      let r := (3+6900*G)*(m-n)
      let j := n + 77*r
      have ek : p (j+55*R G) ≠ p j := by
        unfold j
        rw [show n+77*r+55*R G = n+55*R G+77*r by omega, walk pc,walk pc]
        exact e
      have transport (x : Int) : q (m+x) = q (j+x) := by
        rw [show m+x = j+x+(5*R G)*(-46*(m-n)) by unfold j r R; grind only, walk qc]
      rw [transport, show q m = q j by simpa using transport 0]
      exact even j ek
    have qStep : inv q (77*R G) := combine all qc (-2) 77 (by omega)
    exact Or.inr (shorten _ pa qStep)

theorem incompatible {k : Nat} {z : Fin (k+1) → Int} (hp : 0 ≤ G)
    (gen : ∀ f : Int → Int, inv f (77*R G) → (∀ i, inv f (z i)) → inv f 77)
    (H : Full G C) (T : Tiles (tile G (77*R G) (55*R G)) C)
    (allB : ∀ i, Tiles (tile G (z i) 0) C) (U : Tiles (tile G 0 (35*R G)) C) : False := by
  have pos : 0 < R G := by unfold R; omega
  rcases period_dichotomy (C := C) gen ((H _).2 (Int.dvd_refl _)) T allB U with h | h
  · have e := Int.le_of_dvd (by omega : 0 < 6*(55*R G)) ((H _).1 h)
    unfold N at e
    omega
  · have e := Int.le_of_dvd (by omega : 0 < 6*(77*R G)) ((H _).1 h)
    unfold N at e
    omega

end

section
variable {G a b : Int}

def witness (G : Int) (p q : Int → Int) (t : Int) : Prop :=
  t%2 = p ((coef G)*t) ∧ t%3 = q ((coef G)*t)

structure Labels (G : Int) (p q : Int → Int) : Prop where
  pRange : ∀ n, 0 ≤ p n ∧ p n < 2
  qRange : ∀ n, 0 ≤ q n ∧ q n < 3
  pPer : inv p (N G)
  qPer : inv q (N G)

variable {p q : Int → Int}

theorem atLift (L : Labels G p q) (n i j : Int) :
    witness G p q (lift G n i j) ↔ i%2 = p n ∧ j%3 = q n := by
  have e : coef G * lift G n i j = n+N G*(-7*n+3*coef G*i+4*coef G*j) := by
    unfold lift coef N R; grind only
  unfold witness
  rw [e,walk L.pPer,walk L.qPer]
  rw [(pair (G:=G) n i j).1, (pair (G:=G) n i j).2]

private theorem divSix (t k : Int) (h : (t+(N G)*k)%2 = t%2)
    (g : (t+(N G)*k)%3 = t%3) : (6*N G) ∣ (N G)*k := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.add_comm t ((N G)*k),Int.add_sub_cancel,Int.mul_emod] at h g
  rw [show N G%2=1 by unfold N R; omega] at h
  rw [show N G%3=1 by unfold N R; omega] at g
  have a : k%2 = 0 := by simpa using h
  have b : k%3 = 0 := by simpa using g
  have e : k = 6*(k/6) := by omega
  exact ⟨k/6,by grind only⟩

theorem full (L : Labels G p q)
    (rigid : ∀ s, inv p s → inv q s → (N G) ∣ s) : Full G (witness G p q) := by
  intro s
  constructor
  · intro h
    have eq (n : Int) : p (n+s) = p n ∧ q (n+s) = q n := by
      let t := lift G n (p n) (q n)
      have x : witness G p q t := (atLift L n _ _).mpr
        ⟨Int.emod_eq_of_lt (L.pRange n).1 (L.pRange n).2,
         Int.emod_eq_of_lt (L.qRange n).1 (L.qRange n).2⟩
      have y : witness G p q (lift G (n+s) (p n) (q n)) := by
        rw [show lift G (n+s) (p n) (q n) = t+s+s+s+s+s+s by unfold t lift; grind only]
        exact (h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr x)))))
      have r := (atLift L _ _ _).mp y
      have f := (atLift L _ _ _).mp x
      omega
    obtain ⟨k,rfl⟩ := rigid s (fun n => (eq n).1) (fun n => (eq n).2)
    have x : witness G p q (lift G 0 (p 0) (q 0)) := (atLift L 0 _ _).mpr
      ⟨Int.emod_eq_of_lt (L.pRange 0).1 (L.pRange 0).2,
       Int.emod_eq_of_lt (L.qRange 0).1 (L.qRange 0).2⟩
    have y := (h _).mpr x
    unfold witness at x y
    rw [show (coef G)*(lift G 0 (p 0) (q 0)+(N G)*k) =
        (coef G)*lift G 0 (p 0) (q 0)+(N G)*((coef G)*k) by grind only, walk L.pPer,walk L.qPer] at y
    exact divSix (G:=G) _ k (y.1.trans x.1.symm) (y.2.trans x.2.symm)
  · rintro ⟨k,rfl⟩ t
    unfold witness
    rw [show (coef G)*(t+(6*N G)*k) = (coef G)*t+(N G)*((6*coef G)*k) by grind only,
      walk L.pPer, walk L.qPer]
    rw [show (6*N G)*k = 6*(N G*k) by grind only]
    omega

theorem triangular (L : Labels G p q)
    (pa : inv p a) (qb : inv q b)
    (switch : ∀ n, p (n-b) = p n ∨ q (n-a) = q n) : Tiles (tile G a b) (witness G p q) := by
  intro t
  let n := (coef G)*t
  let P := fun j : Int => p (n - (if j=0 then b else 0))
  let Q := fun i : Int => q (n - (if i=0 then a else 0))
  have lookup (i j : Int) : witness G p q (t-pt G a b i j) ↔
      (t-i)%2 = P j ∧ (t-j)%3 = Q i := by
    rw [show t-pt G a b i j = lift G (n-shift a b i j) (t-i) (t-j) by
      unfold n pt lift coef N R; grind only, atLift L]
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
      ∃ u, (tile G a b u ∧ witness G p q (t-u)) ∧
        ∀ v, tile G a b v ∧ witness G p q (t-v) → v=u := by
    have rp : 0 ≤ P j ∧ P j < 2 := L.pRange _
    have rq : 0 ≤ Q i ∧ Q i < 3 := L.qRange _
    refine ⟨pt G a b i j, ⟨⟨i,j,by unfold valid; omega,rfl⟩,(lookup i j).mpr (by omega)⟩,?_⟩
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

end

section

def Bez (a b : Int) := ∃ u v : Int, a*u+b*v = 1
variable {a b c G : Int}

theorem Bez.mul (f : Bez a b) (g : Bez a c) : Bez a (b*c) := by
  obtain ⟨i,j,h⟩ := f
  obtain ⟨k,l,e⟩ := g
  refine ⟨i+(b*j)*k,j*l,?_⟩
  calc
    _ = a*i + (b*j)*(a*k+c*l) := by grind only
    _ = 1 := by rw [e,Int.mul_one,h]

theorem Bez.symm (h : Bez a b) : Bez b a := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨v,u,by rw [Int.add_comm,e]⟩

theorem Bez.of_dvd (h : Bez a b) (d : c ∣ b) : Bez a c := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨k,rfl⟩ := d
  exact ⟨u,k*v,by rw [← Int.mul_assoc,e]⟩

theorem Bez.both (h : Bez a b) (d : a ∣ c) (e : b ∣ c) : a*b ∣ c := by
  obtain ⟨u,v,eq⟩ := h
  obtain ⟨x,hx⟩ := d
  obtain ⟨y,hy⟩ := e
  refine ⟨u*y+v*x,?_⟩
  calc
    c = (a*u+b*v)*c := by rw [eq,Int.one_mul]
    _ = a*u*(b*y)+b*v*(a*x) := by rw [← hx,← hy,Int.add_mul]
    _ = _ := by grind only

/-- The factors for the independent binary shifts. -/
structure Axes (G : Int) {k : Nat} (z : Fin k → Int) : Prop where
  pos : 0 ≤ G
  shared : ∀ i, 385 ∣ z i
  split : ∀ i, ∃ r l : Int, 1 < r ∧ R G = r*l ∧ Bez r (5*l) ∧
    ∀ j, j ≠ i → 77*r ∣ z j
  span : ∀ (f : Int → Int) (t : Int), inv f (77*R G*t) →
    (∀ i, inv f (z i*t)) → inv f (77*t)

theorem build (k : Nat) : ∃ (G : Int) (z : Fin k → Int), Axes G z := by
  induction k with
  | zero =>
    refine ⟨0,fun _ => 0,by decide,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro f t h _
    simpa [R] using h
  | succ k ih =>
    obtain ⟨g,z,H⟩ := ih
    let m := 1+2310*R g
    let g' := g+R g*R g
    let z' : Fin (k+1) → Int := Fin.cases (385*R g) (fun i => z i*m)
    have e : R g' = R g*m := by unfold g' m R; grind only
    have ep := H.pos
    have ep' : 0 < R g := by unfold R; omega
    have nm : Bez m (5*R g) := ⟨1,-462,by unfold m; omega⟩
    have ze (i : Fin k) : z' i.succ = z i*m := by simp [z']
    have z0 : z' 0 = 385*R g := rfl
    refine ⟨g',z',Int.add_nonneg ep (Int.le_of_lt (Int.mul_pos ep' ep')),?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [z0]; exact Int.dvd_mul_right _ _
      · rw [ze]; exact Int.dvd_mul_of_dvd_left (H.shared j)
    · intro i
      refine Fin.cases ?_ (fun h => ?_) i
      · refine ⟨m,R g,by unfold m; omega,by rw [e,Int.mul_comm],nm,?_⟩
        intro j
        refine Fin.cases (fun h => False.elim (h rfl)) (fun l _ => ?_) j
        rw [ze]
        exact Int.mul_dvd_mul_right _ (Int.dvd_trans (by decide : (77:Int) ∣ 385) (H.shared l))
      · obtain ⟨r,l,hr,eq,cop,other⟩ := H.split h
        have cr : Bez r m := (nm.of_dvd (show r ∣ 5*R g from
          ⟨5*l,by rw [eq]; grind only⟩)).symm
        refine ⟨r,l*m,hr,by rw [e,eq,Int.mul_assoc],?_,?_⟩
        · rw [← Int.mul_assoc]; exact cop.mul cr
        intro j
        refine Fin.cases (fun _ => ?_) (fun s hs => ?_) j
        · rw [z0,eq]
          exact ⟨5*l,by grind only⟩
        · rw [ze]
          exact Int.dvd_mul_of_dvd_left (other s (fun a => hs (congrArg Fin.succ a)))
    · intro f t base step
      have tail : inv f (77*(m*t)) := by
        apply H.span
        · rwa [e,← Int.mul_assoc 77,Int.mul_assoc (77*R g)] at base
        · intro i
          have h := step i.succ
          rwa [ze,Int.mul_assoc] at h
      have top := step 0
      rw [z0] at top
      exact combine tail top 1 (-462) (by unfold m; grind only)

end

section
variable {G m l r a b : Int}

def bit (m n : Int) := if m ∣ n then (1:Int) else 0
def trit (l r n : Int) := if r ∣ n ∧ ¬r ∣ l then (0:Int) else bit l n

theorem bitInv (h : m ∣ a) : inv (bit m) a := by
  intro n
  simp only [bit,Int.dvd_add_left h]

theorem tritInv (h : l ∣ b) (g : r ∣ b) : inv (trit l r) b := by
  intro n
  simp only [trit,Int.dvd_add_left g,bitInv h n]

structure Split (G m l r : Int) : Prop where
  prod : N G = m*l
  cop : Bez m l
  sub : r ∣ m

def cset (G m l r : Int) := witness G (bit m) (trit l r)

theorem Split.labels (S : Split G m l r) : Labels G (bit m) (trit l r) := by
  have h : m ∣ N G := ⟨l,S.prod⟩
  exact ⟨by intro n; unfold bit; split <;> decide,
    by intro n; unfold trit bit; split <;> first | decide | (split <;> decide),
    bitInv h,tritInv (show l ∣ N G from ⟨m,by rw [S.prod,Int.mul_comm]⟩)
      (Int.dvd_trans S.sub h)⟩

theorem Split.least (S : Split G m l r) : Full G (cset G m l r) := by
  apply full S.labels
  intro s h g
  have x := h 0
  have y := g l
  have hm : m ∣ s := by
    apply Classical.byContradiction
    intro e
    simp [bit,e] at x
  have hl : l ∣ s := by
    apply Classical.byContradiction
    intro e
    have en : ¬l ∣ l+s := fun a => e ((Int.dvd_add_right (Int.dvd_refl l)).mp a)
    have b : trit l r l = 1 := by simp [trit,bit]
    have c : trit l r (l+s) = 0 := by unfold trit; split <;> simp [bit,en]
    rw [b,c] at y
    omega
  rw [S.prod]
  exact S.cop.both hm hl

theorem Split.pureP (S : Split G m l r) (ha : m ∣ a) :
    Tiles (tile G a 0) (cset G m l r) :=
  triangular S.labels (bitInv ha) (by intro n; simp) (by intro n; simp)

theorem Split.pureQ (S : Split G m l r) (hb : l ∣ b) (hr : r ∣ b) :
    Tiles (tile G 0 b) (cset G m l r) :=
  triangular S.labels (by intro n; simp) (tritInv hb hr) (by intro n; simp)

theorem Split.cross (S : Split G m l r) (ha : m ∣ a) (hb : l ∣ b)
    (hr : r ∣ b) (large : 1 < r) : Tiles (tile G a b) (cset G m l r) := by
  have hn : ¬r ∣ l := by
    intro h
    obtain ⟨u,v,e⟩ := S.cop
    have h1 : r ∣ m*u+l*v := Int.dvd_add (Int.dvd_mul_of_dvd_left S.sub) (Int.dvd_mul_of_dvd_left h)
    rw [e] at h1
    have := Int.le_of_dvd (by decide : (0:Int)<1) h1
    omega
  apply triangular S.labels (bitInv ha) (tritInv hb hr)
  intro n
  by_cases e : r ∣ n
  · right
    have g := Int.dvd_sub e (Int.dvd_trans S.sub ha)
    simp [trit,e,hn,g]
  · left
    have g : ¬m ∣ n := fun h => e (Int.dvd_trans S.sub h)
    have f : ¬m ∣ n-b := by
      intro h
      have z := Int.dvd_add (Int.dvd_trans S.sub h) hr
      rw [Int.sub_add_cancel] at z
      exact e z
    simp [bit,g,f]

variable {k : Nat} {z : Fin k → Int}

private theorem bit_range (m n : Int) : 0 ≤ bit m n ∧ bit m n < 2 := by
  unfold bit
  split <;> decide

private theorem bit_coordinates {G m l : Int} (hm : m ∣ N G) (hl : l ∣ N G) :
    Labels G (bit m) (bit l) :=
  ⟨bit_range _, fun n => by have h := bit_range l n; omega, bitInv hm, bitInv hl⟩

private theorem bit_period_exact {G m l : Int}
    (L : Labels G (bit m) (bit l)) (B : Bez m l)
    (odd : (m*l)%2 = 1) (primeToThree : (m*l)%3 ≠ 0) :
    ∀ s, Period (witness G (bit m) (bit l)) s ↔ 6*(m*l) ∣ s := by
  intro s
  constructor
  · intro h
    have eq (n : Int) : bit m (n+s) = bit m n ∧ bit l (n+s) = bit l n := by
      let t := lift G n (bit m n) (bit l n)
      have p := bit_range m n
      have q := bit_range l n
      have x : witness G (bit m) (bit l) t := (atLift L n _ _).mpr
        ⟨Int.emod_eq_of_lt p.1 p.2, Int.emod_eq_of_lt q.1 (by omega)⟩
      have y : witness G (bit m) (bit l) (lift G (n+s) (bit m n) (bit l n)) := by
        rw [show lift G (n+s) (bit m n) (bit l n) = t+s+s+s+s+s+s by unfold t lift; grind only]
        exact (h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr ((h _).mpr x)))))
      have r := (atLift L _ _ _).mp y
      have f := (atLift L _ _ _).mp x
      omega
    have hm : m ∣ s := by
      have h0 := (eq 0).1
      apply Classical.byContradiction
      intro hn
      simp [bit, hn] at h0
    have hl : l ∣ s := by
      have h0 := (eq 0).2
      apply Classical.byContradiction
      intro hn
      simp [bit, hn] at h0
    obtain ⟨k, rfl⟩ := B.both hm hl
    let t := lift G 0 (bit m 0) (bit l 0)
    have x : witness G (bit m) (bit l) t := (atLift L 0 _ _).mpr (by simp [bit])
    have y := (h t).mpr x
    have p : inv (bit m) (m*l) := bitInv (Int.dvd_mul_right _ _)
    have q : inv (bit l) (m*l) := bitInv (Int.dvd_mul_left _ _)
    unfold witness at x y
    rw [show coef G * (t+m*l*k)=coef G*t+m*l*(coef G*k) by grind only, walk p, walk q] at y
    have h2 := y.1.trans x.1.symm
    have h3 := y.2.trans x.2.symm
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.add_comm t, Int.add_sub_cancel,
      Int.mul_emod, odd] at h2
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.add_comm t, Int.add_sub_cancel,
      Int.mul_emod] at h3
    have k2 : k%2 = 0 := by omega
    have k3 : k%3 = 0 := by
      rcases (show m*l%3 = 1 ∨ m*l%3 = 2 by omega) with d | d <;> rw [d] at h3 <;> omega
    refine ⟨k/6, ?_⟩
    have e : k = 6*(k/6) := by omega
    calc m*l*k = m*l*(6*(k/6)) := congrArg (fun v => m*l*v) e
      _ = (6*(m*l))*(k/6) := by grind only
  · rintro ⟨k,rfl⟩ t
    have p : inv (bit m) (m*l) := bitInv (Int.dvd_mul_right _ _)
    have q : inv (bit l) (m*l) := bitInv (Int.dvd_mul_left _ _)
    unfold witness
    rw [show coef G * (t+(6*(m*l))*k)=coef G*t+m*l*((6*coef G)*k) by grind only, walk p, walk q]
    rw [show (6*(m*l))*k=6*((m*l)*k) by grind only]
    omega

private theorem both_periods (H : Axes G z) :
    ∀ d : Int, (d = 55*R G ∨ d = 77*R G) → ∃ C,
      (∀ s, Period C s ↔ 6*d ∣ s) ∧
      Tiles (tile G (77*R G) (55*R G)) C ∧
      Tiles (tile G 0 (35*R G)) C ∧ ∀ i, Tiles (tile G (z i) 0) C := by
  intro d hd
  rcases hd with rfl | rfl
  · have L := bit_coordinates (G := G) (m := 11) (l := 5*R G)
      (⟨35*R G, by unfold N; omega⟩) (⟨77, by unfold N; omega⟩)
    have B : Bez 11 (5*R G) := ⟨-4-9450*G,9,by unfold R; omega⟩
    refine ⟨witness G (bit 11) (bit (5*R G)), ?_, ?_, ?_, ?_⟩
    · simpa only [show 11*(5*R G)=55*R G by omega] using
        bit_period_exact L B (by unfold R; omega) (by unfold R; omega)
    · exact triangular L (bitInv ⟨7*R G, by omega⟩) (bitInv ⟨11, by omega⟩)
        (fun n => Or.inl (by simpa using (bitInv (m := 11) (a := 55*R G)
          ⟨5*R G,by omega⟩ (n-55*R G)).symm))
    · exact triangular L (by intro n; simp) (bitInv ⟨7,by omega⟩) (fun n => Or.inr (by simp))
    · intro i
      exact triangular L (bitInv (Int.dvd_trans (by decide : (11:Int) ∣ 385) (H.shared i)))
        (by intro n; simp) (fun n => Or.inl (by simp))
  · have L := bit_coordinates (G := G) (m := 77) (l := R G)
      (⟨5*R G, by unfold N; omega⟩) (⟨385, by unfold N; omega⟩)
    have B : Bez 77 (R G) := ⟨-30*G,1,by unfold R; omega⟩
    refine ⟨witness G (bit 77) (bit (R G)), bit_period_exact L B
      (by unfold R; omega) (by unfold R; omega), ?_, ?_, ?_⟩
    · exact triangular L (bitInv ⟨R G,by omega⟩) (bitInv ⟨55,by omega⟩)
        (fun n => Or.inr (by simpa using (bitInv (m := R G) (a := 77*R G)
          ⟨77,by omega⟩ (n-77*R G)).symm))
    · exact triangular L (by intro n; simp) (bitInv ⟨35,by omega⟩) (fun n => Or.inr (by simp))
    · intro i
      exact triangular L (bitInv (Int.dvd_trans (by decide : (77:Int) ∣ 385) (H.shared i)))
        (by intro n; simp) (fun n => Or.inl (by simp))

theorem omitCross (H : Axes G z) :
    ∃ C, Full G C ∧ Tiles (tile G 0 (35*R G)) C ∧ ∀ i, Tiles (tile G (z i) 0) C := by
  have S : Split G 11 (35*R G) 1 := by
    refine ⟨by unfold N; omega,⟨-19-44100*G,6,?_⟩,by decide⟩
    unfold R; omega
  exact ⟨_,S.least,S.pureQ (Int.dvd_refl _) (by simp), fun i =>
    S.pureP (Int.dvd_trans (by decide : (11:Int) ∣ 385) (H.shared i))⟩

theorem omitQ (H : Axes G z) :
    ∃ C, Full G C ∧ Tiles (tile G (77*R G) (55*R G)) C ∧ ∀ i, Tiles (tile G (z i) 0) C := by
  have S : Split G 77 (5*R G) 11 := by
    refine ⟨by unfold N; omega,⟨3+6900*G,-46,?_⟩,by decide⟩
    unfold R; omega
  exact ⟨_,S.least,S.cross (Int.dvd_mul_right _ _) ⟨11,by omega⟩
    ⟨5*R G,by omega⟩ (by decide),fun i =>
      S.pureP (Int.dvd_trans (by decide : (77:Int) ∣ 385) (H.shared i))⟩

theorem omitP (H : Axes G z) (i : Fin k) :
    ∃ C, Full G C ∧ Tiles (tile G (77*R G) (55*R G)) C ∧ Tiles (tile G 0 (35*R G)) C ∧
      ∀ j, j ≠ i → Tiles (tile G (z j) 0) C := by
  obtain ⟨r,l,hr,e,cop,other⟩ := H.split i
  have cop77 : Bez 77 (5*R G) := ⟨3+6900*G,-46,by unfold R; omega⟩
  have cop' : Bez 77 (5*l) := cop77.of_dvd ⟨r,by rw [e]; grind only⟩
  have S : Split G (77*r) (5*l) r := by
    exact ⟨by unfold N; rw [e]; grind only, (cop'.symm.mul cop.symm).symm,
      ⟨77,by grind only⟩⟩
  have ha : 77*r ∣ 77*R G := ⟨l,by rw [e]; grind only⟩
  have hb : 5*l ∣ 55*R G := ⟨11*r,by rw [e]; grind only⟩
  have hc : r ∣ 55*R G := ⟨55*l,by rw [e]; grind only⟩
  exact ⟨_,S.least,S.cross ha hb hc hr,
    S.pureQ ⟨7*r,by rw [e]; grind only⟩ ⟨35*l,by rw [e]; grind only⟩,
    fun j h => S.pureP (other j h)⟩

end

/-- Every proper subfamily has a complement with the prescribed least
period. Quantifying over deletions suffices by downward closure. -/
theorem unbounded_period_dichotomy (k : Nat) :
    ∃ (P : Int) (A : Fin (k+3) → Int → Prop), 35 ≤ P ∧
      (∀ i, SizeSix (A i)) ∧
      (∀ i, ∃ C, (∀ s, Period C s ↔ P ∣ s) ∧ ∀ j, j ≠ i → Tiles (A j) C) ∧
      (∀ C, Period C P → (∀ j, Tiles (A j) C) →
        Period C (P / 7) ∨ Period C (P / 5)) ∧
      (∀ d, d = P / 7 ∨ d = P / 5 → ∃ C,
        (∀ s, Period C s ↔ d ∣ s) ∧ ∀ j, Tiles (A j) C) := by
  obtain ⟨g,z,H⟩ := build (k+1)
  let X := tile g (77*R g) (55*R g)
  let Y := tile g 0 (35*R g)
  let B := fun i => tile g (z i) 0
  let A : Fin (k+3) → Int → Prop := Fin.cases X (Fin.cases Y B)
  have ax : A 0 = X := rfl
  have ay : A (Fin.succ 0) = Y := rfl
  have ab (i : Fin (k+1)) : A i.succ.succ = B i := by simp [A]
  have hg := H.pos
  refine ⟨6*N g,A,by unfold N R; omega,?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun h => ?_) j) i
    · rw [ax]; exact six _ _ _
    · rw [ay]; exact six _ _ _
    · rw [ab]; exact six _ _ _
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun h => ?_) j) i
    · obtain ⟨C,F,D,T⟩ := omitCross H
      refine ⟨C,F,?_⟩
      intro v
      refine Fin.cases (fun e => False.elim (e rfl)) (fun w => Fin.cases ?_ (fun l _ => ?_) w) v
      · rw [ay]; exact fun _ => D
      · rw [ab]; exact T l
    · obtain ⟨C,F,D,T⟩ := omitQ H
      refine ⟨C,F,?_⟩
      intro v
      refine Fin.cases ?_ (fun w => Fin.cases (fun e => False.elim (e rfl)) (fun l _ => ?_) w) v
      · rw [ax]; exact fun _ => D
      · rw [ab]; exact T l
    · obtain ⟨C,F,D,E,T⟩ := omitP H h
      refine ⟨C,F,?_⟩
      intro v
      refine Fin.cases ?_ (fun w => Fin.cases ?_ (fun l ne => ?_) w) v
      · rw [ax]; exact fun _ => D
      · rw [ay]; exact fun _ => E
      · rw [ab]; exact T l (fun eq => ne (congrArg (fun u => Fin.succ (Fin.succ u)) eq))
  · intro C F T
    have gen (f : Int → Int) (h : inv f (77*R g)) (e : ∀ i, inv f (z i)) : inv f 77 := by
      simpa using H.span f 1 (by simpa using h) (fun i => by simpa using e i)
    have both := period_dichotomy gen F (T 0)
      (fun i => by simpa [ab,B] using T i.succ.succ)
      (by simpa only [ay] using T (Fin.succ 0))
    have e7 : 6 * N g / 7 = 6 * (55 * R g) := by unfold N; omega
    have e5 : 6 * N g / 5 = 6 * (77 * R g) := by unfold N; omega
    rwa [e7, e5]
  · intro d hd
    have e7 : 6 * N g / 7 = 6 * (55 * R g) := by unfold N; omega
    have e5 : 6 * N g / 5 = 6 * (77 * R g) := by unfold N; omega
    rw [e7, e5] at hd
    obtain ⟨q, hq, rfl⟩ : ∃ q : Int, (q = 55*R g ∨ q = 77*R g) ∧ d = 6*q := by
      rcases hd with rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr rfl, rfl⟩
    obtain ⟨C, exactPer, TX, TY, TB⟩ := both_periods H q hq
    refine ⟨C, exactPer, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [ax]; exact TX
    · rw [ay]; exact TY
    · rw [ab]; exact TB k

/-- The same minimal families have no complement of the prescribed least period. -/
theorem unbounded (k : Nat) :
    ∃ (P : Int) (A : Fin (k+3) → Int → Prop), 0 < P ∧
      (∀ i, SizeSix (A i)) ∧
      (∀ i, ∃ C, (∀ s, Period C s ↔ P ∣ s) ∧ ∀ j, j ≠ i → Tiles (A j) C) ∧
      ¬ ∃ C, (∀ s, Period C s ↔ P ∣ s) ∧ ∀ j, Tiles (A j) C := by
  obtain ⟨P, A, pos, size, del, drop, _⟩ := unbounded_period_dichotomy k
  refine ⟨P, A, by omega, size, del, ?_⟩
  rintro ⟨C, full, tiles⟩
  have per := (full _).2 (Int.dvd_refl P)
  rcases drop C per tiles with h | h
  · have small : 0 < P / 7 := by omega
    have e := Int.le_of_dvd small ((full _).1 h)
    omega
  · have small : 0 < P / 5 := by omega
    have e := Int.le_of_dvd small ((full _).1 h)
    omega

end Unbounded
#print axioms Unbounded.unbounded

#print axioms Unbounded.period_dichotomy
#print axioms Unbounded.unbounded_period_dichotomy
