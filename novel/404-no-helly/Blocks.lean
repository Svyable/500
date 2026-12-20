import Solution

namespace Unbounded.Blocks

def block (m : Int) (A : Int → Prop) (t : Int) : Prop :=
  ∃ a r, A a ∧ 0 ≤ r ∧ r < m ∧ t = m*a+r

def scaled (m : Int) (C : Int → Prop) (t : Int) : Prop :=
  ∃ x, C x ∧ t = m*x

variable {m : Int} {A C : Int → Prop}

theorem digits {a b r s : Int} (hr : 0 ≤ r) (h : r < m)
    (hs : 0 ≤ s) (g : s < m) (e : m*a+r = m*b+s) : a = b ∧ r = s := by
  have hm : 0 ≤ m := by omega
  have le (x y : Int) (lt : x < y) : m*x+m ≤ m*y := by
    simpa [Int.mul_add] using Int.mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hm
  have eq : a = b := by
    by_cases l : a < b
    · have := le a b l; omega
    by_cases u : b < a
    · have := le b a u; omega
    omega
  subst b
  exact ⟨rfl,by omega⟩

theorem unique {B : Int → Prop} (T : Tiles B C) {t u v : Int}
    (hu : B u) (cu : C (t-u)) (hv : B v) (cv : C (t-v)) : u = v := by
  obtain ⟨_,_,f⟩ := T t
  exact (f u ⟨hu,cu⟩).trans (f v ⟨hv,cv⟩).symm

def start (m : Int) (A C : Int → Prop) (t : Int) := ∃ a, A a ∧ C (t-m*a)

theorem cover (T : Tiles (block m A) C) (t : Int) :
    ∃ r, 0 ≤ r ∧ r < m ∧ start m A C (t-r) := by
  obtain ⟨_,⟨⟨a,r,ha,l,h,rfl⟩,c⟩,_⟩ := T t
  exact ⟨r,l,h,a,ha,by rw [show t-r-m*a=t-(m*a+r) by omega]; exact c⟩

theorem separate (T : Tiles (block m A) C) {t d : Int}
    (a : start m A C t) (b : start m A C (t+d)) (l : 0 ≤ d) (h : d < m) : d = 0 := by
  obtain ⟨x,hx,cx⟩ := a
  obtain ⟨y,hy,cy⟩ := b
  have e := unique (t := t+d) (u := m*x+d) (v := m*y+0) T
    ⟨x,d,hx,l,h,rfl⟩ (by rw [show t+d-(m*x+d)=t-m*x by omega]; exact cx)
    ⟨y,0,hy,by omega,by omega,rfl⟩ (by simpa using cy)
  exact (digits l h (by omega) (by omega) e).2

theorem grid (T : Tiles (block m A) C) : inv (start m A C) m := by
  intro t
  apply propext
  constructor
  · intro b
    obtain ⟨r,l,h,a⟩ := cover T (t+m-1)
    have eq := separate T a (d := r+1) (by rw [show t+m-1-r+(r+1)=t+m by omega]; exact b)
      (by omega)
    have e : t+m-1-r=t := by omega
    rwa [e] at a
  · intro a
    obtain ⟨r,l,h,b⟩ := cover T (t+m)
    have eq := separate T a (d := m-r) (by rw [show t+(m-r)=t+m-r by omega]; exact b)
      (by omega)
    have e : t+m-r=t+m := by omega
    rwa [e] at b

theorem aligned (T : Tiles (block m A) C) (hm : 0 < m) {c x : Int}
    (hc : C c) (hx : C x) : ∃ q, x = c+m*q := by
  obtain ⟨_,⟨⟨a,_,ha,_⟩,_⟩,_⟩ := T 0
  have f (y : Int) (hy : C y) : start m A C y := by
    rw [← walk (grid T) y a]
    exact ⟨a,ha,by simpa using hy⟩
  have e := Int.emod_add_mul_ediv (x-c) m
  have b := f x hx
  rw [show x = c+(x-c)%m+m*((x-c)/m) by omega, walk (grid T)] at b
  have z := separate T (f c hc) b (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)
  exact ⟨(x-c)/m,by omega⟩

def slice (m c : Int) (C : Int → Prop) (x : Int) := C (c+m*x)

theorem descend (hm : 0 < m) (T : Tiles (block m A) C) {c : Int} (hc : C c) :
    Tiles A (slice m c C) := by
  intro t
  have a : start m A C c := by
    obtain ⟨_,⟨⟨x,_,h,_⟩,_⟩,_⟩ := T 0
    rw [← walk (grid T) c x]
    exact ⟨x,h,by simpa using hc⟩
  have b : start m A C (c+m*t) := by rw [walk (grid T)]; exact a
  obtain ⟨x,hx,cx⟩ := b
  refine ⟨x,⟨hx,by unfold slice; rw [Int.mul_sub,← Int.add_sub_assoc]; exact cx⟩,?_⟩
  rintro y ⟨hy,cy⟩
  unfold slice at cy
  rw [Int.mul_sub,← Int.add_sub_assoc] at cy
  have eq := unique (t := c+m*t) (u := m*y) (v := m*x) T
    ⟨y,0,hy,by omega,hm,by simp⟩ cy ⟨x,0,hx,by omega,hm,by simp⟩ cx
  exact (digits (a := y) (b := x) (r := 0) (s := 0) (by omega) hm (by omega) hm (by rw [eq])).1

theorem ascend (hm : 0 < m) (T : Tiles A C) : Tiles (block m A) (scaled m C) := by
  intro t
  obtain ⟨a,⟨ha,ca⟩,f⟩ := T (t/m)
  have l := Int.emod_nonneg t (show m ≠ 0 by omega)
  have h := Int.emod_lt_of_pos t hm
  have e := Int.emod_add_mul_ediv t m
  refine ⟨m*a+t%m,⟨⟨a,_,ha,l,h,rfl⟩,t/m-a,ca,by rw [Int.mul_sub]; omega⟩,?_⟩
  rintro _ ⟨⟨b,r,hb,lr,hr,rfl⟩,x,hx,ex⟩
  obtain ⟨d,z⟩ := digits (a := b+x) (b := t/m) lr hr l h (by rw [Int.mul_add]; omega)
  have eb := f b ⟨hb,by rw [show t/m-b=x by omega]; exact hx⟩
  rw [eb,z]

theorem periods (T : Tiles (block m A) C) (hm : 0 < m) {c : Int} (hc : C c) (s : Int) :
    Period C (m*s) ↔ Period (slice m c C) s := by
  constructor
  · intro h t
    unfold slice
    rw [Int.mul_add,← Int.add_assoc]
    exact h _
  · intro h t
    constructor
    · intro ht
      obtain ⟨q,e⟩ := aligned T hm hc ht
      have g := (h (q-s)).mp (by unfold slice; rw [Int.sub_add_cancel,← e]; exact ht)
      unfold slice at g
      rwa [Int.mul_sub,show c+(m*q-m*s)=t by omega] at g
    · intro ht
      obtain ⟨q,e⟩ := aligned T hm hc ht
      subst t
      have g := (h q).mpr ht
      unfold slice at g
      rwa [Int.mul_add,← Int.add_assoc] at g

theorem cancel (hm : 0 < m) {x y : Int} (e : m*x=m*y) : x=y :=
  (digits (a := x) (b := y) (r := 0) (s := 0) (by omega) hm (by omega) hm (by rw [e])).1

theorem exactUp {P : Int} (hm : 0 < m) (T : Tiles A C)
    (F : ∀ s, Period C s ↔ P ∣ s) : ∀ s, Period (scaled m C) s ↔ m*P ∣ s := by
  obtain ⟨a,⟨_,ca⟩,_⟩ := T 0
  have hc : scaled m C (m*(0-a)) := ⟨_,ca,rfl⟩
  have iff (x : Int) : scaled m C (m*x) ↔ C x := by
    constructor
    · rintro ⟨y,hy,e⟩
      rwa [cancel hm e]
    · exact fun h => ⟨_,h,rfl⟩
  intro s
  constructor
  · intro h
    obtain ⟨q,e⟩ := aligned (ascend hm T) hm hc ((h _).mpr hc)
    have es : s=m*q := by omega
    subst s
    have p : Period C q := by
      intro t
      rw [← iff (t+q),← iff t,Int.mul_add]
      exact h _
    obtain ⟨r,er⟩ := (F q).mp p
    exact ⟨r,by rw [er,Int.mul_assoc]⟩
  · rintro ⟨r,rfl⟩
    rw [Int.mul_assoc]
    have h := (F (P*r)).mpr ⟨r,rfl⟩
    intro t
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨x-P*r,(h _).mp (by simpa using hx),by rw [Int.mul_sub]; omega⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x+P*r,(h _).mpr hx,by rw [Int.mul_add]⟩

def common {ι : Type} (B : ι → Int → Prop) (P : Int) :=
  ∃ D, (∀ s, Period D s ↔ P ∣ s) ∧ ∀ i, Tiles (B i) D

/-- Simultaneous least-period compatibility is preserved and reflected. -/
theorem transfer {ι : Type} (i : ι) (B : ι → Int → Prop) (hm : 0 < m) (P : Int) :
    common (fun j => block m (B j)) (m*P) ↔ common B P := by
  constructor
  · rintro ⟨D,F,T⟩
    obtain ⟨a,⟨_,ca⟩,_⟩ := T i 0
    refine ⟨slice m (0-a) D,?_,fun j => descend hm (T j) ca⟩
    intro s
    rw [← periods (T i) hm ca,F]
    constructor
    · rintro ⟨r,e⟩
      rw [Int.mul_assoc] at e
      exact ⟨r,cancel hm e⟩
    · rintro ⟨r,rfl⟩
      exact ⟨r,by rw [Int.mul_assoc]⟩
  · rintro ⟨D,F,T⟩
    exact ⟨scaled m D,exactUp hm (T i) F,fun j => ascend hm (T j)⟩

def size (n : Nat) (B : Int → Prop) :=
  ∃ f : Fin n → Int, (∀ x y, f x = f y → x = y) ∧ ∀ u, B u ↔ ∃ x, u = f x

theorem count (n : Nat) (h : SizeSix A) : size (6*n) (block n A) := by
  obtain ⟨f,inj,im⟩ := h
  let idx (x : Fin (6*n)) : Fin 6 := ⟨x.val%6,by omega⟩
  let g (x : Fin (6*n)) : Int := (n:Int)*f (idx x) + (x.val/6 : Nat)
  refine ⟨g,?_,?_⟩
  · intro x y e
    unfold g at e
    obtain ⟨a,b⟩ := digits (m := (n:Int)) (r := (x.val/6 : Nat)) (s := (y.val/6 : Nat)) (by omega) (by omega) (by omega) (by omega) e
    have z := congrArg Fin.val (inj _ _ a)
    simp only [idx] at z
    apply Fin.ext
    omega
  · intro t
    constructor
    · rintro ⟨a,r,ha,l,u,rfl⟩
      obtain ⟨i,rfl⟩ := (im a).mp ha
      let x : Fin (6*n) := ⟨6*r.toNat+i.val,by omega⟩
      have e : idx x = i := by apply Fin.ext; simp only [idx,x]; omega
      refine ⟨x,?_⟩
      unfold g
      rw [e]
      simp only [x]
      omega
    · rintro ⟨x,rfl⟩
      exact ⟨f (idx x),(x.val/6 : Nat),(im _).mpr ⟨_,rfl⟩,by omega,by omega,rfl⟩

theorem multiples (n k : Nat) (hn : 0 < n) :
    ∃ (P : Int) (A : Fin (k+3) → Int → Prop), 0 < P ∧
      (∀ i, size (6*n) (A i)) ∧
      (∀ i, ∃ C, (∀ s, Period C s ↔ P ∣ s) ∧ ∀ j, j ≠ i → Tiles (A j) C) ∧
      ¬ common A P := by
  obtain ⟨P,A,hP,H,D,F⟩ := unbounded k
  have hm : 0 < (n:Int) := by omega
  refine ⟨n*P,fun j => block n (A j),Int.mul_pos hm hP,fun j => count n (H j),?_,
    fun h => F ((transfer 0 A hm P).mp h)⟩
  intro i
  obtain ⟨C,E,T⟩ := D i
  have t : ∃ j : Fin (k+3), j ≠ i := by
    by_cases h : i = 0
    · exact ⟨⟨1,by omega⟩,by subst i; intro e; have bad : (1 : Nat) = 0 := congrArg Fin.val e; contradiction⟩
    · exact ⟨0,Ne.symm h⟩
  obtain ⟨j,hj⟩ := t
  exact ⟨scaled n C,exactUp hm (T j hj) E,fun l hl => ascend hm (T l hl)⟩

end Unbounded.Blocks
#print axioms Unbounded.Blocks.transfer
#print axioms Unbounded.Blocks.multiples
