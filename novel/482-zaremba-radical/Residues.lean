module

public import Asymmetric
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Residues of denominators with an asymmetric fold

Three synchronized substitutions act on the inner words of A, B and C.
The first component has two-dimensional unimodular transitions. Modulo any
positive integer the transitions can be inverted by positive iteration.
A product gives a shear of step 24. Twelve short paths cover the odd
residues modulo 24 before using the shear.
-/
namespace ProofAtlas500.Asymmetric
open ProofAtlas500.Zaremba

set_option maxHeartbeats 1800000

private def RelA (k : ℕ) (a b : ℕ × ℕ) : Prop :=
  k*a.1 = b.1 + b.2 ∧ k*a.2 + 3*b.2 = b.1

private def RelC (c b : ℕ × ℕ) : Prop :=
  4*c.1 = 3*b.1 + b.2 ∧ 4*c.2 + b.2 = b.1

private def Sync (A B C : List ℕ) : Prop :=
  Valid 5 A ∧ Valid 5 B ∧ Valid 5 C ∧
  RelA 2 (act A (3,1)) (act B (5,1)) ∧
  RelA 4 (act A (1,0)) (act B (3,1)) ∧
  RelC (act C (4,1)) (act B (5,1))

private theorem initial : Sync [] [] [] := by
  unfold Sync
  exact ⟨by decide,by decide,by decide,by unfold RelA; decide,
    by unfold RelA; decide,by unfold RelC; decide⟩

private theorem append_valid {A B : List ℕ} (h : Valid 5 A) (g : Valid 5 B) :
    Valid 5 (A ++ B) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (h d) (g d)

variable {A B C : List ℕ}

private theorem Sync.X (h : Sync A B C) : Sync ([4] ++ A) ([4] ++ B) ([4] ++ C) := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  refine ⟨append_valid (by decide) a,append_valid (by decide) b,append_valid (by decide) c,?_⟩
  simp only [RelA,RelC,act_append,act] at h₁ h₂ h₃ ⊢
  omega

private theorem Sync.Y (h : Sync A B C) :
    Sync ([5,1,3] ++ A) ([3,1,5] ++ B) ([4,2,2] ++ C) := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  refine ⟨append_valid (by decide) a,append_valid (by decide) b,append_valid (by decide) c,?_⟩
  simp only [RelA,RelC,act_append,act] at h₁ h₂ h₃ ⊢
  omega

private theorem Sync.D (h : Sync A B C) :
    Sync ([3,1,5,4] ++ A) ([4,2,2,4] ++ B) ([4,5,1,3] ++ C) := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  refine ⟨append_valid (by decide) a,append_valid (by decide) b,append_valid (by decide) c,?_⟩
  simp only [RelA,RelC,act_append,act] at h₁ h₂ h₃ ⊢
  omega

private theorem wrap (w : List ℕ) (h : Valid 5 w) (x y : ℕ)
    (hx : 2 ≤ x) (hx' : x ≤ 5) (hy : 2 ≤ y) (hy' : y ≤ 5) :
    Block (x*(act w (y,1)).1+(act w (y,1)).2) (x*den w+num w)
      (act w (y,1)).1 (den w) := by
  refine ⟨x,y,w,hx,hy,?_,?_⟩
  · intro n hn
    simp at hn
    rcases hn with rfl|hn|rfl
    · omega
    · exact h _ hn
    · omega
  · simp [Entries,den,num,act_append,act]

private theorem Sync.link (h : Sync A B C) :
    Linked (4*(act A (3,1)).1 + (act A (3,1)).2) := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  have ha := wrap A a 4 3 (by decide) (by decide) (by decide) (by decide)
  have hb := wrap B b 5 5 (by decide) (by decide) (by decide) (by decide)
  have hc := wrap C c 3 4 (by decide) (by decide) (by decide) (by decide)
  unfold RelA at h₁ h₂
  unfold RelC at h₃
  let q := 4*(act A (3,1)).1+(act A (3,1)).2
  have eb : 5*(act B (5,1)).1+(act B (5,1)).2 = 2*q := by unfold q; omega
  have ec : 3*(act C (4,1)).1+(act C (4,1)).2 = q := by unfold q; omega
  rw [eb] at hb
  rw [ec] at hc
  refine ⟨_,_,_,_,_,_,_,_,_,ha,hb,hc,?_,by omega⟩
  unfold den num
  rw [linear B 3 1] at h₂
  rw [linear B 5 1] at h₁
  simp only [den,num,Nat.mul_one] at h₂ h₁
  omega


variable {m : ℕ}

private def Reach (p : ZMod m × ZMod m) : Prop :=
  ∃ A B C, Sync A B C ∧ ((↑(act A (3,1)).1, ↑(act A (3,1)).2) : ZMod m × ZMod m) = p

private def X (p : ZMod m × ZMod m) := (4*p.1+p.2,p.1)
private def Y (p : ZMod m × ZMod m) := (23*p.1+6*p.2,4*p.1+p.2)
private def D (p : ZMod m × ZMod m) := (96*p.1+23*p.2,25*p.1+6*p.2)

variable {p : ZMod m × ZMod m}

private theorem goX (h : Reach p) : Reach (X p) := by
  obtain ⟨A,B,C,h,rfl⟩ := h
  refine ⟨_,_,_,h.X,?_⟩
  simp [X,act]

private theorem goY (h : Reach p) : Reach (Y p) := by
  obtain ⟨A,B,C,h,rfl⟩ := h
  refine ⟨_,_,_,h.Y,?_⟩
  simp only [Y,act_append,act,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Prod.mk.injEq]
  constructor <;> ring

private theorem goD (h : Reach p) : Reach (D p) := by
  obtain ⟨A,B,C,h,rfl⟩ := h
  refine ⟨_,_,_,h.D,?_⟩
  simp only [D,act_append,act,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Prod.mk.injEq]
  constructor <;> ring

private def invX (p : ZMod m × ZMod m) := (p.2,p.1-4*p.2)
private def invY (p : ZMod m × ZMod m) := (6*p.2-p.1,4*p.1-23*p.2)
private def invD (p : ZMod m × ZMod m) := (6*p.1-23*p.2,96*p.2-25*p.1)

variable [NeZero m]

/-- The inverse moves are only used in the finite residue space. -/
private theorem back {F G : ZMod m × ZMod m → ZMod m × ZMod m}
    (hf : ∀ x, Reach x → Reach (F x)) (hinv : Function.LeftInverse G F)
    (h : Reach p) : Reach (G p) := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => F^[n] p)
  wlog lt : i < j generalizing i j with w
  · exact w j i ne.symm eq.symm (by omega)
  have period : F (F^[j-i-1] p) = p := by
    apply hinv.injective.iterate i
    rw [← Function.iterate_succ_apply' F (j-i-1) p,← Function.iterate_add_apply,
      show i + (j-i-1+1) = j by omega]
    exact eq.symm
  have ok (n : ℕ) : Reach (F^[n] p) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hf _ ih
  have e := congrArg G period
  rw [hinv] at e
  rw [← e]
  exact ok _

private theorem backX (h : Reach p) : Reach (invX p) := by
  apply back (fun _ => goX) _ h
  rintro ⟨x,y⟩
  simp [invX,X]

private theorem backY (h : Reach p) : Reach (invY p) := by
  apply back (fun _ => goY) _ h
  rintro ⟨x,y⟩
  simp only [invY,Y,Prod.mk.injEq]
  constructor <;> ring

private theorem backD (h : Reach p) : Reach (invD p) := by
  apply back (fun _ => goD) _ h
  rintro ⟨x,y⟩
  simp only [invD,D,Prod.mk.injEq]
  constructor <;> ring

private theorem shear {x y : ZMod m} (h : Reach (x,y)) : Reach (x,y+24*x) := by
  have r := backX (goY (backD (goX (goY (backD (goX (goX h)))))))
  convert r using 1
  simp only [X,Y,invD,invX,Prod.mk.injEq]
  constructor <;> ring

private theorem shift {x y : ZMod m} (h : Reach (x,y)) (k : ZMod m) :
    Reach (x,y+24*k*x) := by
  have t (n : ℕ) : Reach (x,y+24*n*x) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      convert shear ih using 1
      simp only [Nat.cast_add,Nat.cast_one,Prod.mk.injEq,true_and]
      ring
  simpa using t k.val

private theorem raise24 (h : Reach p) : Reach (p.1,p.2+24*p.1*p.1) :=
  shift (x := p.1) (y := p.2) h p.1

/-- Short products give the 12 odd residues modulo 24, each with first
coordinate 1 or -1. The endpoints below are identities over any ZMod m. -/
private theorem starts (i : ℕ) (hi : i < 12) :
    ∃ p : ZMod m × ZMod m, Reach p ∧ p.1*p.1 = 1 ∧ 4*p.1+p.2 = 2*(i : ZMod m)+1 := by
  have h : Reach ((3,1) : ZMod m × ZMod m) := by
    refine ⟨_,_,_,initial,?_⟩
    simp [act]
  interval_cases i
  · refine ⟨_, backX (backX h), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, backX h, ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, goX (backD (goX h)), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, goX (backY h), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, raise24 (backX (goY (backD (goX h)))), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, backX (goY (backD h)), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, raise24 (goX (backY (backX h))), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, raise24 (goX (backD (goX (goY (goX (backD h)))))), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, raise24 (backX (goY (goX (backD h)))), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, raise24 (backX (backX (goD (goX (backD h))))), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, raise24 (goX (goX (backD h))), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring
  · refine ⟨_, raise24 (goX (backD h)), ?_⟩
    constructor <;> dsimp [X,Y,D,invX,invY,invD] <;> ring

private theorem hit_odd (n : ℕ) :
    ∃ q : ℕ, Linked q ∧ q % m = (2*n+1) % m := by
  obtain ⟨⟨x,y⟩,h,hx,e⟩ := starts (m := m) (n%12) (by omega)
  change x*x = 1 at hx
  change 4*x+y = 2*↑(n%12)+1 at e
  have out := shift h ((↑(n/12) : ZMod m)*x)
  obtain ⟨A,B,C,hs,eq⟩ := out
  refine ⟨_,hs.link,(ZMod.natCast_eq_natCast_iff' _ _ m).mp ?_⟩
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
  have en : (n : ZMod m) = ↑(n%12) + 12*↑(n/12) := by
    have ee := congrArg (fun v : ℕ => (v : ZMod m)) (Nat.mod_add_div n 12).symm
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using ee
  rw [Nat.cast_add,Nat.cast_mul,e₁,e₂,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_ofNat,en]
  rw [mul_assoc 24, mul_assoc _ x x,hx,mul_one]
  rw [← add_assoc,e]
  ring

/-- Every progression containing an odd integer contains arbitrarily large
linked denominators. The extra factor in the modulus imposes the lower bound. -/
theorem linked_residue (m N r : ℕ) (hm : 0 < m) (hr : r % 2 = 1) :
    ∃ q : ℕ, N ≤ q ∧ q % m = r % m ∧ Linked q := by
  let n := r/2 + m*N
  let L := m*(2*n+2)
  have hL : 2*n+1 < L :=
    (show 2*n+1 < 2*n+2 by omega).trans_le (Nat.le_mul_of_pos_left _ hm)
  let _ : NeZero L := ⟨by omega⟩
  obtain ⟨q,hq,eq⟩ := hit_odd (m := L) n
  have e : q % L = 2*n+1 := eq.trans (Nat.mod_eq_of_lt hL)
  have ge := Nat.mod_le q L
  have ex : 2*n+1 = r+m*(2*N) := by
    dsimp [n]
    have : r = 2*(r/2)+1 := by omega
    rw [Nat.mul_add,Nat.mul_left_comm m 2]
    omega
  have hq' : q ≡ 2*n+1 [MOD L] := eq
  refine ⟨q,?_,?_,hq⟩
  · have := Nat.le_mul_of_pos_left N hm
    dsimp [n] at e
    omega
  · have low := hq'.of_dvd (Nat.dvd_mul_right m (2*n+2))
    rw [ex] at low
    exact low.trans (by simp [Nat.ModEq])

end ProofAtlas500.Asymmetric
