import Blocks
namespace Blocks
open Eight
variable {n : Nat} {G : Graph n} {b : Board} {P Q : Nat → V n} {x y : Nat} {a : V n}

-- Each low twelve-bit field gives a block followed by the next point.
def trail (b : Board) (y : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, i, _, ps, _ => i == y && !ps.testBit i
  | k+1, i, w, ps, bs =>
    let j := w % 64
    let t := w / 64 % 64
    !ps.testBit i && !bs.testBit j && decide (j < b.d) && decide (t < b.m) &&
    cell b i j && cell b t j &&
    trail b y k t (w/4096) (ps ||| 2^i) (bs ||| 2^j)

structure Segment (G : Graph n) (b : Board) (P Q : Nat → V n) (a : V n)
    (x k ps bs : Nat) (f : Nat → V n) : Prop where
  start : f 0 = P x
  last : f (2*k+1) = a
  adj : ∀ i, i < 2*k+1 → G.E (f i) (f (i+1))
  inj : ∀ i j, i < j → j ≤ 2*k+1 → f i ≠ f j
  points : ∀ i t, i ≤ 2*k+1 → t < n → ps.testBit t = true → f i ≠ P t
  blocks : ∀ i t, i ≤ 2*k+1 → t < b.d → bs.testBit t = true → f i ≠ Q t

theorem sep (r : Model G b P Q) {i j} (hi : i < n) (hj : j < b.d) : P i ≠ Q j := by
  intro e
  have := r.side i j hi hj
  rw [← e] at this
  cases q : (P i).1 <;> simp [q] at this

def prepend (u v : V n) (f : Nat → V n) : Nat → V n
  | 0 => u
  | 1 => v
  | i+2 => f i

theorem build (r : Model G b P Q) (ea : G.E (P y) a) (ny : y < n)
    (free : New b Q a) (k x w ps bs) (nx : x < n)
    (ok : trail b y k x w ps bs = true) :
    ∃ f, Segment G b P Q a x k ps bs f := by
  induction k generalizing x w ps bs with
  | zero =>
    simp only [trail,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨rfl,u⟩ := ok
    have ne (t) (h : t < n) : a ≠ P t := by
      intro eq
      have e := G.side ea
      rw [eq,r.color _ _ h nx] at e
      cases g : (P x).1 <;> simp [g] at e
    refine ⟨fun i => if i=0 then P x else a,rfl,rfl,?_,?_,?_,?_⟩
    · intro i h;rw [show i=0 by omega];exact ea
    · intro i j t l;rw [show i=0 by omega,show j=1 by omega];exact (ne _ nx).symm
    · intro i t _ ht e
      split
      · exact fun h => by have := r.inj _ _ nx ht h;grind
      exact ne _ ht
    · intro i t _ ht _
      split
      · exact sep r nx ht
      exact free t ht
  | succ k ih =>
    simp only [trail,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨px,bj⟩,jd⟩,tm⟩,ex⟩,et⟩,tail⟩ := ok
    let j := w%64
    have tn := Nat.lt_of_lt_of_le tm r.pts
    obtain ⟨f,D⟩ := ih _ _ _ _ tn tail
    have xp (i) (hi : i ≤ 2*k+1) : f i ≠ P x :=
      D.points _ _ hi nx (by simp [Nat.testBit_or])
    have jq (i) (hi : i ≤ 2*k+1) : f i ≠ Q j :=
      D.blocks _ _ hi jd (by simp [j,Nat.testBit_or])
    refine ⟨prepend (P x) (Q j) f,rfl,?_,?_,?_,?_,?_⟩
    · rw [show 2*(k+1)+1=2*k+1+2 by omega];exact D.last
    · intro i hi
      match i with
      | 0 => exact (r.exactEdge _ _ nx jd).2 ex
      | 1 =>
        change G.E (Q j) (f 0)
        rw [D.start]; exact G.symm ((r.exactEdge _ _ tn jd).2 et)
      | i+2 => exact D.adj _ (by omega)
    · intro i l lt le
      match l with
      | 0 => omega
      | 1 => rw [show i=0 by omega];exact sep r nx jd
      | l+2 =>
        match i with
        | 0 => exact (xp l (by omega)).symm
        | 1 => exact (jq l (by omega)).symm
        | i+2 => exact D.inj i l (by omega) (by omega)
    · intro i t hi ht h
      match i with
      | 0 => exact fun e => by have := r.inj _ _ nx ht e;grind
      | 1 => exact (sep r ht jd).symm
      | i+2 => exact D.points i t (by omega) ht (by simp [Nat.testBit_or,h])
    · intro i t hi ht h
      match i with
      | 0 => exact sep r nx ht
      | 1 =>
        change Q (w%64) ≠ Q t
        exact fun e => by have := r.distinct _ _ jd ht e;grind
      | i+2 => exact D.blocks i t (by omega) ht (by simp [Nat.testBit_or,h])

def test (v i : Nat) := Nat.beq (Nat.land 1 (Nat.shiftRight v i)) 1
def fast (b : Board) (y : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, i, _, ps, _ => Nat.beq i y && !(test ps i)
  | k+1, i, w, ps, bs =>
    let j := Nat.mod w 64
    let t := Nat.mod (Nat.div w 64) 64
    !(test ps i) && !(test bs j) && Nat.ble (Nat.succ j) b.d && Nat.ble (Nat.succ t) b.m &&
    test b.bits (Nat.add (Nat.mul 64 i) j) && test b.bits (Nat.add (Nat.mul 64 t) j) &&
    fast b y k t (Nat.div w 4096) (Nat.lor ps (Nat.pow 2 i)) (Nat.lor bs (Nat.pow 2 j))

theorem test_eq (v i) : test v i = v.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [test,Nat.beq_eq]
  change (1 &&& (v >>> i) = 1) ↔ _
  rw [Nat.and_comm,Nat.and_one_is_mod,← show (v >>> i).testBit 0 = v.testBit i from Nat.testBit_shiftRight v,Nat.testBit_zero]
  exact (decide_eq_true_iff).symm

theorem fast_eq (b y k x w ps bs) : fast b y k x w ps bs = trail b y k x w ps bs := by
  induction k generalizing x w ps bs with
  | zero => simp only [fast,trail,test_eq];rfl
  | succ k ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [fast,trail,test_eq,ih,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq]
    rfl

def forbid (b : Board) (x y w : Nat) :=
  fast b y (w%8) x (w/8) 0 0 && (w%8 == 1 || w%8 == 3 || w%8 == 7)

theorem forbidden (r : Model G b P Q) (no : Grow.Clean G) (free : New b Q a)
    (nx : x < n) (ny : y < n) (ex : G.E (P x) a) (ey : G.E (P y) a)
    (w : Nat) (h : forbid b x y w = true) : False := by
  simp only [forbid,fast_eq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨f,D⟩ := build r ey ny free _ _ _ _ _ nx h.1
  let k := 2*(w%8)+2
  let p := fun i => if i=k then P x else f i
  have lt (i) (hi : i < k) : p i = f i := ite_eq_right (by omega)
  have cy : Cycle G k := by
    refine ⟨p,?_,?_,?_⟩
    · rw [lt 0 (by unfold k;omega),D.start];exact (ite_eq_left rfl).symm
    · intro i hi
      rw [lt i hi]
      by_cases t : i+1 < k
      · rw [lt _ t];exact D.adj i (by unfold k at *;omega)
      rw [show i+1=k by omega,show p k=P x from ite_eq_left rfl,
        show i=2*(w%8)+1 by unfold k at *;omega,D.last]
      exact G.symm ex
    intro i j ij hj
    rw [lt i (by omega),lt j hj]
    exact D.inj _ _ ij (by unfold k at *;omega)
  have cases : k=4 ∨ k=8 ∨ k=16 := by unfold k;omega
  rcases cases with h|h|h
  · rw [h] at cy; exact no.four cy
  · rw [h] at cy; exact no.eight cy
  rw [h] at cy; exact no.sixteen cy
end Blocks
