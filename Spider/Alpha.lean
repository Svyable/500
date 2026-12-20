module

public import Init

@[expose] public section

namespace Rofa
abbrev Seq := Nat → Nat
def cap (n i : Nat) := (n-i%2)/2
def sum (f : Seq) (i : Nat) := f i + f (i+1)
structure Alpha (n : Nat) (f : Seq) : Prop where
  bound : ∀ i, i ≤ n → f i ≤ cap n i
  inj : ∀ i j, i ≤ n → j ≤ n → i%2 = j%2 → f i = f j → i = j
  small : ∀ i, i < n → sum f i < n
  diff : ∀ i j, i < n → j < n → sum f i = sum f j → i = j

set_option maxHeartbeats 2000000
def rev (n : Nat) (f : Seq) : Seq := fun i => f (n-i)
def mirror (n : Nat) (f : Seq) : Seq := fun i => cap n i - f i

theorem Alpha.revPath {n f} (h : Alpha n f) : Alpha n (rev n f) := by
  have e (i) (hi : i < n) : sum (rev n f) i = sum f (n-1-i) := by
    unfold sum rev
    rw [show n-(i+1) = n-1-i by omega, show n-1-i+1 = n-i by omega, Nat.add_comm]
  constructor
  · intro i hi
    have := h.bound (n-i) (by omega)
    unfold rev cap at *
    omega
  · intro i j hi hj p q
    have := h.inj (n-i) (n-j) (by omega) (by omega) (by omega) q
    omega
  · intro i hi; rw [e i hi]; exact h.small _ (by omega)
  · intro i j hi hj q
    rw [e i hi,e j hj] at q
    have := h.diff _ _ (by omega) (by omega) q
    omega

theorem Alpha.mir {n f} (h : Alpha n f) : Alpha n (mirror n f) := by
  have e (i) (hi : i < n) : sum (mirror n f) i + sum f i = n-1 := by
    have a := h.bound i (by omega)
    have b := h.bound (i+1) hi
    unfold sum mirror
    unfold cap at *
    omega
  constructor
  · intro i hi; unfold mirror; omega
  · intro i j hi hj p q
    apply h.inj i j hi hj p
    have a := h.bound i hi
    have b := h.bound j hj
    unfold mirror at q
    unfold cap at *
    omega
  · intro i hi; have := e i hi; omega
  · intro i j hi hj q
    have a := e i hi
    have b := e j hj
    apply h.diff i j hi hj; omega

def wale : Seq := fun i => i/2
theorem simple (n : Nat) : Alpha n wale := by
  constructor <;> intros <;> simp only [cap,sum,wale] at * <;> omega

def splice (p : Nat) (a b : Seq) : Seq := fun i =>
  if i < p then a i else b (i-p) + (p+(i-p)%2)/2

theorem join {m n a b} (ha : Alpha m a) (hb : Alpha n b)
    (seam : a m + b 0 = m/2) : Alpha (m+1+n) (splice (m+1) a b) := by
  let f := splice (m+1) a b
  have left (i) (hi : i < m) : sum f i = sum a i := by simp [f,splice,sum,show i<m+1 by omega,show i+1<m+1 by omega]
  have mid : sum f m = m := by
    simp [sum,f,splice]; omega
  have right (i) (hi : m < i) : sum f i = sum b (i-(m+1)) + (m+1) := by
    simp only [sum,f,splice,ite_eq_right (show ¬i<m+1 by omega),ite_eq_right (show ¬i+1<m+1 by omega),
      show i+1-(m+1) = i-(m+1)+1 by omega]
    omega
  have cut (i) (hi : i < m+1+n) :
      (i<m ∧ sum f i < m) ∨ (i=m ∧ sum f i=m) ∨
      (m<i ∧ m<sum f i ∧ sum f i < m+1+n) := by
    by_cases l : i<m
    · left; rw [left i l]; exact ⟨l,ha.small i l⟩
    by_cases t : i=m
    · subst i; exact .inr (.inl ⟨rfl,mid⟩)
    have r := hb.small (i-(m+1)) (by omega)
    rw [right i (by omega)]
    omega
  constructor
  · intro i hi
    have x := hb.bound (i-(m+1)) (by omega)
    unfold splice
    split
    · have y := ha.bound i (by omega); unfold cap at *; omega
    · unfold cap at *; omega
  · intro i j hi hj p q
    unfold splice at q
    split at q <;> split at q
    · exact ha.inj i j (by omega) (by omega) p q
    · have x := ha.bound i (by omega); unfold cap at x; omega
    · have x := ha.bound j (by omega); unfold cap at x; omega
    · have := hb.inj (i-(m+1)) (j-(m+1)) (by omega) (by omega) (by omega) (by omega)
      omega
  · intro i hi; change sum f i < _; have := cut i hi; omega
  · intro i j hi hj q
    change sum f i = sum f j at q
    have x := cut i hi
    have y := cut j hj
    by_cases l : i<m
    · have lj : j < m := by omega
      rw [left i l,left j lj] at q
      exact ha.diff _ _ l (by omega) q
    by_cases r : m<i
    · have rj : m < j := by omega
      rw [right i r,right j rj] at q
      have := hb.diff (i-(m+1)) (j-(m+1)) (by omega) (by omega) (by omega)
      omega
    omega
