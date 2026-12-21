import Base

namespace Fringe
set_option maxHeartbeats 3000000

def Live (n : Nat) (d : Table) (a b c : Nat) : Prop :=
  1 ≤ a ∧ a < b ∧ b < c ∧ 2*c < n ∧ a+b+c = n ∧
    (d a b ≠ 0 ∨ d a c ≠ 0 ∨ d b c ≠ 0)

/-- The top two sizes of distinct live triples are disjoint. -/
def Matching (n : Nat) (d : Table) : Prop :=
  ∀ a b c x y z, Live n d a b c → Live n d x y z →
    (b = y ∨ b = z ∨ c = y ∨ c = z) → a = x ∧ b = y ∧ c = z

variable {n M : Nat} {d : Table}

private theorem terminal (h : Kernel n M d) (small : 2*M < n)
    {i j : Nat} (lo : 1 ≤ i) (lt : i < j) (top : n ≤ 2*(i+j)) (v : d i j ≠ 0) :
    ∃ a b c, Live n d a b c ∧
      ((i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)) := by
  have hj : j ≤ M := by
    by_cases u : M < j
    · exact False.elim (v (h.absent i j u))
    omega
  let k := n-i-j
  have s : i+j+k = n := by unfold k; omega
  by_cases big : M < k
  · have q := h.rim i j k lo (by omega) (by omega) (by omega) s
    rw [h.absent i k big, h.absent j k big] at q
    omega
  by_cases l : k < i
  · exact ⟨k,i,j,⟨by omega,l,lt,by omega,by omega,.inr (.inr v)⟩,.inr (.inr ⟨rfl,rfl⟩)⟩
  by_cases p : k = i
  · have q := h.rim i i j lo (by omega) (by omega) (by omega) (by omega)
    rw [h.diag] at q
    omega
  by_cases r : k < j
  · exact ⟨i,k,j,⟨lo,by omega,r,by omega,by omega,.inr (.inl v)⟩,.inr (.inl ⟨rfl,rfl⟩)⟩
  by_cases t : k = j
  · have q := h.rim i j j lo (by omega) (by omega) (by omega) (by omega)
    rw [h.diag] at q
    omega
  exact ⟨i,j,k,⟨lo,lt,by omega,by omega,s,.inl v⟩,.inl ⟨rfl,rfl⟩⟩

/-- Above every live middle size, a nonzero entry must already be terminal. -/
private theorem direct (h : Kernel n M d) (small : 2*M < n)
    {B : Nat} (bound : ∀ a b c, Live n d a b c → b ≤ B)
    {i j : Nat} (lo : 1 ≤ i) (lt : i < j) (above : B < j) (v : d i j ≠ 0) :
    ∃ a b, Live n d a b j ∧ (i = a ∨ i = b) := by
  suffices aux : ∀ k x y, M < y+k → 1 ≤ x → x < y → B < y → d x y ≠ 0 →
      ∃ a b, Live n d a b y ∧ (x = a ∨ x = b) by
    exact aux M i j (by omega) lo lt above v
  intro k
  induction k with
  | zero =>
    intro x y hy _ _ _ w
    exact False.elim (w (h.absent x y (by omega)))
  | succ k ih =>
    intro x y hy hx xy by' w
    by_cases split : 2*(x+y) < n
    · have eq := h.split x y hx (by omega) split
      have kill : ∀ z, 1 ≤ z → z ≤ y → x ≤ z → (z = x ∨ z = y) → d z (x+y) = 0 := by
        intro z l u p side
        by_cases nz : d z (x+y) ≠ 0
        · obtain ⟨a,b,t,e⟩ := ih z (x+y) (by omega) l (by omega) (by omega) nz
          have le := bound a b _ t
          obtain ⟨_,_,sc,half,total,_⟩ := t
          omega
        omega
      have f := kill x hx (by omega) (by omega) (.inl rfl)
      have g := kill y (by omega) (by omega) (by omega) (.inr rfl)
      omega
    obtain ⟨a,b,c,t,e⟩ := terminal h small hx xy (by omega) w
    have le := bound a b c t
    have yc : y = c := by omega
    subst c
    exact ⟨a,b,t,by omega⟩

private theorem mass2 (h : Kernel n M d) {a b j : Nat}
    (la : 1 ≤ a) (ab : a < b) (bj : b < j)
    (only : ∀ i, 1 ≤ i → i < j → d i j ≠ 0 → i = a ∨ i = b) :
    d a j + d b j = 0 := by
  have p : ∀ k, k < j → col d j k =
      (if a ≤ k then d a j else 0) + (if b ≤ k then d b j else 0) := by
    intro k
    induction k with
    | zero => intro; simp [col, show ¬a ≤ 0 by omega, show ¬b ≤ 0 by omega]
    | succ k ih =>
      intro l
      rw [col, ih (by omega)]
      by_cases u : k+1 = a
      · rw [u]; (repeat' first | split) <;> omega
      by_cases v : k+1 = b
      · rw [v]; (repeat' first | split) <;> omega
      have z : d (k+1) j = 0 := by
        by_cases w : d (k+1) j ≠ 0
        · have := only _ (by omega) l w
          omega
        omega
      (repeat' first | split) <;> omega
  have eq := p (j-1) (by omega)
  rw [h.mass, if_pos (by omega), if_pos (by omega)] at eq
  exact eq.symm

private theorem removeMax (h : Kernel n M d) (small : 2*M < n)
    (matchH : Matching n d) {a b c : Nat} (t : Live n d a b c)
    (bound : ∀ x y z, Live n d x y z → y ≤ b) : False := by
  have copy := t
  obtain ⟨la,ab,bc,sc,sum,v⟩ := copy
  have colc : ∀ i, 1 ≤ i → i < c → d i c ≠ 0 → i = a ∨ i = b := by
    intro i li ic nz
    obtain ⟨x,y,l,e⟩ := direct h small bound li ic bc nz
    have := matchH a b c x y c t l (.inr (.inr (.inr rfl)))
    omega
  have cancel := mass2 h la ab bc colc
  have rim := h.rim a b c la (by omega) (by omega) (by omega) sum
  have zero : d a b = 0 := by omega
  have colb : ∀ i, 1 ≤ i → i < b → d i b ≠ 0 → i = c-b ∨ i = a := by
    intro i li ib nz
    by_cases s : 2*(i+b) < n
    · have eq := h.split i b li (by omega) s
      have mid : ∀ x, 1 ≤ x → x < i+b → (x = i ∨ x = b) → d x (i+b) ≠ 0 → i+b = c := by
        intro x lx xb side ne
        obtain ⟨p,q,l,e⟩ := direct h small bound lx xb (by omega) ne
        have qb := bound p q _ l
        unfold Live at l
        have qb' : b = q := by omega
        have := matchH a b c p q (i+b) t l (.inl qb')
        omega
      by_cases p : d i (i+b) ≠ 0
      · have := mid i li (by omega) (.inl rfl) p
        omega
      have := mid b (by omega) (by omega) (.inr rfl) (by omega)
      omega
    obtain ⟨x,y,z,l,e⟩ := terminal h small li ib (by omega) nz
    have := matchH a b c x y z t l (by omega)
    omega
  have cb := mass2 h (a := c-b) (b := a) (by omega) (by omega) ab colb
  have split := h.split (c-b) b (by omega) (by omega) (by omega)
  rw [show c-b+b = c by omega] at split
  have z : d (c-b) c = 0 := by
    by_cases nz : d (c-b) c ≠ 0
    · have := colc _ (by omega) (by omega) nz
      omega
    omega
  omega

theorem recoverMatching (h : Kernel n M d) (small : 2*M < n)
    (matchH : Matching n d) (i j : Nat) (lo : 1 ≤ i) (lt : i < j) : d i j = 0 := by
  have down : ∀ B : Nat, (∀ a b c, Live n d a b c → b ≤ B) →
      ∀ a b c, Live n d a b c → b ≤ 0 := by
    intro B
    induction B with
    | zero => exact fun h' => h'
    | succ B ih =>
      intro bound
      apply ih
      intro a b c t
      have le := bound a b c t
      by_cases e : b = B+1
      · exact False.elim (removeMax h small matchH t (by rw [e]; exact bound))
      omega
  have bound := down n (by intro a b c t; unfold Live at t; omega)
  by_cases nz : d i j ≠ 0
  · obtain ⟨a,b,t,_⟩ := direct h small bound lo lt (by omega) nz
    have := bound a b _ t
    unfold Live at t
    omega
  omega


/-- Testable from the one-cut spectrum. No reference to the unknown
differences occurs in the matching condition on S. -/
def SpectrumMatching (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ a b c x y z : Nat, S a → S b → S c → S x → S y → S z →
    a < b → b < c → a+b+c = n → x < y → y < z → x+y+z = n →
    (b = y ∨ b = z ∨ c = y ∨ c = z) → a = x ∧ b = y ∧ c = z

theorem recoverSpectrum (h : Kernel n M d) (small : 2*M < n)
    {S : Nat → Prop} (support : ∀ i j, i < j → d i j ≠ 0 → S i ∧ S j)
    (spec : SpectrumMatching n S) (i j : Nat) (lo : 1 ≤ i) (lt : i < j) :
    d i j = 0 := by
  have allS : ∀ a b c, Live n d a b c → S a ∧ S b ∧ S c := by
    intro a b c l
    obtain ⟨pa,ab,bc,hc,s,v⟩ := l
    have eq := h.rim a b c pa (by omega) (by omega) (by omega) s
    have ac : a < c := by omega
    by_cases u : d a b = 0
    · have x := support a c ac (by omega)
      have y := support b c bc (by omega)
      exact ⟨x.1,y.1,y.2⟩
    have x := support a b ab u
    refine ⟨x.1,x.2,?_⟩
    by_cases w : d a c = 0
    · exact (support b c bc (by omega)).2
    exact (support a c ac w).2
  refine recoverMatching h small ?_ i j lo lt
  intro a b c x y z u v
  obtain ⟨sa,sb,sc⟩ := allS a b c u
  obtain ⟨sx,sy,sz⟩ := allS x y z v
  unfold Live at u v
  exact spec a b c x y z sa sb sc sx sy sz (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end Fringe
#print axioms Fringe.recoverMatching
#print axioms Fringe.recoverSpectrum
