import CutSpectrum

namespace Eight.Ring

abbrev R (t m : Nat) := Fin t × V m

def next {t : Nat} (i : Fin t) : Fin t :=
  if h : i.val+1<t then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩
def prev {t : Nat} (i : Fin t) : Fin t :=
  if h : i.val=0 then ⟨t-1,by have := i.isLt; omega⟩
  else ⟨i.val-1,by have := i.isLt; omega⟩

theorem next_prev {t : Nat} (i : Fin t) : next (prev i) = i := by
  have hi := i.isLt
  apply Fin.ext
  by_cases hz : i.val=0
  · have hnot : ¬ t-1+1<t := by omega
    simp [prev,hz,next,hnot]
  · have hlt : i.val-1+1<t := by omega
    simp [prev,hz,next,hlt]
    omega

theorem prev_next {t : Nat} (i : Fin t) : prev (next i) = i := by
  have hi := i.isLt
  apply Fin.ext
  by_cases hlt : i.val+1<t
  · simp [next,hlt,prev]
  · simp [next,hlt,prev]
    omega

theorem next_ne {t : Nat} (ht : 2 ≤ t) (i : Fin t) : next i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  unfold next at e
  split at e <;> simp_all <;> omega

theorem prev_ne {t : Nat} (ht : 2 ≤ t) (i : Fin t) : prev i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  unfold prev at e
  split at e <;> simp_all <;> omega

def pack {t m : Nat} (x : R t m) : V (t*m) :=
  (x.2.1,⟨x.1.val*m+x.2.2.val,by
    have h := x.2.2.isLt
    have ht := Nat.mul_le_mul_right m (show x.1.val+1≤t by have := x.1.isLt; omega)
    rw [Nat.add_mul,Nat.one_mul] at ht
    omega⟩)

def unpack {t m : Nat} (hm : 0<m) (x : V (t*m)) : R t m :=
  (⟨x.2.val/m,(Nat.div_lt_iff_lt_mul hm).2 x.2.isLt⟩,
    (x.1,⟨x.2.val%m,Nat.mod_lt _ hm⟩))

theorem unpack_pack {t m : Nat} (hm : 0<m) (x : R t m) :
    unpack hm (pack x) = x := by
  apply Prod.ext
  · apply Fin.ext
    change (x.1.val*m+x.2.2.val)/m=x.1.val
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul,Nat.one_mul]; have := x.2.2.isLt; omega
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      change (x.1.val*m+x.2.2.val)%m=x.2.2.val
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt x.2.2.isLt]

theorem pack_unpack {t m : Nat} (hm : 0<m) (x : V (t*m)) :
    pack (unpack hm x) = x := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change x.2.val/m*m+x.2.val%m=x.2.val
    rw [Nat.mul_comm (x.2.val/m) m,Nat.add_comm]
    exact Nat.mod_add_div _ _

def step {t m : Nat} (u v : V m) (x : R t m) (w : V m) : R t m :=
  (if x.2=u ∧ w=v then prev x.1
   else if x.2=v ∧ w=u then next x.1 else x.1,w)

theorem step_back {t m : Nat} {u v : V m} (hne : u≠v) (x : R t m) (w : V m) :
    step u v (step u v x w) x.2 = x := by
  obtain ⟨i,z⟩ := x
  by_cases h : z=u ∧ w=v
  · obtain ⟨rfl,rfl⟩ := h
    simp [step,hne,Ne.symm hne,next_prev]
  by_cases h' : z=v ∧ w=u
  · obtain ⟨rfl,rfl⟩ := h'
    simp [step,hne,Ne.symm hne,prev_next]
  have h₁ : ¬ (w=u ∧ z=v) := by intro hh; exact h' ⟨hh.2,hh.1⟩
  have h₂ : ¬ (w=v ∧ z=u) := by intro hh; exact h ⟨hh.2,hh.1⟩
  simp [step,h,h',h₁,h₂]

theorem step_local {t m : Nat} (u v : V m) (x : R t m) (w : V m) :
    (step u v x w).2 = w := rfl

def edge {t m : Nat} (H : Graph m) (u v : V m) (x y : R t m) : Prop :=
  H.E x.2 y.2 ∧ y = step u v x y.2

theorem edge_symm {t m : Nat} {H : Graph m} {u v : V m} (hne : u≠v)
    {x y : R t m} (e : edge H u v x y) : edge H u v y x := by
  refine ⟨H.symm e.1,?_⟩
  rw [e.2,step_back hne]

theorem edge_local {t m : Nat} {H : Graph m} {u v : V m} {x y : R t m}
    (e : edge H u v x y) : H.E x.2 y.2 := e.1

theorem edge_same {t m : Nat} (ht : 2≤t) {H : Graph m} {u v : V m} (hne : u≠v)
    {x y : R t m} (e : edge H u v x y) (same : x.1=y.1) :
    ¬ (x.2=u ∧ y.2=v) ∧ ¬ (x.2=v ∧ y.2=u) := by
  have q := congrArg Prod.fst e.2
  constructor
  · intro h
    change y.1 = (step u v x y.2).1 at q
    simp [step,h.1,h.2] at q
    exact prev_ne ht x.1 (q.symm.trans same.symm)
  · intro h
    change y.1 = (step u v x y.2).1 at q
    simp [step,h.1,h.2,hne,Ne.symm hne] at q
    exact next_ne ht x.1 (q.symm.trans same.symm)

-- The original near-cubic graph is the closed cubic graph with a specified
-- virtual edge removed; this adapter replaces that edge in each copy by
-- exactly one cross edge in each direction.
def graph {t m : Nat} (hm : 0<m) (H : Graph m) (u v : V m) (hne : u≠v) :
    Graph (t*m) where
  E x y := edge H u v (unpack hm x) (unpack hm y)
  symm := edge_symm hne
  side := fun e => H.side e.1
  start x i := pack (step u v (unpack hm x) (H.start (unpack hm x).2 i))
  adj x i := by
    change edge H u v (unpack hm x) (unpack hm (pack _))
    rw [unpack_pack]
    exact ⟨H.adj _ _,rfl⟩
  inj x i j e := by
    have h := congrArg (fun z => (unpack hm z).2) e
    simp only [unpack_pack,step_local] at h
    exact H.inj _ _ _ h
  turn x y i := pack (step u v (unpack hm y)
    (H.turn (unpack hm x).2 (unpack hm y).2 i))
  exit {x y} e i := by
    change edge H u v (unpack hm x) (unpack hm y) at e
    obtain ⟨h₁,h₂⟩ := H.exit e.1 i
    refine ⟨?_,?_⟩
    · change edge H u v (unpack hm y) (unpack hm (pack _))
      rw [unpack_pack]
      exact ⟨h₁,rfl⟩
    · intro h
      have z := congrArg (fun z => (unpack hm z).2) h
      simp only [unpack_pack,step_local] at z
      exact h₂ z
  distinct {x y} e i j eq := by
    change edge H u v (unpack hm x) (unpack hm y) at e
    have z := congrArg (fun z => (unpack hm z).2) eq
    simp only [unpack_pack,step_local] at z
    exact H.distinct e.1 i j z
  cover {x y z} e₁ e₂ ne := by
    change edge H u v (unpack hm x) (unpack hm y) at e₁
    change edge H u v (unpack hm y) (unpack hm z) at e₂
    have hlocal : (unpack hm x).2 ≠ (unpack hm z).2 := by
      intro e
      have eb := edge_symm hne e₁
      have h : unpack hm x = unpack hm z := eb.2.trans (by rw [e,← e₂.2])
      exact ne (by simpa only [pack_unpack] using congrArg pack h)
    obtain ⟨i,hi⟩ := H.cover e₁.1 e₂.1 hlocal
    refine ⟨i,?_⟩
    rw [hi,← e₂.2,pack_unpack]

end Eight.Ring

#print axioms Eight.Ring.next_prev
#print axioms Eight.Ring.prev_next
#print axioms Eight.Ring.unpack_pack
#print axioms Eight.Ring.pack_unpack
#print axioms Eight.Ring.step_back
#print axioms Eight.Ring.graph
