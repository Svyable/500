import RingGraph

namespace Eight.Ring

variable {t m : Nat} {H : Graph m} {u v : V m}

structure RCycle (H : Graph m) (u v : V m) (p : Nat → R t m) (k : Nat) : Prop where
  closed : p 0 = p k
  adj : ∀ i, i<k → edge H u v (p i) (p (i+1))
  inj : ∀ i j, i<j → j<k → p i ≠ p j

def rootLen (H : Graph m) (u v : V m) (a : Nat) : Prop :=
  0<a ∧ ∃ q, q 0=u ∧ q (a-1)=v ∧ Cut.Path H q a ∧
    ∀ i, i+1<a → ¬ (q i=u ∧ q (i+1)=v) ∧ ¬ (q i=v ∧ q (i+1)=u)

theorem unpack_cycle {hm : 0<m} {hne : u≠v} {k : Nat}
    (h : Cycle (graph (t:=t) hm H u v hne) k) :
    ∃ p : Nat → R t m, RCycle H u v p k := by
  obtain ⟨q,hc,he,hi⟩ := h
  refine ⟨fun i => unpack hm (q i),⟨congrArg (unpack hm) hc,he,?_⟩⟩
  intro i j ij hj eq
  exact hi i j ij hj (by simpa only [pack_unpack] using congrArg pack eq)

theorem cross {x y : R t m} (e : edge H u v x y) (ne : x.1≠y.1) :
    (x.2=v ∧ y.2=u ∧ y.1=next x.1) ∨
    (x.2=u ∧ y.2=v ∧ y.1=prev x.1) := by
  have q := congrArg Prod.fst e.2
  change y.1=(step u v x y.2).1 at q
  by_cases h : x.2=u ∧ y.2=v
  · exact .inr ⟨h.1,h.2,by simpa [step,h.1,h.2] using q⟩
  by_cases h' : x.2=v ∧ y.2=u
  · exact .inl ⟨h'.1,h'.2,by
      unfold step at q
      rw [ite_eq_right h,ite_eq_left h'] at q
      exact q⟩
  have ee : y.1=x.1 := by
    unfold step at q
    rw [ite_eq_right h,ite_eq_right h'] at q
    exact q
  exact False.elim (ne ee.symm)

theorem RCycle.reverse {p : Nat → R t m} {k : Nat}
    (h : RCycle H u v p k) (hne : u≠v) :
    RCycle H u v (fun i => p (k-i)) k := by
  constructor
  · simpa using h.closed.symm
  · intro i hi
    change edge H u v (p (k-i)) (p (k-(i+1)))
    rw [show k-i=k-(i+1)+1 by omega]
    exact edge_symm hne (h.adj _ (by omega))
  · intro i j ij hj eq
    change p (k-i)=p (k-j) at eq
    by_cases hz : i=0
    · subst i
      rw [Nat.sub_zero,←h.closed] at eq
      exact h.inj 0 (k-j) (by omega) (by omega) eq
    exact h.inj (k-j) (k-i) (by omega) (by omega) eq.symm

def rot {α : Type} (p : Nat → α) (k r i : Nat) :=
  if i<k-r then p (r+i) else p (i-(k-r))

theorem RCycle.rotate {p : Nat → R t m} {k r : Nat}
    (h : RCycle H u v p k) (hr : r<k) : RCycle H u v (rot p k r) k := by
  have left (i : Nat) (hi : i<k-r) : rot p k r i=p (r+i) := by simp [rot,hi]
  have right (i : Nat) (hi : k-r≤i) : rot p k r i=p (i-(k-r)) := by
    simp [rot,show ¬ i<k-r by omega]
  constructor
  · rw [left 0 (by omega),right k (by omega),show k-(k-r)=r by omega,Nat.add_zero]
  · intro i hi
    by_cases h₁ : i+1<k-r
    · rw [left i (by omega),left (i+1) h₁,←Nat.add_assoc]
      exact h.adj _ (by omega)
    by_cases h₂ : i<k-r
    · rw [left i h₂,right (i+1) (by omega),show i+1-(k-r)=0 by omega]
      rw [h.closed,show k=r+i+1 by omega]
      exact h.adj _ (by omega)
    rw [right i (by omega),right (i+1) (by omega),show i+1-(k-r)=i-(k-r)+1 by omega]
    exact h.adj _ (by omega)
  · intro i j ij hj
    by_cases h₁ : j<k-r
    · rw [left i (by omega),left j h₁]
      exact h.inj _ _ (by omega) (by omega)
    by_cases h₂ : i<k-r
    · rw [left i h₂,right j (by omega)]
      exact (h.inj _ _ (by omega) (by omega)).symm
    rw [right i (by omega),right j (by omega)]
    exact h.inj _ _ (by omega) (by omega)

theorem orient {p : Nat → R t m} {k : Nat} (hk : 3≤k)
    (h : RCycle H u v p k) (hne : u≠v)
    (hc : ∃ i, i<k ∧ (p i).1≠(p (i+1)).1) :
    ∃ q : Nat → R t m, RCycle H u v q k ∧
      (q 0).2=u ∧ (q (k-1)).2=v ∧
      (q 0).1=next (q (k-1)).1 := by
  have start {p : Nat → R t m} (h : RCycle H u v p k) {i : Nat} (hi : i<k)
      (hv : (p i).2=v) (hu : (p (i+1)).2=u) (hn : (p (i+1)).1=next (p i).1) :
      ∃ q : Nat → R t m, RCycle H u v q k ∧
        (q 0).2=u ∧ (q (k-1)).2=v ∧ (q 0).1=next (q (k-1)).1 := by
    by_cases ht : i+1=k
    · rw [ht,←h.closed] at hu hn
      rw [show i=k-1 by omega] at hv hn
      exact ⟨p,h,hu,hv,hn⟩
    let q := rot p k (i+1)
    have q0 : q 0=p (i+1) := by simp [q,rot,show 0<k-(i+1) by omega]
    have qlast : q (k-1)=p i := by
      simp [q,rot,show ¬ k-1<k-(i+1) by omega,show k-1-(k-(i+1))=i by omega]
    exact ⟨q,h.rotate (by omega),by rw [q0];exact hu,
      by rw [qlast];exact hv,by rw [q0,qlast];exact hn⟩
  obtain ⟨i,hi,hn⟩ := hc
  rcases cross (h.adj i hi) hn with ⟨hv,hu,hr⟩|⟨hu,hv,hr⟩
  · exact start h hi hv hu hr
  · have hj : k-(i+1)<k := by omega
    have eq : k-(k-(i+1))=i+1 := by omega
    have eq' : k-(k-(i+1)+1)=i := by omega
    apply start (h.reverse hne) hj
    · change (p (k-(k-(i+1)))).2=v
      rwa [eq]
    · change (p (k-(k-(i+1)+1))).2=u
      rwa [eq']
    · change (p (k-(k-(i+1)+1))).1=next (p (k-(k-(i+1)))).1
      rw [eq,eq',hr,next_prev]

theorem leastIndex (P : Nat → Prop) (b : Nat) (hex : ∃ i, i≤b ∧ P i) :
    ∃ i, i≤b ∧ P i ∧ ∀ j, j<i → ¬ P j := by
  induction b with
  | zero =>
    obtain ⟨i,hi,h⟩ := hex
    exact ⟨i,hi,h,by intros; omega⟩
  | succ b ih =>
    by_cases h : ∃ i, i≤b ∧ P i
    · obtain ⟨i,hi,hp,hm⟩ := ih h
      exact ⟨i,by omega,hp,hm⟩
    obtain ⟨i,hi,hp⟩ := hex
    have eq : i=b+1 := by
      apply Classical.byContradiction
      intro hn
      exact h ⟨i,by omega,hp⟩
    exact ⟨i,hi,hp,fun j hj hjp => h ⟨j,by omega,hjp⟩⟩

theorem last_exists {p : Nat → R t m} {k i : Nat}
    (h : RCycle H u v p k) (ht : 2≤t)
    (h0 : (p 0).2=u) (hl : (p 0).1=next (p (k-1)).1)
    (hi : i<k) (hu : (p i).2=u) :
    ∃ j, j≤k ∧ i<j ∧ (p j).1≠(p i).1 := by
  by_cases hz : i=0
  · subst i
    have ne : (p (k-1)).1≠(p 0).1 := by
      rw [hl]
      exact (next_ne ht _).symm
    have hk : 0<k-1 := by
      apply Classical.byContradiction
      intro hn
      have eq : k-1=0 := by omega
      exact ne (congrArg Prod.fst (congrArg p eq))
    exact ⟨k-1,by omega,hk,ne⟩
  have ne : (p 0).1≠(p i).1 := by
    intro eq
    exact h.inj 0 i (by omega) hi (Prod.ext eq (h0.trans hu.symm))
  rw [h.closed] at ne
  exact ⟨k,by omega,hi,ne⟩

def advance {t : Nat} (i : Fin t) : Nat → Fin t
  | 0 => i
  | r+1 => advance (next i) r

theorem advance_next {t : Nat} (i : Fin t) (r : Nat) :
    advance (next i) r=next (advance i r) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => exact ih (next i)

theorem next_val {t : Nat} (i : Fin t) : (next i).val=(i.val+1)%t := by
  have hi := i.isLt
  unfold next
  split
  · symm; exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val+1=t by omega,Nat.mod_self]

theorem advance_val {t : Nat} (i : Fin t) (r : Nat) :
    (advance i r).val=(i.val+r)%t := by
  induction r with
  | zero => simp [advance,Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [show advance i (r+1)=advance (next i) r from rfl,advance_next,next_val,ih]
    rw [Nat.add_mod ((i.val+r)%t) 1 t,Nat.mod_mod,←Nat.add_mod (i.val+r) 1 t]
    rfl

theorem advance_period {t : Nat} (i : Fin t) : advance i t=i := by
  apply Fin.ext
  rw [advance_val,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt i.isLt]

theorem no_short_return {t : Nat} (i : Fin t) {r : Nat}
    (hpos : 0<r) (hsmall : r<t) : advance i r≠i := by
  intro eq
  have h := congrArg Fin.val eq
  rw [advance_val] at h
  by_cases hs : i.val+r<t
  · rw [Nat.mod_eq_of_lt hs] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by have := i.isLt; omega)] at h
    omega


def predIndex (i k : Nat) := if i=0 then k-1 else i-1

theorem first_block {p : Nat → R t m} {k i : Nat}
    (hk : 3≤k) (ht : 2≤t) (hne : u≠v)
    (h : RCycle H u v p k) (h0 : (p 0).2=u)
    (hl : (p 0).1=next (p (k-1)).1)
    (hi : i<k) (hu : (p i).2=u)
    (hp : (p (predIndex i k)).2=v)
    (he : (p i).1=next (p (predIndex i k)).1) :
    ∃ j, i<j ∧ j≤k ∧ rootLen H u v (j-i) ∧
      (p j).2=u ∧ (p j).1=next (p i).1 ∧
      (p (j-1)).2=v ∧ (p j).1=next (p (j-1)).1 := by
  obtain ⟨j,hjk,hj,hmin⟩ := leastIndex (fun j => i<j ∧ (p j).1≠(p i).1) k
    (last_exists h ht h0 hl hi hu)
  have same (l : Nat) (lo : i≤l) (up : l<j) : (p l).1=(p i).1 := by
    by_cases hz : l=i
    · rw [hz]
    apply Classical.byContradiction
    intro hn
    exact hmin l up ⟨by omega,hn⟩
  have s₀ := same (j-1) (by have := hj.1; omega) (by have := hj.1; omega)
  have e : edge H u v (p (j-1)) (p j) := by
    have ee := h.adj (j-1) (by have := hj.1; omega)
    rwa [show j-1+1=j by have := hj.1; omega] at ee
  have crossne : (p (j-1)).1≠(p j).1 := by rw [s₀]; exact hj.2.symm
  have forward : (p (j-1)).2=v ∧ (p j).2=u ∧ (p j).1=next (p (j-1)).1 := by
    rcases cross e crossne with fw|bw
    · exact fw
    · have eqv : p i=p (j-1) := Prod.ext s₀.symm (hu.trans bw.1.symm)
      have eqj : j=i+1 := by
        apply Classical.byContradiction
        intro hn
        exact h.inj i (j-1) (by have := hj.1;omega) (by have := hj.1;omega) eqv
      have hcopy : (p j).1=(p (predIndex i k)).1 := by
        rw [bw.2.2,s₀,he,prev_next]
      have eqp : p j=p (predIndex i k) := Prod.ext hcopy (bw.2.1.trans hp.symm)
      by_cases hz : i=0
      · have ee : predIndex i k=k-1 := by simp [predIndex,hz]
        rw [ee,show j=1 by omega] at eqp
        exact False.elim (h.inj 1 (k-1) (by omega) (by omega) eqp)
      · have ee : predIndex i k=i-1 := by simp [predIndex,hz]
        rw [ee] at eqp
        by_cases endj : j=k
        · rw [endj,←h.closed] at eqp
          exact False.elim (h.inj 0 (i-1) (by omega) (by omega) eqp)
        exact False.elim (h.inj (i-1) j (by omega) (by omega) eqp.symm)
  let q := fun a => (p (i+a)).2
  have root : rootLen H u v (j-i) := by
    refine ⟨by have := hj.1;omega,q,?_,?_,⟨?_,?_⟩,?_⟩
    · simpa [q] using hu
    · change (p (i+(j-i-1))).2=v
      rw [show i+(j-i-1)=j-1 by have := hj.1;omega]
      exact forward.1
    · intro a ha
      change H.E (p (i+a)).2 (p (i+(a+1))).2
      rw [←Nat.add_assoc]
      exact (h.adj _ (by omega)).1
    · intro a b ab hb eq
      change (p (i+a)).2=(p (i+b)).2 at eq
      have eq' : p (i+a)=p (i+b) :=
        Prod.ext ((same _ (by omega) (by omega)).trans (same _ (by omega) (by omega)).symm) eq
      exact h.inj _ _ (by omega) (by omega) eq'
    · intro a ha
      change ¬ ((p (i+a)).2=u ∧ (p (i+(a+1))).2=v) ∧
        ¬ ((p (i+a)).2=v ∧ (p (i+(a+1))).2=u)
      rw [←Nat.add_assoc]
      exact edge_same ht hne (h.adj _ (by omega))
        ((same _ (by omega) (by omega)).trans (same _ (by omega) (by omega)).symm)
  exact ⟨j,hj.1,hjk,root,forward.2.1,by rw [forward.2.2,s₀],forward.1,forward.2.2⟩

theorem blocks {p : Nat → R t m} {k : Nat}
    (hk : 3≤k) (ht : 2≤t) (hne : u≠v)
    (h : RCycle H u v p k) (h0 : (p 0).2=u)
    (hl : (p 0).1=next (p (k-1)).1)
    (i : Nat) (hi : i<k) (hu : (p i).2=u)
    (hp : (p (predIndex i k)).2=v)
    (he : (p i).1=next (p (predIndex i k)).1) :
    ∃ lens : List Nat, lens.sum=k-i ∧ (∀ a ∈ lens, rootLen H u v a) ∧
      advance (p i).1 lens.length=(p 0).1 ∧
      ∀ r, r<lens.length → ∃ x, i+r≤x ∧ x<k ∧
        (p x).1=advance (p i).1 r ∧ (p x).2=u := by
  obtain ⟨j,hij,hjk,hr,hju,hjc,hjv,hjp⟩ := first_block hk ht hne h h0 hl hi hu hp he
  by_cases endj : j=k
  · refine ⟨[j-i],by simp [endj],?_,?_ ,?_⟩
    · intro a ha
      have eq : a=j-i := by simpa using ha
      rwa [eq]
    · rw [show ([j-i] : List Nat).length=1 by rfl]
      change next (p i).1=(p 0).1
      rw [←hjc,endj,←h.closed]
    · intro r hr'
      have eq : r=0 := by simp at hr'; omega
      subst r
      exact ⟨i,by omega,hi,rfl,hu⟩
  have hjk' : j<k := by omega
  have hpred : predIndex j k=j-1 := by simp [predIndex,show j≠0 by omega]
  obtain ⟨lens,hs,hroot,hlens,hidx⟩ :=
    blocks hk ht hne h h0 hl j hjk' hju (by rwa [hpred]) (by rwa [hpred])
  refine ⟨(j-i)::lens,?_,?_,?_,?_⟩
  · simp only [List.sum_cons,hs]; omega
  · intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact hr
    exact hroot a ha
  · change advance (next (p i).1) lens.length=(p 0).1
    rwa [←hjc]
  · intro r hlt
    cases r with
    | zero => exact ⟨i,by omega,hi,rfl,hu⟩
    | succ r =>
      obtain ⟨x,hx,hxk,hxc,hxu⟩ := hidx r (by simpa using hlt)
      refine ⟨x,by omega,hxk,?_,hxu⟩
      change (p x).1=advance (next (p i).1) r
      rwa [←hjc]
termination_by k-i
decreasing_by omega

theorem exact_cross_sum {p : Nat → R t m} {k : Nat}
    (hk : 3≤k) (ht : 2≤t) (hne : u≠v) (h : RCycle H u v p k)
    (hc : ∃ i, i<k ∧ (p i).1≠(p (i+1)).1) :
    ∃ lens : List Nat, lens.length=t ∧ lens.sum=k ∧
      ∀ a ∈ lens, rootLen H u v a := by
  obtain ⟨q,hq,h0,hv,hl⟩ := orient hk h hne hc
  have hpred : predIndex 0 k=k-1 := by simp [predIndex]
  obtain ⟨lens,hs,hroot,hlens,hidx⟩ :=
    blocks hk ht hne hq h0 hl 0 (by omega) h0 (by rwa [hpred]) (by rwa [hpred])
  have hpos : 0<lens.length := by
    cases lens with
    | nil => simp at hs; omega
    | cons => simp
  have ge : t≤lens.length := by
    apply Classical.byContradiction
    intro hn
    exact no_short_return (q 0).1 hpos (by omega) hlens
  have le : lens.length≤t := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨x,hx,hxk,hxc,hxu⟩ := hidx t (by omega)
    rw [advance_period] at hxc
    exact hq.inj 0 x (by omega) hxk (Prod.ext hxc.symm (h0.trans hxu.symm))
  exact ⟨lens,by omega,by simpa using hs,hroot⟩

end Eight.Ring

#print axioms Eight.Ring.unpack_cycle
#print axioms Eight.Ring.orient
#print axioms Eight.Ring.first_block
#print axioms Eight.Ring.blocks
#print axioms Eight.Ring.exact_cross_sum
