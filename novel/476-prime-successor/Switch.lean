import PathCut

namespace PrimeRota.Trade
open Equiv Finset ThreeMarks Latin
open scoped Classical
variable {I : Type} [Fintype I]

structure Box (I : Type) where
  a : I
  b : I
  i : I
  j : I
  x : I
  y : I
  z : I
  ab : a ≠ b
  ij : i ≠ j
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

namespace Box

variable (m : Box I)

def rect (L : Latin I) (q r s t : I) : Prop :=
  L.row m.a m.i = q ∧ L.row m.a m.j = r ∧ L.row m.b m.i = s ∧ L.row m.b m.j = t

def one (L : Latin I) := m.rect L m.x m.y m.y m.x
def two (L : Latin I) := m.rect L m.x m.y m.y m.z
def three (L : Latin I) := m.rect L m.y m.x m.z m.y

def live (L : Latin I) := m.one L ∨ m.two L ∨ m.three L

def inside (r c : I) := (r = m.a ∨ r = m.b) ∧ (c = m.i ∨ c = m.j)

def edges (L : Latin I) (r c : I) :=
  ¬ m.inside r c ∧ (L.row r c = m.x ∨ L.row r c = m.z)

abbrev Mask (I : Type) := I ⊕ I → Prop

def boundary (t : Mask I) : Prop :=
  ¬ t (.inl m.a) ∧
  ((t (.inl m.b) ∧ ¬ t (.inr m.i) ∧ t (.inr m.j)) ∨
   (t (.inl m.b) ∧ t (.inr m.i) ∧ ¬ t (.inr m.j)) ∨
   (¬ t (.inl m.b) ∧ t (.inr m.i) ∧ t (.inr m.j)))

def legal (L : Latin I) (t : Mask I) : Prop :=
  m.boundary t ∧ ∀ r c, m.edges L r c → (t (.inl r) ↔ t (.inr c))

noncomputable def pick (L : Latin I) : Mask I := Classical.epsilon (m.legal L)

def loc (L : Latin I) (s : I) : Perm I where
  toFun r := (L.row r).symm s
  invFun c := (L.col c).symm s
  left_inv r := by rw [Equiv.symm_apply_eq,← L.agree,Equiv.apply_symm_apply]
  right_inv c := by rw [Equiv.symm_apply_eq,L.agree,Equiv.apply_symm_apply]

omit [Fintype I] in
lemma loc_eq (L : Latin I) (s r c : I) : loc L s r = c ↔ L.row r c = s := by
  change (L.row r).symm s = c ↔ _
  rw [Equiv.symm_apply_eq,eq_comm]

def arrow (L : Latin I) : Perm (I ⊕ I) :=
  (Equiv.sumCongr (loc L m.x) (loc L m.z).symm).trans (Equiv.sumComm _ _)

omit [Fintype I] in
lemma left_arrow (L : Latin I) (r c : I) (h : L.row r c = m.x) :
    m.arrow L (.inl r) = .inr c := by
  change Sum.inr (loc L m.x r) = _
  rw [(loc_eq _ _ _ _).mpr h]

omit [Fintype I] in
lemma right_arrow (L : Latin I) (r c : I) (h : L.row r c = m.z) :
    m.arrow L (.inr c) = .inl r := by
  change Sum.inl ((loc L m.z).symm c) = _
  rw [(loc L m.z).symm_apply_eq.mpr ((loc_eq _ _ _ _).mpr h).symm]

lemma picked (L : Latin I) (h : m.live L) : m.legal L (m.pick L) := by
  apply Classical.epsilon_spec
  have cut (v : I ⊕ I) (diff : Sum.inl m.a ≠ v)
      (ending : (v = .inl m.b ∧ m.arrow L (.inl m.a) = .inr m.i ∧ m.arrow L v = .inr m.j) ∨
        (v = .inr m.j ∧ m.arrow L (.inl m.a) = .inr m.i ∧ m.arrow L v = .inl m.b) ∨
        (v = .inr m.i ∧ m.arrow L (.inl m.a) = .inr m.j ∧ m.arrow L v = .inl m.b)) :
      ∃ t, m.legal L t := by
    obtain ⟨t,ta,ends,stable⟩ := pathCut (m.arrow L) _ _ diff
    have bd : m.boundary t := by
      unfold boundary
      rcases ending with ⟨ev,e,f⟩|⟨ev,e,f⟩|⟨ev,e,f⟩ <;> rw [e,f,ev] at ends <;> grind
    have block (r c : I) (bad : ¬ m.inside r c) (w : I ⊕ I)
        (hw : (w = .inl r ∧ m.arrow L w = .inr c) ∨
          (w = .inr c ∧ m.arrow L w = .inl r)) : w ≠ .inl m.a ∧ w ≠ v := by
      unfold inside at bad
      grind
    refine ⟨t,bd,?_⟩
    rintro r c ⟨bad,e|e⟩
    · have hr := m.left_arrow L r c e
      have u := block r c bad (.inl r) (.inl ⟨rfl,hr⟩)
      simpa only [hr] using stable _ u.1 u.2
    have hc := m.right_arrow L r c e
    have u := block r c bad (.inr c) (.inr ⟨rfl,hc⟩)
    simpa only [hc] using (stable _ u.1 u.2).symm
  rcases h with ⟨e,_,_,f⟩|⟨e,_,_,f⟩|⟨_,e,f,_⟩
  · exact cut (.inl m.b) (by simp [m.ab]) (.inl ⟨rfl,m.left_arrow L _ _ e,m.left_arrow L _ _ f⟩)
  · exact cut (.inr m.j) (by simp) (.inr (.inl ⟨rfl,m.left_arrow L _ _ e,m.right_arrow L _ _ f⟩))
  exact cut (.inr m.i) (by simp) (.inr (.inr ⟨rfl,m.left_arrow L _ _ e,m.right_arrow L _ _ f⟩))

noncomputable def bit (P : Prop) : ℤ := if P then 1 else 0

noncomputable def balance (t : Mask I) : ℤ :=
  (∑ r : I, bit (t (.inl r))) - ∑ c : I, bit (t (.inr c))

noncomputable def charge (L : Latin I) (t : Mask I) (s r c : I) : ℤ :=
  if L.row r c = s then bit (t (.inl r)) - bit (t (.inr c)) else 0

lemma flux (L : Latin I) (t : Mask I) (ht : m.legal L t) (s : I) (hs : s = m.x ∨ s = m.z) :
    balance t = charge L t s m.a m.i + charge L t s m.a m.j +
      (charge L t s m.b m.i + charge L t s m.b m.j) := by
  have aux (r : I) :
      bit (t (.inl r)) - bit (t (.inr (loc L s r))) =
        (if r = m.a then charge L t s m.a m.i + charge L t s m.a m.j else 0) +
        (if r = m.b then charge L t s m.b m.i + charge L t s m.b m.j else 0) := by
    let c := loc L s r
    have val := (loc_eq L s r c).mp rfl
    have e (u : I) : charge L t s r u =
        if c = u then bit (t (.inl r)) - bit (t (.inr u)) else 0 := by
      unfold charge c
      rw [loc_eq]
    change bit (t (.inl r)) - bit (t (.inr c)) = _
    by_cases cr : m.inside r c
    · rcases cr with ⟨rfl|rfl,hc|hc⟩ <;>
        simp [e,hc,m.ab,m.ab.symm,m.ij,m.ij.symm]
    have eq := ht.2 r c ⟨cr,by rw [val]; exact hs⟩
    rw [propext eq,sub_self]
    unfold inside at cr
    by_cases ra : r = m.a
    · subst r
      simp [e,m.ab,show c ≠ m.i by grind,show c ≠ m.j by grind]
    by_cases rb : r = m.b
    · subst r
      simp [e,m.ab.symm,show c ≠ m.i by grind,show c ≠ m.j by grind]
    simp [ra,rb]
  unfold balance
  rw [← Equiv.sum_comp (loc L s) (fun c => bit (t (.inr c))),← sum_sub_distrib]
  simp only [aux,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

variable [DecidableEq I]

noncomputable def twist (u v : I) (P : Prop) : Perm I :=
  if P then swap u v else 1

noncomputable def line (x z a b i j : I) (C : I → Prop) (flip : Prop)
    (R : Board I) (r : I) : Perm I :=
  twist x z (C r) * R r * twist i j (flip ∧ (r = a ∨ r = b))

noncomputable def rows (L : Latin I) (t : Mask I) : Board I :=
  line m.x m.z m.a m.b m.i m.j (fun r => t (.inl r)) (t (.inr m.i)) L.row

noncomputable def cols (L : Latin I) (t : Mask I) : Board I :=
  line m.x m.z m.i m.j m.a m.b (fun c => t (.inr c)) (t (.inr m.i)) L.col

def shape (R : Board I) (q r s t : I) : Prop :=
  R m.a m.i = q ∧ R m.a m.j = r ∧ R m.b m.i = s ∧ R m.b m.j = t

def transposes (R C : Board I) : Prop :=
  R m.a m.i = C m.i m.a ∧ R m.a m.j = C m.j m.a ∧
  R m.b m.i = C m.i m.b ∧ R m.b m.j = C m.j m.b

def exchange (L : Latin I) (R : Board I) (t : Mask I) : Prop :=
  (balance t = 0 ∧ m.one L ∧
    (m.shape R m.x m.y m.y m.z ∨ m.shape R m.y m.x m.z m.y)) ∨
  (balance t = 0 ∧ (m.two L ∨ m.three L) ∧ m.shape R m.x m.y m.y m.x) ∨
  (balance t = -1 ∧ (m.two L ∨ m.three L) ∧
    (m.shape R m.x m.y m.y m.z ∨ m.shape R m.y m.x m.z m.y))

set_option maxHeartbeats 3500000 in
lemma table (L : Latin I) (t : Mask I) (hl : m.live L) (ht : m.legal L t) :
    m.transposes (m.rows L t) (m.cols L t) ∧ m.exchange L (m.rows L t) t := by
  have hx := m.flux L t ht m.x (.inl rfl)
  have hz := m.flux L t ht m.z (.inr rfl)
  have sy : swap m.x m.z m.y = m.y := swap_apply_of_ne_of_ne m.xy.symm m.yz
  obtain ⟨ta,bd⟩ := ht.1
  rcases hl with ⟨e,f,g,h⟩|⟨e,f,g,h⟩|⟨e,f,g,h⟩ <;>
    rcases bd with ⟨tb,ti,tj⟩|⟨tb,ti,tj⟩|⟨tb,ti,tj⟩ <;>
    simp [charge,bit,e,f,g,h,ta,tb,ti,tj,m.xy.symm,m.xz,m.xz.symm,m.yz] at hx hz <;>
    first
    | omega
    | simp [exchange,transposes,shape,one,two,three,rect,rows,cols,line,twist,
        ta,tb,ti,tj,Perm.mul_apply,← L.agree,e,f,g,h,sy,hx,m.xy,m.xy.symm,m.xz,m.xz.symm]

omit [Fintype I] in
lemma away (L : Latin I) (t : Mask I) (r c : I) (out : ¬ m.inside r c) :
    m.rows L t r c = twist m.x m.z (t (.inl r)) (L.row r c) ∧
    m.cols L t c r = twist m.x m.z (t (.inr c)) (L.row r c) := by
  have aux (x y u : I) (P : Prop) (h : P → u ≠ x ∧ u ≠ y) : twist x y P u = u := by
    by_cases e : P
    · rw [twist,ite_eq_left e,swap_apply_of_ne_of_ne (h e).1 (h e).2]
    rw [twist,ite_eq_right e,Perm.one_apply]
  unfold inside at out
  simp only [rows,cols,line,Perm.mul_apply,← L.agree]
  rw [aux m.i m.j c _ (by grind),aux m.a m.b r _ (by grind)]
  exact ⟨rfl,rfl⟩

noncomputable def switch (L : Latin I) (t : Mask I) (hl : m.live L) (ht : m.legal L t) :
    Latin I where
  row := m.rows L t
  col := m.cols L t
  agree := by
    intro r c
    by_cases here : m.inside r c
    · obtain ⟨e,f,g,h⟩ := (m.table L t hl ht).1
      rcases here with ⟨rfl|rfl,rfl|rfl⟩ <;> assumption
    obtain ⟨u,v⟩ := m.away L t r c here
    rw [u,v]
    by_cases edge : L.row r c = m.x ∨ L.row r c = m.z
    · rw [propext (ht.2 _ _ ⟨here,edge⟩)]
    rw [not_or] at edge
    simp only [twist]
    split_ifs <;> simp [swap_apply_of_ne_of_ne edge.1 edge.2]

lemma same_pick (L : Latin I) (t : Mask I) (hl : m.live L) (ht : m.legal L t) :
    m.pick (m.switch L t hl ht) = m.pick L := by
  have same : m.edges (m.switch L t hl ht) = m.edges L := by
    funext r c
    unfold edges
    by_cases out : m.inside r c
    · simp [out]
    change (¬ m.inside r c ∧ (m.rows L t r c = m.x ∨ m.rows L t r c = m.z)) = _
    rw [(m.away L t r c out).1]
    by_cases e : t (.inl r)
    · simp [twist,e,swap_apply_eq_iff,or_comm]
    simp [twist,e]
  unfold pick
  have eq : m.legal (m.switch L t hl ht) = m.legal L := by
    funext u
    unfold legal
    rw [same]
  rw [eq]


omit [Fintype I] in
lemma line_twice (x z a b i j : I) (C : I → Prop) (flip : Prop)
    (R : Board I) : line x z a b i j C flip (line x z a b i j C flip R) = R := by
  have sq (u v : I) (P : Prop) : twist u v P * twist u v P = 1 := by
    by_cases e : P <;> simp [twist,e]
  funext r
  unfold line
  rw [← mul_assoc,← mul_assoc,sq,one_mul,mul_assoc,sq,mul_one]

noncomputable def size (C : I → Prop) := (univ.filter C).card

omit [DecidableEq I] in
lemma count (C : I → Prop) : (∑ r, bit (C r)) = (size C : ℤ) := by
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,size]

lemma line_sign {x z a b i j : I} (xz : x ≠ z) (ab : a ≠ b) (ij : i ≠ j)
    (C : I → Prop) (flip : Prop) (R : Board I) :
    sg ℤ (line x z a b i j C flip R) = (-1:ℤ)^(size C) * sg ℤ R := by
  have signs (u v : I) (uv : u ≠ v) (P : I → Prop) :
      (∏ r, (Perm.sign (twist u v (P r)) : ℤ)) = (-1:ℤ)^(size P) := by
    have h (r : I) : (Perm.sign (twist u v (P r)) : ℤ) = if P r then -1 else 1 := by
      by_cases e : P r <;> simp [twist,e,Perm.sign_swap uv]
    simp only [h,← prod_filter,prod_const,size]
  have ends : (-1:ℤ)^(size (fun r => flip ∧ (r = a ∨ r = b))) = 1 := by
    by_cases h : flip
    · have eq : (univ.filter (fun r => flip ∧ (r = a ∨ r = b))) = {a,b} := by ext; simp [h]
      have two : (-1:ℤ)^({a,b} : Finset I).card = 1 := by simp [ab]
      exact (congrArg (fun U : Finset I => (-1:ℤ)^U.card) eq).trans two
    simp [size,h]
  simp only [line,sg,map_mul,Int.cast_id,Units.val_mul,prod_mul_distrib]
  rw [signs x z xz C,signs i j ij (fun r => flip ∧ (r = a ∨ r = b)),ends,mul_one]

lemma switched_score (L : Latin I) (t : Mask I) (hl : m.live L) (ht : m.legal L t) :
    let N := m.switch L t hl ht
    (balance t = 0 → N.score = L.score) ∧ (balance t = -1 → N.score = -L.score) := by
  let r := size (fun u => t (.inl u))
  let c := size (fun v => t (.inr v))
  have eq : balance t = (r:ℤ) - (c:ℤ) := by
    unfold balance
    rw [count (fun u => t (.inl u)),count (fun v => t (.inr v))]
  have sq : (-1:ℤ)^r * (-1:ℤ)^r = 1 := by rw [← mul_pow]; simp
  have key : (m.switch L t hl ht).score = ((-1:ℤ)^r * (-1:ℤ)^c) * L.score := by
    change sg ℤ (m.rows L t) * sg ℤ (m.cols L t) = _ * (sg ℤ L.row * sg ℤ L.col)
    unfold rows cols
    rw [line_sign m.xz m.ab m.ij,line_sign m.xz m.ij m.ab]
    exact mul_mul_mul_comm _ _ _ _
  dsimp only
  rw [key,eq]
  constructor
  · intro h
    rw [show c = r by omega,sq,one_mul]
  intro h
  rw [show c = r+1 by omega,pow_succ,← mul_assoc,sq,one_mul,neg_one_mul]

noncomputable def weight (L : Latin I) : ℤ :=
  (if m.one L then L.score else 0) - (if m.two L then L.score else 0) -
    (if m.three L then L.score else 0)

lemma weight_one (L : Latin I) (e : m.one L) : m.weight L = L.score := by
  have a : ¬ m.two L := fun h => m.xz (e.2.2.2.symm.trans h.2.2.2)
  have b : ¬ m.three L := fun h => m.xy (e.1.symm.trans h.1)
  simp [weight,e,a,b]

lemma weight_other (L : Latin I) (e : m.two L ∨ m.three L) : m.weight L = -L.score := by
  rcases e with e|e
  · have a : ¬ m.one L := fun h => m.xz (h.2.2.2.symm.trans e.2.2.2)
    have b : ¬ m.three L := fun h => m.xy (e.1.symm.trans h.1)
    simp [weight,e,a,b]
  have a : ¬ m.one L := fun h => m.xy (h.1.symm.trans e.1)
  have b : ¬ m.two L := fun h => m.xy (h.1.symm.trans e.1)
  simp [weight,e,a,b]

lemma traded (L : Latin I) (t : Mask I) (hl : m.live L) (ht : m.legal L t) :
    let N := m.switch L t hl ht
    m.live N ∧ m.weight N = -m.weight L := by
  let N := m.switch L t hl ht
  change m.live N ∧ m.weight N = -m.weight L
  obtain ⟨s,u⟩ := m.switched_score L t hl ht
  rcases (m.table L t hl ht).2 with ⟨e,h,k⟩|⟨e,h,k⟩|⟨e,h,k⟩
  · exact ⟨.inr k,by rw [m.weight_other N k,m.weight_one L h,s e]⟩
  · exact ⟨.inl k,by rw [m.weight_one N k,m.weight_other L h,s e,neg_neg]⟩
  exact ⟨.inr k,by rw [m.weight_other N k,m.weight_other L h,u e]⟩



lemma restore (L : Latin I) (hl : m.live L)
    (hl' : m.live (m.switch L (m.pick L) hl (m.picked L hl))) :
    let N := m.switch L (m.pick L) hl (m.picked L hl)
    m.switch N (m.pick N) hl' (m.picked N hl') = L := by
  let N := m.switch L (m.pick L) hl (m.picked L hl)
  apply Latin.byRow
  intro r c
  change m.rows N (m.pick N) r c = L.row r c
  have e : m.pick N = m.pick L := m.same_pick L (m.pick L) hl (m.picked L hl)
  rw [e]
  have eq : m.rows N (m.pick L) = L.row :=
    line_twice m.x m.z m.a m.b m.i m.j (fun u => m.pick L (.inl u)) (m.pick L (.inr m.i)) L.row
  rw [eq]

theorem cancellation : mass m.one = mass m.two + mass m.three := by
  let S := univ.filter m.live
  have closed (L : Latin I) (hl : m.live L) :=
    m.traded L (m.pick L) hl (m.picked L hl)
  let op : ∀ L ∈ S, Latin I :=
    fun L h => m.switch L (m.pick L) (mem_filter.mp h).2 (m.picked L (mem_filter.mp h).2)
  have inv (L) (h : L ∈ S) : m.weight (op L h) = - m.weight L :=
    (closed L (mem_filter.mp h).2).2
  have stay (L) (h : L ∈ S) : op L h ∈ S :=
    mem_filter.mpr ⟨mem_univ _,(closed L (mem_filter.mp h).2).1⟩
  have zero : ∑ L ∈ S, m.weight L = 0 := by
    refine sum_involution op ?_ ?_ stay ?_
    · intro L h
      rw [inv L h,add_neg_cancel]
    · intro L h nz fix
      have e := inv L h
      rw [fix] at e
      omega
    · intro L h
      exact m.restore L (mem_filter.mp h).2 (mem_filter.mp (stay L h)).2
  have total : ∑ L, m.weight L = 0 := by
    rw [← zero]
    apply Eq.symm
    refine sum_subset (filter_subset _ _) ?_
    intro L _ h
    have absent : ¬ m.live L := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    simp only [live,not_or] at absent
    simp [weight,absent.1,absent.2.1,absent.2.2]
  unfold weight at total
  rw [sum_sub_distrib,sum_sub_distrib] at total
  unfold mass
  omega

lemma flip_columns (he : Even (Fintype.card I)) :
    mass m.two = mass m.three := by
  apply mass_equiv he 1 (swap m.i m.j) 1
  intro L
  simp only [two,three,rect,move,Perm.one_apply,one_mul,Perm.mul_apply,
    swap_apply_left,swap_apply_right]
  tauto

end Box
end PrimeRota.Trade
