import Geometry
set_option maxHeartbeats 0
namespace K21
variable {i j x y h : Nat} {F : List Nat}
theorem away {a b : Nat} (d : Disj a b) (t : b.testBit i = true) :
    a.testBit i = false := by
  have := not_both_of_disj d i
  simp [t] at this
  exact this

theorem few (vh : Valid h) (ph : pc h = 3) (hi : i < 21) (hi' : h.testBit i = true)
    {a : Nat} (t : a.testBit i = false) : pc (a &&& h) ≤ 2 := by
  obtain ⟨b,_,db,e⟩ := splitBit vh hi hi'
  rw [e,pc_or_of_disj db,bitpc hi] at ph
  rw [e,Nat.and_or_distrib_left,dp.mpr t,Nat.or_zero]
  have := pc_and_le a b
  omega

theorem force (hi : i < 21) (_hj : j < 21) (vh : Valid h) (ph : pc h = 3)
    (heavy : h.testBit i = true)
    (rule : ∀ z, Valid z → z.testBit i = false → z.testBit j = false → W h z = 5 → z ∈ F)
    (no : No5 F) (vx : Valid x) (vy : Valid y) (hx : x ∈ F) (hy : y ∈ F)
    (tx : x.testBit j = true) (ty : y.testBit i = true) (xy : Disj x y)
    (wt : W h x + W h y = 9) : False := by
  obtain ⟨a,va,da,wa⟩ := rest h vh ph (vor vx vy)
  rw [Wadd h xy] at wa
  obtain ⟨ax,ay⟩ := dor da
  have ac := few vh ph hi heavy (away ay ty)
  obtain ⟨b,r,vb,vr,br,ar,wb⟩ := pick h va 5 (by omega)
  rw [ar,Wadd h br] at wa
  rw [ar] at ax ay
  obtain ⟨xb,xr⟩ := dor (ds ax)
  obtain ⟨yb,yr⟩ := dor (ds ay)
  have rc := few vh ph hi heavy (away (ds yr) ty)
  obtain ⟨c,d,vc,vd,cd,er,wc⟩ := pick h vr 5 (by omega)
  rw [er,Wadd h cd] at wa
  rw [er] at xr yr br
  obtain ⟨xc,xd⟩ := dor xr
  obtain ⟨yc,yd⟩ := dor yr
  obtain ⟨bc,bd⟩ := dor br
  have wd : W h d = 5 := by omega
  have hb := rule b vb (away (ds yb) ty) (away (ds xb) tx) wb
  have hc := rule c vc (away (ds yc) ty) (away (ds xc) tx) wc
  have hd := rule d vd (away (ds yd) ty) (away (ds xd) tx) wd
  have nx : x ≠ 0 := by intro e; simp [e] at tx
  have ny : y ≠ 0 := by intro e; simp [e] at ty
  have nb : b ≠ 0 := by intro e; simp [e,Wzero] at wb
  have nc : c ≠ 0 := by intro e; simp [e,Wzero] at wc
  exact no x y b c d hx hy hb hc hd xy xb xc xd yb yc yd bc bd cd
    (ne_of_disj xy nx) (ne_of_disj xb nx) (ne_of_disj xc nx) (ne_of_disj xd nx)
    (ne_of_disj yb ny) (ne_of_disj yc ny) (ne_of_disj yd ny)
    (ne_of_disj bc nb) (ne_of_disj bd nb) (ne_of_disj cd nc)

theorem flip_bit (ne : i ≠ j) (a : x.testBit i = false) (b : x.testBit j = true) :
    swap i j x = (x ^^^ 2^j) ||| 2^i := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases e : i = k
  · subst k; simp [testBit_swap_i ne,Nat.testBit_or,a]
  by_cases f : j = k
  · subst k; simp [testBit_swap_j ne,Nat.testBit_or,Nat.testBit_xor,b,ne]
  rw [testBit_swap_of_ne e f]
  simp [Nat.testBit_or,Nat.testBit_xor,e,f]

theorem flip_or (ne : i ≠ j) (a : x.testBit i = false) (b : x.testBit j = false) :
    swap i j (x ||| 2^i) = x ||| 2^j := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases e : i = k
  · subst k; simp [testBit_swap_i ne,Nat.testBit_or,a,Ne.symm ne]
  by_cases f : j = k
  · subst k; simp [testBit_swap_j ne,Nat.testBit_or,b,ne]
  rw [testBit_swap_of_ne e f]
  simp [Nat.testBit_or,e,f]

theorem flipW (ne : i ≠ j) (_hi : i < 21) (hj : j < 21)
    (vx : Valid x) (a : x.testBit i = false) (b : x.testBit j = true) (h : Nat) :
    W h (swap i j x) + W h (2^j) = W h x + W h (2^i) := by
  obtain ⟨r,_,d,e⟩ := splitBit vx hj b
  have ri : r.testBit i = false := by
    rw [e,Nat.testBit_or] at a; simpa [Ne.symm ne] using a
  have sw := flip_or (Ne.symm ne) (dp.mp d) ri
  have eq : swap i j x = r ||| 2^i := by
    rw [e,swap,Nat.xor_comm (2^i)]; exact sw
  rw [eq,e,Wadd h d,Wadd h (dp.mpr ri)]; omega

theorem still (_ne : i ≠ j) (a : x.testBit j = false) :
    comp i j F x = x := by
  simp [comp,mov,a]

theorem incoming (ne : i ≠ j) (m : x ∈ F.map (comp i j F)) :
    x ∈ F ∨ (x.testBit i = true ∧ x.testBit j = false ∧ swap i j x ∈ F) := by
  obtain ⟨a,ha,e⟩ := List.mem_map.mp m
  subst x
  cases u : mov i j F a with
  | false => rw [comp_of_not_mov u]; exact Or.inl ha
  | true =>
    obtain ⟨b,c,_⟩ := mov_spec.mp u
    rw [comp_of_mov u,testBit_swap_i ne,testBit_swap_j ne,swap_swap,b,c]
    exact Or.inr ⟨rfl,rfl,ha⟩

theorem no_low (_ne : i ≠ j) (m : mov i j F x = true) :
    x ∉ F.map (comp i j F) := by
  obtain ⟨b,a,n⟩ := mov_spec.mp m
  intro hm
  obtain ⟨z,hz,e⟩ := List.mem_map.mp hm
  cases u : mov i j F z with
  | false =>
    rw [comp_of_not_mov u] at e
    subst z; simp [m] at u
  | true =>
    rw [comp_of_mov u] at e
    rw [← e,swap_swap] at n
    exact n hz

theorem sync (ne : i ≠ j) (hi : i < 21) (hj : j < 21)
    (vh : Valid h) (ph : pc h = 3) (heavy : h.testBit i = true) (light : h.testBit j = false)
    (shape : ∀ z, Valid z → (z ∈ F.map (comp i j F) ↔ 5 ≤ W h z))
    (no : No5 F) (vx : Valid x) (hx : x ∈ F) (tx : x.testBit j = true)
    (wx : W h x = 4) (vy : Valid y) (hy : y ∈ F) (ty : y.testBit i = true)
    (wy : W h y = 5) (tj : y.testBit j = false) : False := by
  have rule : ∀ z, Valid z → z.testBit i = false → z.testBit j = false → W h z = 5 → z ∈ F := by
    intro z vz zi _ wz
    exact (incoming ne ((shape z vz).mpr (by omega))).resolve_right fun a => by simp [zi] at a
  obtain ⟨a,va,da,wa⟩ := rest h vh ph (vor vx vy)
  have ub := Wunion h x y
  have small := pc_and_le a h
  obtain ⟨b,c,vb,_,_,ab,wb⟩ := pick h va 3 (by omega)
  rw [ab] at da
  obtain ⟨bx,byy⟩ := dor (ds (dor (ds da)).1)
  have xb := ds bx
  have yb := ds byy
  have bi := away (ds yb) ty
  have bj := away (ds xb) tx
  have wi : W h (b ||| 2^i) = 5 := by rw [Wadd h (dp.mpr bi),wb,Wbit h hi]; simp [heavy]
  have wj : W h (b ||| 2^j) = 4 := by rw [Wadd h (dp.mpr bj),wb,Wbit h hj]; simp [light]
  have vi := vor vb (vbit hi)
  have vj := vor vb (vbit hj)
  rcases incoming ne ((shape _ vi).mpr (by omega)) with he|he
  · have xi : x.testBit i = false := by
      by_cases tt : x.testBit i = true
      · have mm : comp i j F x = x := by simp [comp,mov,tt]
        have := (shape x vx).mp (List.mem_map.mpr ⟨x,hx,mm⟩)
        omega
      · simpa using tt
    exact force hi hj vh ph heavy rule no vx vi hx he tx (by simp [Nat.testBit_or])
      (ds (disj_or_left (ds xb) (ds (dp.mpr xi)))) (by omega)
  · rw [flip_or ne bi bj] at he
    exact force hi hj vh ph heavy rule no vj vy he.2.2 hy (by simp [Nat.testBit_or]) ty
        (disj_or_left (ds yb) (ds (dp.mpr tj))) (by omega)

theorem unshift (ij : i < j) (hj : j < 21) (no : No5 F) (vx : Valid x) (hx : x ∈ F)
    (mx : mov i j F x = true) (copy : Copy (F.map (comp i j F))) : Copy F := by
  obtain ⟨h,vh,ph,shape⟩ := copy
  have hi := Nat.lt_trans ij hj
  have ne := Nat.ne_of_lt ij
  obtain ⟨xj,xi,_⟩ := mov_spec.mp mx
  have lo : ¬ 5 ≤ W h x := fun a => no_low ne mx ((shape x vx).mpr a)
  have up := (shape _ (swap_lt hi hj vx)).mp (List.mem_map.mpr ⟨x,hx,comp_of_mov mx⟩)
  have eq := flipW ne hi hj vx xi xj h
  rw [Wbit h hi,Wbit h hj] at eq
  have vals : h.testBit i = true ∧ h.testBit j = false ∧ W h x = 4 := by
    cases a : h.testBit i <;> cases b : h.testBit j <;> simp [a,b] at eq <;> first | omega | exact ⟨rfl,rfl,by omega⟩
  obtain ⟨a,b,wx⟩ := vals
  have pair : ∀ z, Valid z → z.testBit i = false → z.testBit j = true →
      (z ∈ F ↔ 5 ≤ W h (swap i j z)) ∧ (swap i j z ∈ F ↔ 5 ≤ W h z) := by
    intro z vz zi zj
    have vs := swap_lt hi hj vz
    have si : (swap i j z).testBit i = true := by rw [testBit_swap_i ne,zi]; rfl
    have sj : (swap i j z).testBit j = false := by rw [testBit_swap_j ne,zj]; rfl
    have flip := flipW ne hi hj vz zi zj h
    rw [Wbit h hi,Wbit h hj] at flip
    simp [a,b] at flip
    have below : 5 ≤ W h z → z ∈ F ∧ swap i j z ∈ F := by
      intro w
      have m := (shape z vz).mpr w
      have hz := (incoming ne m).resolve_right (fun t => by simp [zi] at t)
      refine ⟨hz,Classical.byContradiction fun hn => ?_⟩
      exact no_low ne (mov_spec.mpr ⟨zj,zi,hn⟩) m
    have above : swap i j z ∈ F → 5 ≤ W h z := by
      intro hz
      have wu := (shape _ vs).mp (List.mem_map.mpr ⟨_,hz,still ne sj⟩)
      have nw := sync ne hi hj vh ph a b shape no vx hx xj wx vs hz si
      by_cases e : W h (swap i j z) = 5
      · exact (nw e sj).elim
      · omega
    refine ⟨⟨?_,?_⟩,⟨above,fun w => (below w).2⟩⟩
    · intro hz
      by_cases hs : swap i j z ∈ F
      · have := above hs; omega
      · exact (shape _ vs).mp (List.mem_map.mpr ⟨z,hz,comp_of_mov (mov_spec.mpr ⟨zj,zi,hs⟩)⟩)
    · intro w
      rcases incoming ne ((shape _ vs).mpr w) with mem|mem
      · exact (below (above mem)).1
      · simpa only [swap_swap] using mem.2.2
  have fs (z : Nat) : W z (swap i j h) + W z (2^i) = W z h + W z (2^j) := by
    have := flipW (Ne.symm ne) hj hi vh b a z
    rwa [swap,Nat.xor_comm (2^j),← swap] at this
  have ps : pc (swap i j h) = 3 := by
    have := fs 0
    simp only [W,Nat.and_zero,ph,bitpc hi,bitpc hj] at this
    omega
  refine ⟨_,swap_lt hi hj vh,ps,?_⟩
  intro z vz
  have balance : W (swap i j h) z + W z (2^i) = W h z + W z (2^j) := by
    have := fs z
    have := Wsym (swap i j h) z
    have := Wsym h z
    omega
  rw [Wbit z hi,Wbit z hj] at balance
  by_cases same : z.testBit i = z.testBit j
  · rw [same] at balance
    have equal : W (swap i j h) z = W h z := by omega
    rw [equal,← shape z vz]
    constructor
    · intro hz
      have mm : comp i j F z = z := by cases t : z.testBit j <;> simp [comp,mov,same,t]
      exact List.mem_map.mpr ⟨z,hz,mm⟩
    · intro hz
      exact (incoming ne hz).resolve_right (fun t => by have e := t.1; rw [same,t.2.1] at e; contradiction)
  · have unequal : (z.testBit i = false ∧ z.testBit j = true) ∨
        (z.testBit i = true ∧ z.testBit j = false) := by
      cases u : z.testBit i <;> cases v : z.testBit j <;> simp_all only [Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,or_true,true_or,and_self]
    rcases unequal with ⟨u,v⟩|⟨u,v⟩
    · have w := flipW ne hi hj vz u v h
      rw [Wbit h hi,Wbit h hj] at w
      simp [a,b] at w
      simp [u,v] at balance
      rw [(pair z vz u v).1]; omega
    · have si : (swap i j z).testBit i = false := by rw [testBit_swap_i ne,u]; rfl
      have sj : (swap i j z).testBit j = true := by rw [testBit_swap_j ne,v]; rfl
      have w := flipW ne hi hj (swap_lt hi hj vz) si sj h
      rw [swap_swap,Wbit h hi,Wbit h hj] at w
      simp [a,b] at w
      simp [u,v] at balance
      have m := (pair _ (swap_lt hi hj vz) si sj).2
      rw [swap_swap] at m
      rw [m]; omega
end K21
