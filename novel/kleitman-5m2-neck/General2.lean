/- Generic inverse-shift theorem for the five-member problem on 5q+2 points.
   Mechanical copy of novel/kleitman-e26-5/General.lean (K21.General) with
   5q+1 -> 5q+2 and three marks -> two marks; every proof is unchanged. -/
import Base
set_option maxHeartbeats 0
namespace K22.General
open K21
variable {q : Nat}
def num (q : Nat) (m : Nat) : Nat :=
  ((List.range (5*q+2)).filter (fun k => Nat.testBit m k)).length

theorem pc_eq_sum (m : Nat) :
    num q m = ((List.range (5*q+2)).map
      (fun k => if Nat.testBit m k then 1 else 0)).sum := by
  unfold num
  have gen : ∀ l : List Nat,
      (l.filter (fun k => Nat.testBit m k)).length =
        (l.map (fun k => if Nat.testBit m k then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        by_cases ha : Nat.testBit m a = true
        · simp [List.filter, ha, ih]; omega
        · have ha' : Nat.testBit m a = false := by
            cases h : Nat.testBit m a with
            | true => exact absurd h ha
            | false => rfl
          simp [List.filter, ha', ih]
  exact gen (List.range (5*q+2))
theorem pc_and_le (q m n : Nat) : num q (m &&& n) ≤ num q n := by
  unfold num
  apply List.Nodup.length_le_of_subset
    (nodup_filter_of_nodup List.nodup_range)
  intro k hk
  simp only [List.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rw [Nat.testBit_and] at hk
  simp only [Bool.and_eq_true] at hk
  exact hk.2.2

theorem pc_or_of_disj {a b : Nat} (h : Disj a b) :
    num q (a ||| b) = num q a + num q b := by
  rw [pc_eq_sum, pc_eq_sum, pc_eq_sum, ← sum_add_map_nat]
  apply sum_map_congr_nat
  intro k _
  rw [Nat.testBit_or]
  by_cases ha : Nat.testBit a k = true
  · have hb : Nat.testBit b k = false := by
      cases hbb : Nat.testBit b k with
      | false => rfl
      | true => exact absurd ⟨ha, hbb⟩ (not_both_of_disj h k)
    simp [ha, hb]
  · have ha' : Nat.testBit a k = false := by
      cases haa : Nat.testBit a k with
      | true => exact absurd haa ha
      | false => rfl
    by_cases hb : Nat.testBit b k = true <;> simp [ha', hb]

theorem swap_lt {i j m : Nat} (hi : i < (5*q+2)) (hj : j < (5*q+2)) (h : m < 2^(5*q+2)) :
    swap i j m < 2^(5*q+2) := by
  have h14 : swap i j m < 2 ^ (5*q+2) := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    rw [testBit_swap_of_ne (by omega) (by omega)]
    apply Nat.testBit_lt_two_pow
    calc m < 2^(5*q+2) := h
    _ = 2 ^ (5*q+2) := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  calc swap i j m < 2 ^ (5*q+2) := h14
  _ = 2^(5*q+2) := rfl

abbrev Fits (q : Nat) (x : Nat) := x < 2^(5*q+2)
def score (q : Nat) (h x : Nat) := num q x + num q (x &&& h)
def Pattern (q : Nat) (F : List Nat) := ∃ h, Fits q h ∧ num q h = 2 ∧ ∀ x, Fits q x → (x ∈ F ↔ q+1 ≤ score q h x)

theorem ds {x y : Nat} (d : Disj x y) : Disj y x := by
  unfold Disj at *; rwa [Nat.and_comm]
theorem dor {x y z : Nat} (d : Disj x (y ||| z)) : Disj x y ∧ Disj x z := by
  have t := not_both_of_disj d
  constructor <;> apply disj_of_not_both <;> intro k hk <;>
    apply t k <;> simp [Nat.testBit_or,hk.1,hk.2]
theorem vor {x y : Nat} (l : Fits q x) (r : Fits q y) : Fits q (x ||| y) :=
  Nat.or_lt_two_pow (n := (5*q+2)) l r
theorem vbit {i : Nat} (hi : i < (5*q+2)) : Fits q (2^i) :=
  Nat.pow_lt_pow_right (a:=2) (n:=(5*q+2)) (by decide) hi
theorem dp {x i : Nat} : Disj x (2^i) ↔ x.testBit i = false := by
  constructor
  · intro d
    have t := not_both_of_disj d i
    simpa [Nat.testBit_two_pow_self] using t
  · intro e; apply disj_of_not_both; intro k
    by_cases h : i = k
    · subst k; simp [e]
    · simp [h]
theorem bitpc {i : Nat} (hi : i < (5*q+2)) : num q (2^i) = 1 := by
  let L := (List.range (5*q+2)).filter (fun k => Nat.testBit (2^i) k)
  have nd : L.Nodup := nodup_filter_of_nodup List.nodup_range
  have sb : L ⊆ [i] := by
    intro x hx
    have e := (List.mem_filter.mp hx).2
    simp [Nat.testBit_two_pow] at e
    simp [e]
  have pos : i ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hi,Nat.testBit_two_pow_self⟩
  have le := nd.length_le_of_subset sb
  have lb := List.length_pos_of_mem pos
  change L.length = 1
  rw [List.length_singleton] at le
  omega
theorem band (h i : Nat) : 2^i &&& h = if h.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases e : i = k
  · subst k; cases t : h.testBit i <;> simp [Nat.testBit_and,t]
  · cases t : h.testBit i <;> simp [Nat.testBit_and,e]
theorem Wbit (h : Nat) {i : Nat} (hi : i < (5*q+2)) :
    score q h (2^i) = if h.testBit i then 2 else 1 := by
  unfold score; rw [bitpc hi,band]; cases h.testBit i <;> simp [bitpc hi,show num q 0 = 0 by simp [num]]
theorem Wzero (h : Nat) : score q h 0 = 0 := by simp [score,show num q 0 = 0 by simp [num]]
theorem Wadd (h : Nat) {a b : Nat} (d : Disj a b) :
    score q h (a ||| b) = score q h a + score q h b := by
  have dd : Disj (a &&& h) (b &&& h) := by
    apply disj_of_not_both; intro k
    have := not_both_of_disj d k
    simp only [Nat.testBit_and,Bool.and_eq_true]; grind
  unfold score; rw [pc_or_of_disj d,Nat.and_or_distrib_right,pc_or_of_disj dd]; omega
theorem Wsym (h x : Nat) : score q h x + num q h = score q x h + num q x := by
  unfold score; rw [Nat.and_comm]; omega
theorem Wunion (h a b : Nat) : score q h (a ||| b) ≤ score q h a + score q h b := by
  have le (x y : Nat) : num q (x ||| y) ≤ num q x + num q y := by
    rw [pc_eq_sum,pc_eq_sum,pc_eq_sum,← sum_add_map_nat]
    apply sum_le_sum_nat
    intro k _
    rw [Nat.testBit_or]
    cases x.testBit k <;> cases y.testBit k <;> decide
  unfold score; rw [Nat.and_or_distrib_right]
  have := le a b
  have := le (a &&& h) (b &&& h)
  omega

theorem splitBit {a i : Nat} (ha : Fits q a) (hi : i < (5*q+2)) (t : a.testBit i = true) :
    ∃ b, Fits q b ∧ Disj b (2^i) ∧ a = b ||| 2^i := by
  refine ⟨a ^^^ 2^i,Nat.xor_lt_two_pow (n:=(5*q+2)) ha (vbit hi),dp.mpr ?_,?_⟩
  · simp [Nat.testBit_xor,t]
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases e : i = k
    · subst k; simp [Nat.testBit_or,t]
    · simp [Nat.testBit_or,Nat.testBit_xor,e]

theorem rest (h : Nat) (vh : Fits q h) (ph : num q h = 2) {a : Nat} (va : Fits q a) :
    ∃ b, Fits q b ∧ Disj b a ∧ score q h b + score q h a = 5*q+4 := by
  have full := Nat.testBit_two_pow_sub_one (5*q+2)
  have ff : num q (2^(5*q+2) - 1) = (5*q+2) := by
    unfold num
    rw [List.filter_eq_self.mpr (by
      intro k hk
      rw [full]
      exact decide_eq_true (List.mem_range.mp hk)),List.length_range]
  have bit (z : Nat) (vz : Fits q z) (k : Nat) (hk : ¬ k < (5*q+2)) : z.testBit k = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le vz (Nat.pow_le_pow_right (n:=2) (i:=(5*q+2)) (by decide) (by omega)))
  let b := (2^(5*q+2) - 1) ^^^ a
  have d : Disj b a := by
    apply disj_of_not_both; intro k
    by_cases t : k < (5*q+2)
    · simp [b,Nat.testBit_xor,full,t]
    · simp [bit a va k t]
  have u : b ||| a = (2^(5*q+2) - 1) := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases t : k < (5*q+2)
    · cases e : a.testBit k <;> simp [b,Nat.testBit_xor,Nat.testBit_or,full,t,e]
    · simp [b,Nat.testBit_xor,Nat.testBit_or,full,t,bit a va k t]
  have v : (2^(5*q+2) - 1) &&& h = h := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases t : k < (5*q+2)
    · simp [Nat.testBit_and,full,t]
    · simp [Nat.testBit_and,bit h vh k t]
  refine ⟨b,Nat.xor_lt_two_pow (n:=(5*q+2)) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) va,d,?_⟩
  rw [← Wadd h d,u,score,v,ph,ff]

theorem pick (h : Nat) {a : Nat} (va : Fits q a) (t : Nat)
    (ht : t + 2 * num q (a &&& h) ≤ score q h a) :
    ∃ b c, Fits q b ∧ Fits q c ∧ Disj b c ∧ a = b ||| c ∧ score q h b = t := by
  induction t generalizing a with
  | zero => exact ⟨0,a,Nat.pow_pos (by decide),va,by simp [Disj],by simp,Wzero h⟩
  | succ t ih =>
    have hv : ∃ i, i < (5*q+2) ∧ a.testBit i = true ∧ h.testBit i = false := by
      apply Classical.byContradiction; intro neg
      have e : a &&& h = a := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_and]
        by_cases hk : k < (5*q+2)
        · have : ¬ (a.testBit k = true ∧ h.testBit k = false) :=
            fun hh => neg ⟨k,hk,hh⟩
          cases ea : a.testBit k <;> cases eh : h.testBit k <;> simp_all
        · have ee : a.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le va (Nat.pow_le_pow_right (n:=2) (i:=(5*q+2)) (by decide) (by omega)))
          simp [ee]
      unfold score at ht; rw [e] at ht; omega
    obtain ⟨i,hi,ai,hhi⟩ := hv
    obtain ⟨r,vr,d,ar⟩ := splitBit va hi ai
    have eq : a &&& h = r &&& h := by rw [ar,Nat.and_or_distrib_right,band]; simp [hhi]
    rw [eq,ar,Wadd h d,Wbit h hi,ite_eq_right (by simp [hhi])] at ht
    obtain ⟨b,c,vb,vc,bc,er,wb⟩ := ih vr (by omega)
    rw [er] at d
    obtain ⟨ib,ic⟩ := dor (ds d)
    refine ⟨b ||| 2^i,c,vor vb (vbit hi),vc,disj_or_left bc ic,?_,?_⟩
    · rw [ar,er,Nat.or_assoc,Nat.or_assoc,Nat.or_comm c]
    · rw [Wadd h (ds ib),wb,Wbit h hi]; simp [hhi]
variable {i j x y h : Nat} {F : List Nat}
theorem away {a b : Nat} (d : Disj a b) (t : b.testBit i = true) :
    a.testBit i = false := by
  have := not_both_of_disj d i
  simp [t] at this
  exact this

theorem few (vh : Fits q h) (ph : num q h = 2) (hi : i < (5*q+2)) (hi' : h.testBit i = true)
    {a : Nat} (t : a.testBit i = false) : num q (a &&& h) ≤ 2 := by
  obtain ⟨b,_,db,e⟩ := splitBit vh hi hi'
  rw [e,pc_or_of_disj db,bitpc hi] at ph
  rw [e,Nat.and_or_distrib_left,dp.mpr t,Nat.or_zero]
  have := pc_and_le q a b
  omega

theorem force (hq : 3 ≤ q) (hi : i < (5*q+2)) (_hj : j < (5*q+2)) (vh : Fits q h) (ph : num q h = 2)
    (heavy : h.testBit i = true)
    (rule : ∀ z, Fits q z → z.testBit i = false → z.testBit j = false → score q h z = q+1 → z ∈ F)
    (no : No5 F) (vx : Fits q x) (vy : Fits q y) (hx : x ∈ F) (hy : y ∈ F)
    (tx : x.testBit j = true) (ty : y.testBit i = true) (xy : Disj x y)
    (wt : score q h x + score q h y = 2*q+1) : False := by
  obtain ⟨a,va,da,wa⟩ := rest h vh ph (vor vx vy)
  rw [Wadd h xy] at wa
  obtain ⟨ax,ay⟩ := dor da
  have ac := few vh ph hi heavy (away ay ty)
  obtain ⟨b,r,vb,vr,br,ar,wb⟩ := pick h va (q+1) (by omega)
  rw [ar,Wadd h br] at wa
  rw [ar] at ax ay
  obtain ⟨xb,xr⟩ := dor (ds ax)
  obtain ⟨yb,yr⟩ := dor (ds ay)
  have rc := few vh ph hi heavy (away (ds yr) ty)
  obtain ⟨c,d,vc,vd,cd,er,wc⟩ := pick h vr (q+1) (by omega)
  rw [er,Wadd h cd] at wa
  rw [er] at xr yr br
  obtain ⟨xc,xd⟩ := dor xr
  obtain ⟨yc,yd⟩ := dor yr
  obtain ⟨bc,bd⟩ := dor br
  have wd : score q h d = q+1 := by omega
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

theorem flipW (ne : i ≠ j) (_hi : i < (5*q+2)) (hj : j < (5*q+2))
    (vx : Fits q x) (a : x.testBit i = false) (b : x.testBit j = true) (h : Nat) :
    score q h (swap i j x) + score q h (2^j) = score q h x + score q h (2^i) := by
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

theorem sync (hq : 3 ≤ q) (ne : i ≠ j) (hi : i < (5*q+2)) (hj : j < (5*q+2))
    (vh : Fits q h) (ph : num q h = 2) (heavy : h.testBit i = true) (light : h.testBit j = false)
    (shape : ∀ z, Fits q z → (z ∈ F.map (comp i j F) ↔ q+1 ≤ score q h z))
    (no : No5 F) (vx : Fits q x) (hx : x ∈ F) (tx : x.testBit j = true)
    (wx : score q h x = q) (vy : Fits q y) (hy : y ∈ F) (ty : y.testBit i = true)
    (wy : score q h y = q+1) (tj : y.testBit j = false) : False := by
  have rule : ∀ z, Fits q z → z.testBit i = false → z.testBit j = false → score q h z = q+1 → z ∈ F := by
    intro z vz zi _ wz
    exact (incoming ne ((shape z vz).mpr (by omega))).resolve_right fun a => by simp [zi] at a
  obtain ⟨a,va,da,wa⟩ := rest h vh ph (vor vx vy)
  have ub := Wunion (q:=q) h x y
  have small := pc_and_le q a h
  obtain ⟨b,c,vb,_,_,ab,wb⟩ := pick h va (q-1) (by omega)
  rw [ab] at da
  obtain ⟨bx,byy⟩ := dor (ds (dor (ds da)).1)
  have xb := ds bx
  have yb := ds byy
  have bi := away (ds yb) ty
  have bj := away (ds xb) tx
  have wi : score q h (b ||| 2^i) = q+1 := by rw [Wadd h (dp.mpr bi),wb,Wbit h hi]; simp [heavy]; omega
  have wj : score q h (b ||| 2^j) = q := by rw [Wadd h (dp.mpr bj),wb,Wbit h hj]; simp [light]; omega
  have vi := vor vb (vbit hi)
  have vj := vor vb (vbit hj)
  rcases incoming ne ((shape _ vi).mpr (by omega)) with he|he
  · have xi : x.testBit i = false := by
      by_cases tt : x.testBit i = true
      · have mm : comp i j F x = x := by simp [comp,mov,tt]
        have := (shape x vx).mp (List.mem_map.mpr ⟨x,hx,mm⟩)
        omega
      · simpa using tt
    exact force hq hi hj vh ph heavy rule no vx vi hx he tx (by simp [Nat.testBit_or])
      (ds (disj_or_left (ds xb) (ds (dp.mpr xi)))) (by omega)
  · rw [flip_or ne bi bj] at he
    exact force hq hi hj vh ph heavy rule no vj vy he.2.2 hy (by simp [Nat.testBit_or]) ty
        (disj_or_left (ds yb) (ds (dp.mpr tj))) (by omega)

theorem unshift (hq : 3 ≤ q) (ij : i < j) (hj : j < (5*q+2)) (no : No5 F) (vx : Fits q x) (hx : x ∈ F)
    (mx : mov i j F x = true) (copy : Pattern q (F.map (comp i j F))) : Pattern q F := by
  obtain ⟨h,vh,ph,shape⟩ := copy
  have hi := Nat.lt_trans ij hj
  have ne := Nat.ne_of_lt ij
  obtain ⟨xj,xi,_⟩ := mov_spec.mp mx
  have lo : ¬ q+1 ≤ score q h x := fun a => no_low ne mx ((shape x vx).mpr a)
  have up := (shape _ (swap_lt hi hj vx)).mp (List.mem_map.mpr ⟨x,hx,comp_of_mov mx⟩)
  have eq := flipW ne hi hj vx xi xj h
  rw [Wbit h hi,Wbit h hj] at eq
  have vals : h.testBit i = true ∧ h.testBit j = false ∧ score q h x = q := by
    cases a : h.testBit i <;> cases b : h.testBit j <;> simp [a,b] at eq <;> first | omega | exact ⟨rfl,rfl,by omega⟩
  obtain ⟨a,b,wx⟩ := vals
  have pair : ∀ z, Fits q z → z.testBit i = false → z.testBit j = true →
      (z ∈ F ↔ q+1 ≤ score q h (swap i j z)) ∧ (swap i j z ∈ F ↔ q+1 ≤ score q h z) := by
    intro z vz zi zj
    have vs := swap_lt hi hj vz
    have si : (swap i j z).testBit i = true := by rw [testBit_swap_i ne,zi]; rfl
    have sj : (swap i j z).testBit j = false := by rw [testBit_swap_j ne,zj]; rfl
    have flip := flipW ne hi hj vz zi zj h
    rw [Wbit h hi,Wbit h hj] at flip
    simp [a,b] at flip
    have below : q+1 ≤ score q h z → z ∈ F ∧ swap i j z ∈ F := by
      intro w
      have m := (shape z vz).mpr w
      have hz := (incoming ne m).resolve_right (fun t => by simp [zi] at t)
      refine ⟨hz,Classical.byContradiction fun hn => ?_⟩
      exact no_low ne (mov_spec.mpr ⟨zj,zi,hn⟩) m
    have above : swap i j z ∈ F → q+1 ≤ score q h z := by
      intro hz
      have wu := (shape _ vs).mp (List.mem_map.mpr ⟨_,hz,still ne sj⟩)
      have nw := sync hq ne hi hj vh ph a b shape no vx hx xj wx vs hz si
      by_cases e : score q h (swap i j z) = q+1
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
  have fs (z : Nat) : score q z (swap i j h) + score q z (2^i) = score q z h + score q z (2^j) := by
    have := flipW (Ne.symm ne) hj hi vh b a z
    rwa [swap,Nat.xor_comm (2^j),← swap] at this
  have ps : num q (swap i j h) = 2 := by
    have := fs 0
    simp only [score,Nat.and_zero,ph,bitpc hi,bitpc hj] at this
    omega
  refine ⟨_,swap_lt hi hj vh,ps,?_⟩
  intro z vz
  have balance : score q (swap i j h) z + score q z (2^i) = score q h z + score q z (2^j) := by
    have := fs z
    have := Wsym (q:=q) (swap i j h) z
    have := Wsym (q:=q) h z
    omega
  rw [Wbit z hi,Wbit z hj] at balance
  by_cases same : z.testBit i = z.testBit j
  · rw [same] at balance
    have equal : score q (swap i j h) z = score q h z := by omega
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

theorem cwt_swap_lt {i j m : Nat} (hij : i < j) (hj16 : j < (5*q+2))
    (hj : Nat.testBit m j = true) (hi : Nat.testBit m i = false) :
    cwt (5*q+2) (swap i j m) < cwt (5*q+2) m := by
  have h := cwt_swap_aux hij hj hi (5*q+2)
  simp only [hj16, show i < (5*q+2) by omega, ite_true] at h
  omega
theorem comp_lt (hi : i < (5*q+2)) (hj : j < (5*q+2))
    (hlt : ∀ m ∈ F, m < 2^(5*q+2)) {m : Nat} (hm : m ∈ F) :
    comp i j F m < 2^(5*q+2) := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    exact swap_lt hi hj (hlt m hm)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact hlt m hm

theorem cwt_comp_le (hij : i < j) (hj16 : j < (5*q+2)) (m : Nat) :
    cwt (5*q+2) (comp i j F m) ≤ cwt (5*q+2) m := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    have hspec := mov_spec.mp hmov
    exact Nat.le_of_lt (cwt_swap_lt hij hj16 hspec.1 hspec.2.1)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact Nat.le_refl _

theorem cwt_comp_lt_of_mov (hij : i < j) (hj16 : j < (5*q+2)) {m : Nat}
    (hmov : mov i j F m = true) :
    cwt (5*q+2) (comp i j F m) < cwt (5*q+2) m := by
  rw [comp_of_mov hmov]
  have hspec := mov_spec.mp hmov
  exact cwt_swap_lt hij hj16 hspec.1 hspec.2.1

def Energy (q : Nat) (F : List Nat) := (F.map (cwt (5*q+2))).sum
def Left (q : Nat) (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ i j, i < j → j < (5*q+2) →
    Nat.testBit m j = true → Nat.testBit m i = false → swap i j m ∈ F

def Reduces (q : Nat) (F : List Nat) :=
  ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, Fits q m) ∧ No5 G ∧
    Left q G ∧ 0 ∉ G ∧ G.length = F.length ∧ (Pattern q G → Pattern q F)

theorem reduceAux (hq : 3 ≤ q) :
    ∀ W : Nat, ∀ F : List Nat, Energy q F = W →
      F.Nodup → (∀ m ∈ F, m < 2^(5*q+2)) → No5 F → 0 ∉ F → Reduces q F := by
  intro W
  induction W using Nat.strongRecOn with
  | _ W ih =>
    intro F hW hnd hlt hno5 h0
    by_cases hshift : Left q F
    · exact ⟨F, hnd, hlt, hno5, hshift, h0, rfl,id⟩
    · -- extract a violating triple
      have hex : ∃ m, m ∈ F ∧ ∃ i j, i < j ∧ j < (5*q+2) ∧
          Nat.testBit m j = true ∧ Nat.testBit m i = false ∧
          swap i j m ∉ F := by
        apply Classical.byContradiction; intro hcon
        apply hshift
        intro m hm i j hij hj16 hbitj hbiti
        apply Classical.byContradiction; intro hnot
        exact hcon ⟨m, hm, i, j, hij, hj16, hbitj, hbiti, hnot⟩
      obtain ⟨m, hmF, i, j, hij, hj16, hbitj, hbiti, hnot⟩ := hex
      have hmov_m : mov i j F m = true :=
        mov_spec.mpr ⟨hbitj, hbiti, hnot⟩
      have hGnd : (F.map (comp i j F)).Nodup :=
        nodup_map_on hnd (fun a ha b hb hab => comp_injOn a b ha hb hab)
      have hGlt : ∀ x ∈ F.map (comp i j F), x < 2^(5*q+2) := by
        intro x hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        rw [← hy]
        exact comp_lt (by omega) hj16 hlt hyF
      have hGno5 : No5 (F.map (comp i j F)) := no5_comp hij hno5
      have hG0 : 0 ∉ F.map (comp i j F) := by
        intro hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyF)
        exact comp_ne_zero hij hy0 hy
      have hGlen : (F.map (comp i j F)).length = F.length :=
        List.length_map _
      have hwt_lt : Energy q (F.map (comp i j F)) < Energy q F := by
        unfold Energy
        rw [List.map_map]
        apply sum_lt_sum (m := m)
        · intro x _
          exact cwt_comp_le hij hj16 x
        · exact hmF
        · exact cwt_comp_lt_of_mov hij hj16 hmov_m
      obtain ⟨H, hHnd, hHlt, hHno5, hHshift, hH0, hHlen, transfer⟩ :=
        ih (Energy q (F.map (comp i j F))) (by omega)
          (F.map (comp i j F)) rfl hGnd hGlt hGno5 hG0
      exact ⟨H, hHnd, hHlt, hHno5, hHshift, hH0, by rw [hHlen, hGlen],
        fun h => unshift hq hij hj16 hno5 (hlt m hmF) hmF hmov_m (transfer h)⟩



/-- For every dimension in the five-member ladder from m=3 on, any counterexample
to either the proposed maximum or uniqueness survives compression. -/
theorem reduce (hq : 3 ≤ q) (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ z ∈ F, Fits q z) (hno5 : No5 F) : Reduces q F := by
  by_cases h0 : 0 ∈ F
  · by_cases hex : ∃ k, k < (5*q+2) ∧ 2^k ∉ F
    · obtain ⟨k,hk,hBF⟩ := hex
      let B := 2^k
      have hBlt : B < 2^(5*q+2) := vbit hk
      have hB0 : B ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      have tmp : ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2^(5*q+2)) ∧ No5 G ∧
          0 ∉ G ∧ G.length = F.length ∧ B ∈ G := by
        refine ⟨B :: F.erase 0, ?_, ?_, no5_cons_erase_zero hnd hno5 h0, ?_, ?_, by simp⟩
        · rw [List.nodup_cons]
          exact ⟨fun h => hBF (List.mem_of_mem_erase h),
            List.Nodup.erase 0 hnd⟩
        · intro x hx
          cases List.mem_cons.mp hx with
          | inl h => rw [h]; exact hBlt
          | inr h => exact hlt x (List.mem_of_mem_erase h)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl h => exact hB0 h.symm
          | inr h => exact (hnd.mem_erase_iff.mp h).1 rfl
        · have hlen : (F.erase 0).length = F.length - 1 :=
            List.length_erase_of_mem h0
          have hpos : 0 < F.length := by
            cases F with
            | nil => simp at h0
            | cons a F => simp
          simp only [List.length_cons]
          omega
      obtain ⟨G,gn,gl,go,gz,ge,gb⟩ := tmp
      obtain ⟨H,hn,hl,ho,hs,hz,he,t⟩ := reduceAux hq _ G rfl gn gl go gz
      refine ⟨H,hn,hl,ho,hs,hz,he.trans ge,?_⟩
      intro hp
      obtain ⟨h,_,_,shape⟩ := t hp
      have bad := (shape B hBlt).mp gb
      rw [show B = 2^k from rfl,Wbit h hk] at bad
      split at bad <;> omega
    · exfalso
      have hmem : ∀ k, k < (5*q+2) → 2^k ∈ F :=
        fun k hk => Classical.byContradiction fun hn => hex ⟨k,hk,hn⟩
      exact hno5 1 2 4 8 16 (hmem 0 (by omega)) (hmem 1 (by omega))
        (hmem 2 (by omega)) (hmem 3 (by omega)) (hmem 4 (by omega))
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact reduceAux hq _ F rfl hnd hlt hno5 h0

#print axioms reduce
end K22.General
