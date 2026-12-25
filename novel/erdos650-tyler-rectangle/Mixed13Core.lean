import WindowAdapterReplay

/-! # The saturated 13-single rectangle
The coefficient ledger uses three positive spacings. All symbolic proofs work
over arbitrary real spacings; only small integer vectors are enumerated. -/

namespace Tyler650.Mixed13
open Finset
abbrev V := ℤ × ℤ × ℤ
abbrev G := ℝ × ℝ × ℝ

def vz : V := (0,0,0)
def va (a b : V) : V := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def vm (n : ℤ) (a : V) : V := (n*a.1,n*a.2.1,n*a.2.2)
def vs (a b : V) : V := va a (vm (-1) b)
def cr (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)
def iz (a b : V) : ℤ := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
noncomputable def ev (a : V) (g : G) : ℝ :=
  (a.1:ℝ)*g.1+(a.2.1:ℝ)*g.2.1+(a.2.2:ℝ)*g.2.2

def posG (g : G) : Prop := 0<g.1 ∧ 0<g.2.1 ∧ 0<g.2.2
def hasPos (a : V) : Prop := 0<a.1 ∨ 0<a.2.1 ∨ 0<a.2.2
def hasNeg (a : V) : Prop := a.1<0 ∨ a.2.1<0 ∨ a.2.2<0
def mixed (a : V) : Prop := a=vz ∨ (hasPos a ∧ hasNeg a)

theorem ev_add (a b : V) (g : G) : ev (va a b) g = ev a g+ev b g := by
  simp only [ev,va]
  push_cast
  ring

theorem ev_scale (n : ℤ) (a : V) (g : G) : ev (vm n a) g = (n:ℝ)*ev a g := by
  simp only [ev,vm]
  push_cast
  ring

theorem ev_sub (a b : V) (g : G) : ev (vs a b) g = ev a g-ev b g := by
  rw [vs,ev_add,ev_scale]
  norm_num
  ring

theorem ev_zero (g : G) : ev vz g=0 := by simp [ev,vz]

private theorem positive_hasPos {a : V} {g : G} (hg : posG g) (h : 0<ev a g) : hasPos a := by
  change 0<a.1 ∨ 0<a.2.1 ∨ 0<a.2.2
  by_contra! hn
  obtain ⟨h1,h2,h3⟩ := hg
  obtain ⟨n1,n2,n3⟩ := hn
  have r1 : (a.1:ℝ)≤0 := by exact_mod_cast n1
  have r2 : (a.2.1:ℝ)≤0 := by exact_mod_cast n2
  have r3 : (a.2.2:ℝ)≤0 := by exact_mod_cast n3
  unfold ev at h
  linarith [mul_nonpos_of_nonpos_of_nonneg r1 h1.le,
    mul_nonpos_of_nonpos_of_nonneg r2 h2.le,mul_nonpos_of_nonpos_of_nonneg r3 h3.le]

private theorem zero_mixed {a : V} {g : G} (hg : posG g) (h : ev a g=0) : mixed a := by
  unfold mixed
  by_cases hz : a=vz
  · exact Or.inl hz
  right
  have hv : a.1≠0 ∨ a.2.1≠0 ∨ a.2.2≠0 := by
    by_contra! hh
    apply hz
    exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)
  obtain ⟨h1,h2,h3⟩ := hg
  constructor
  · change 0<a.1 ∨ 0<a.2.1 ∨ 0<a.2.2
    by_contra! hn
    obtain ⟨n1,n2,n3⟩ := hn
    have r1 : (a.1:ℝ)≤0 := by exact_mod_cast n1
    have r2 : (a.2.1:ℝ)≤0 := by exact_mod_cast n2
    have r3 : (a.2.2:ℝ)≤0 := by exact_mod_cast n3
    have p1 := mul_nonpos_of_nonpos_of_nonneg r1 h1.le
    have p2 := mul_nonpos_of_nonpos_of_nonneg r2 h2.le
    have p3 := mul_nonpos_of_nonpos_of_nonneg r3 h3.le
    unfold ev at h
    rcases hv with e|e|e
    · have er : (a.1:ℝ)≠0 := by exact_mod_cast e
      linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne r1 er) h1]
    · have er : (a.2.1:ℝ)≠0 := by exact_mod_cast e
      linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne r2 er) h2]
    · have er : (a.2.2:ℝ)≠0 := by exact_mod_cast e
      linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne r3 er) h3]
  · change a.1<0 ∨ a.2.1<0 ∨ a.2.2<0
    by_contra! hn
    obtain ⟨n1,n2,n3⟩ := hn
    have r1 : (0:ℝ)≤a.1 := by exact_mod_cast n1
    have r2 : (0:ℝ)≤a.2.1 := by exact_mod_cast n2
    have r3 : (0:ℝ)≤a.2.2 := by exact_mod_cast n3
    have p1 := mul_nonneg r1 h1.le
    have p2 := mul_nonneg r2 h2.le
    have p3 := mul_nonneg r3 h3.le
    unfold ev at h
    rcases hv with e|e|e
    · have er : (0:ℝ)≠a.1 := by exact_mod_cast (Ne.symm e)
      linarith [mul_pos (lt_of_le_of_ne r1 er) h1]
    · have er : (0:ℝ)≠a.2.1 := by exact_mod_cast (Ne.symm e)
      linarith [mul_pos (lt_of_le_of_ne r2 er) h2]
    · have er : (0:ℝ)≠a.2.2 := by exact_mod_cast (Ne.symm e)
      linarith [mul_pos (lt_of_le_of_ne r3 er) h3]

/-- A zero cross product and a nonzero equation force the proportional form
to vanish at every real solution. -/
theorem proportional_zero {a b : V} {g : G}
    (ha : a≠vz) (hc : cr a b=vz) (he : ev a g=0) : ev b g=0 := by
  have h1z : a.2.1*b.2.2-a.2.2*b.2.1=0 := congrArg Prod.fst hc
  have h2z : a.2.2*b.1-a.1*b.2.2=0 := congrArg (fun z : V => z.2.1) hc
  have h3z : a.1*b.2.1-a.2.1*b.1=0 := congrArg (fun z : V => z.2.2) hc
  have h1 : (a.2.1:ℝ)*b.2.2-(a.2.2:ℝ)*b.2.1=0 := by exact_mod_cast h1z
  have h2 : (a.2.2:ℝ)*b.1-(a.1:ℝ)*b.2.2=0 := by exact_mod_cast h2z
  have h3 : (a.1:ℝ)*b.2.1-(a.2.1:ℝ)*b.1=0 := by exact_mod_cast h3z
  have hA : a.1≠0 ∨ a.2.1≠0 ∨ a.2.2≠0 := by
    by_contra! hh
    exact ha (Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2))
  rcases hA with h|h|h
  · have hn : (a.1:ℝ)≠0 := by exact_mod_cast h
    have hp : (a.1:ℝ)*ev b g=0 := by
      unfold ev at *
      linear_combination (b.1:ℝ)*he + g.2.1*h3 - g.2.2*h2
    exact (mul_eq_zero.mp hp).resolve_left hn
  · have hn : (a.2.1:ℝ)≠0 := by exact_mod_cast h
    have hp : (a.2.1:ℝ)*ev b g=0 := by
      unfold ev at *
      linear_combination (b.2.1:ℝ)*he - g.1*h3 + g.2.2*h1
    exact (mul_eq_zero.mp hp).resolve_left hn
  · have hn : (a.2.2:ℝ)≠0 := by exact_mod_cast h
    have hp : (a.2.2:ℝ)*ev b g=0 := by
      unfold ev at *
      linear_combination (b.2.2:ℝ)*he + g.1*h2 - g.2.1*h1
    exact (mul_eq_zero.mp hp).resolve_left hn

/-- The first-coordinate cross identities, enough to reduce a positive
real null vector to either signed integer cross-product ray. -/
theorem cross_parallel {a b : V} {g : G} (ha : ev a g=0) (hb : ev b g=0) :
    (((cr a b).1):ℝ)*g.2.1 = (((cr a b).2.1):ℝ)*g.1 ∧
    (((cr a b).1):ℝ)*g.2.2 = (((cr a b).2.2):ℝ)*g.1 := by
  constructor
  · simp only [cr]
    push_cast
    unfold ev at ha hb
    linear_combination (b.2.2:ℝ)*ha-(a.2.2:ℝ)*hb
  · simp only [cr]
    push_cast
    unfold ev at ha hb
    linear_combination (a.2.1:ℝ)*hb-(b.2.1:ℝ)*ha

structure Ledger where
  eqs : List V
  pos : List V
  nz : List V

def RSat (L : Ledger) (g : G) : Prop :=
  (∀ e∈L.eqs, ev e g=0) ∧ (∀ p∈L.pos, 0<ev p g) ∧ (∀ n∈L.nz, ev n g≠0)
def ISat (L : Ledger) (r : V) : Prop :=
  (∀ e∈L.eqs, iz e r=0) ∧ (∀ p∈L.pos, 0 < iz p r) ∧ (∀ n∈L.nz, iz n r≠0)

def pruned (L : Ledger) : Prop :=
  (∀ e∈L.eqs, mixed e) ∧ (∀ p∈L.pos, hasPos p) ∧ (∀ n∈L.nz, n≠vz) ∧
  (∀ e∈L.eqs, e≠vz → ∀ n∈L.nz, cr e n≠vz)

theorem sat_pruned {L : Ledger} {g : G} (hg : posG g) (h : RSat L g) : pruned L := by
  refine ⟨fun e he => zero_mixed hg (h.1 e he),fun p hp => positive_hasPos hg (h.2.1 p hp),?_,?_⟩
  · intro n hn hz
    apply h.2.2 n hn
    rw [hz,ev_zero]
  · intro e he hne n hn hc
    exact h.2.2 n hn (proportional_zero hne hc (h.1 e he))

private theorem sat_positive_ray {L : Ledger} {g : G} {r : V}
    (hg : posG g) (h : RSat L g) (hr : 0<r.1)
    (h2 : (r.1:ℝ)*g.2.1=(r.2.1:ℝ)*g.1)
    (h3 : (r.1:ℝ)*g.2.2=(r.2.2:ℝ)*g.1) : ISat L r := by
  have hr' : (0:ℝ)<r.1 := by exact_mod_cast hr
  have hidentity (v : V) : (r.1:ℝ)*ev v g=g.1*(iz v r:ℝ) := by
    unfold ev iz
    push_cast
    linear_combination (v.2.1:ℝ)*h2+(v.2.2:ℝ)*h3
  refine ⟨?_,?_,?_⟩
  · intro e he
    have hh := hidentity e
    rw [h.1 e he,mul_zero] at hh
    have hz : (iz e r:ℝ)=0 := (mul_eq_zero.mp hh.symm).resolve_left hg.1.ne'
    exact_mod_cast hz
  · intro p hp
    have hh : 0<g.1*(iz p r:ℝ) := by
      rw [←hidentity]
      exact mul_pos hr' (h.2.1 p hp)
    have hn : (0:ℝ) < (iz p r : ℝ) := pos_of_mul_pos_right hh hg.1.le
    exact_mod_cast hn
  · intro n hn hz
    have hz' : (iz n r:ℝ)=0 := by exact_mod_cast hz
    have hh := hidentity n
    rw [hz',mul_zero] at hh
    exact h.2.2 n hn ((mul_eq_zero.mp hh).resolve_left hr'.ne')

theorem sat_cross_ray {L : Ledger} {g : G} {a b : V}
    (hg : posG g) (h : RSat L g) (ha : a∈L.eqs) (hb : b∈L.eqs)
    (hne : cr a b≠vz) : ISat L (cr a b) ∨ ISat L (vm (-1) (cr a b)) := by
  let r := cr a b
  have hp := cross_parallel (h.1 a ha) (h.1 b hb)
  change (r.1:ℝ)*g.2.1=(r.2.1:ℝ)*g.1 ∧ (r.1:ℝ)*g.2.2=(r.2.2:ℝ)*g.1 at hp
  have hfirst : r.1≠0 := by
    intro hz
    have hz' : (r.1:ℝ)=0 := by exact_mod_cast hz
    simp only [hz',zero_mul] at hp
    have r2 : (r.2.1:ℝ)=0 := (mul_eq_zero.mp hp.1.symm).resolve_right hg.1.ne'
    have r3 : (r.2.2:ℝ)=0 := (mul_eq_zero.mp hp.2.symm).resolve_right hg.1.ne'
    apply hne
    exact Prod.ext hz (Prod.ext (by exact_mod_cast r2) (by exact_mod_cast r3))
  rcases lt_or_gt_of_ne hfirst with hn|hp'
  · right
    apply sat_positive_ray hg h (r:=vm (-1) r)
    · simp [vm]; omega
    · simp only [vm]; push_cast; linarith [hp.1]
    · simp only [vm]; push_cast; linarith [hp.2]
  · left
    exact sat_positive_ray hg h hp' hp.1 hp.2

def PairBad (L : Ledger) : Prop :=
  (∃ e∈L.eqs, ¬mixed e) ∨
  (∃ e∈L.eqs, e≠vz ∧ ∃ p∈L.pos, cr e p=vz) ∨
  (∃ e∈L.eqs, ∃ f∈L.eqs, cr e f≠vz ∧ ¬ISat L (cr e f) ∧ ¬ISat L (vm (-1) (cr e f)))

theorem pairBad_no_sat {L : Ledger} {g : G} (hg : posG g) (h : RSat L g) (bad : PairBad L) : False := by
  rcases bad with ⟨e,he,hm⟩ | ⟨e,he,hne,p,hp,hc⟩ | ⟨e,he,f,hf,hne,hn1,hn2⟩
  · exact hm (zero_mixed hg (h.1 e he))
  · exact (ne_of_gt (h.2.1 p hp)) (proportional_zero hne hc (h.1 e he))
  · rcases sat_cross_ray hg h he hf hne with h1|h2
    · exact hn1 h1
    · exact hn2 h2

instance (a : V) : Decidable (hasPos a) := by unfold hasPos; infer_instance
instance (a : V) : Decidable (hasNeg a) := by unfold hasNeg; infer_instance
instance (a : V) : Decidable (mixed a) := by unfold mixed; infer_instance
instance (L : Ledger) (r : V) : Decidable (ISat L r) := by unfold ISat; infer_instance
instance (L : Ledger) : Decidable (pruned L) := by unfold pruned; infer_instance
instance (L : Ledger) : Decidable (PairBad L) := by unfold PairBad; infer_instance

def uV (i : Fin 4) : V := ![(0,0,0),(1,0,0),(1,1,0),(1,1,1)] i

def mV (k : Fin 4) (i : Fin 7) : V :=
  ![va (uV 0) (uV 1),va (uV 0) (uV 2),va (uV 0) (uV 3),
    va (uV 1) (uV 2),va (uV 1) (uV 3),va (uV 2) (uV 3),vm 2 (uV k)] i

abbrev Cand := Fin 4 × Fin 4 × Fin 7 × Fin 7

def ci (p : Cand) := p.1
def cj (p : Cand) := p.2.1
def cm (p : Cand) := p.2.2.1
def cn (p : Cand) := p.2.2.2

def eqV (k : Fin 4) (p : Cand) : V :=
  vs (va (mV k (cm p)) (mV k (cn p))) (vm 2 (va (uV (ci p)) (uV (cj p))))
def cV (k : Fin 4) (p : Cand) : V :=
  vs (va (vm 4 (uV (ci p))) (vm 2 (uV (cj p)))) (vm 3 (mV k (cm p)))
def gapV (k : Fin 4) (p : Cand) : V :=
  va (cV k p) (vs (uV (cj p)) (uV (ci p)))
def ordV (k : Fin 4) (p : Cand) : V :=
  vs (mV k (cn p)) (mV k (cm p))

def four : List (Fin 4) := [0,1,2,3]
def seven : List (Fin 7) := [0,1,2,3,4,5,6]

theorem mem_four (i : Fin 4) : i∈four := by fin_cases i <;> decide +kernel
theorem mem_seven (i : Fin 7) : i∈seven := by fin_cases i <;> decide +kernel

def singleCells (k : Fin 4) : List (Fin 4 × Fin 4) :=
  (four.flatMap fun i => four.map fun j => (i,j)).filter fun p => decide (p.1≠p.2 ∨ p.1=k)

theorem mem_singleCells (k i j : Fin 4) :
    (i,j) ∈ singleCells k ↔ i≠j ∨ i=k := by
  simp [singleCells,List.mem_filter,List.mem_flatMap,List.mem_map,mem_four]

def singleGapV (C : V) (i j : Fin 4) : V := va C (vs (uV j) (uV i))

def candPos (k : Fin 4) (p : Cand) : List V :=
  [cV k p,gapV k p,ordV k p] ++
    seven.flatMap (fun i => [vs (cV k p) (mV k i),vs (va (cV k p) (mV k i)) (vm 2 (uV 3))])
def candNZ (k : Fin 4) (p : Cand) : List V :=
  (singleCells k).map fun q => vs (vm 2 (gapV k p)) (vm 3 (singleGapV (cV k p) q.1 q.2))

def candLedger (k : Fin 4) (p : Cand) : Ledger :=
  ⟨[eqV k p],candPos k p,candNZ k p⟩

def candidates (k : Fin 4) : Finset Cand :=
  Finset.univ.filter fun p => pruned (candLedger k p)

def posDiffCells : List (Fin 4 × Fin 4) :=
  (four.flatMap fun i => four.map fun j => (i,j)).filter fun p => decide (p.1<p.2)

def sidonNZ : List V :=
  ((posDiffCells.flatMap fun p => posDiffCells.map fun q => (p,q)).filter
    (fun P => decide (P.1 ≠ P.2))).map (fun P =>
      vs (vs (uV P.1.2) (uV P.1.1)) (vs (uV P.2.2) (uV P.2.1)))

def pairLedger (k : Fin 4) (p q : Cand) : Ledger :=
  ⟨[eqV k p,eqV k q,vs (cV k p) (cV k q)],
    candPos k p ++ candPos k q,
    candNZ k p ++ candNZ k q ++ [vs (gapV k p) (gapV k q)] ++ sidonNZ⟩

def candCode (p : Cand) : ℕ :=
  (ci p).val*196+(cj p).val*49+(cm p).val*7+(cn p).val

theorem candCode_inj : Function.Injective candCode := by
  rintro ⟨i,j,a,b⟩ ⟨i',j',a',b'⟩ h
  simp only [candCode,ci,cj,cm,cn] at h
  have ei : i.val=i'.val := by omega
  have ej : j.val=j'.val := by omega
  have ea : a.val=a'.val := by omega
  have eb : b.val=b'.val := by omega
  rw [Fin.ext ei,Fin.ext ej,Fin.ext ea,Fin.ext eb]

def PairTable : Prop := ∀ k : Fin 4,
  ∀ p∈candidates k, ∀ q∈candidates k, candCode p<candCode q →
    ci p≠ci q ∨ cj p≠cj q → PairBad (pairLedger k p q)

theorem no_ordered_pair_sat (HT : PairTable) {k : Fin 4} {p q : Cand} {g : G}
    (hg : posG g) (h1 : RSat (candLedger k p) g) (h2 : RSat (candLedger k q) g)
    (hcode : candCode p<candCode q) (hcell : ci p≠ci q ∨ cj p≠cj q)
    (hpair : RSat (pairLedger k p q) g) : False := by
  have hp : p∈candidates k := mem_filter.mpr ⟨mem_univ _,sat_pruned hg h1⟩
  have hq : q∈candidates k := mem_filter.mpr ⟨mem_univ _,sat_pruned hg h2⟩
  exact pairBad_no_sat hg hpair (HT k p hp q hq hcode hcell)

theorem mem_posDiffCells (i j : Fin 4) : (i,j)∈posDiffCells ↔ i<j := by
  simp [posDiffCells,List.mem_filter,List.mem_flatMap,List.mem_map,mem_four]

/-- Numeric hypotheses of the translated, saturated 13-cell rectangle. -/
def TranslatedData (k : Fin 4) (g : G) (C : ℝ) : Prop :=
  0<C ∧ (∀ i : Fin 7, ev (mV k i) g<C ∧ 2*ev (uV 3) g<C+ev (mV k i) g) ∧
  ∀ i j i' j' : Fin 4, (i≠j ∨ i=k) → (i'≠j' ∨ i'=k) → (i,j)≠(i',j') →
    ev (vs (uV j) (uV i)) g ≠ ev (vs (uV j') (uV i')) g

def DoubleData (k : Fin 4) (g : G) (C : ℝ) (p : Cand) : Prop :=
  ev (eqV k p) g=0 ∧ ev (cV k p) g=C ∧ 0<ev (gapV k p) g ∧
  0<ev (ordV k p) g ∧
  ∀ i j : Fin 4, (i≠j ∨ i=k) →
    2*ev (gapV k p) g ≠ 3*(C+ev (vs (uV j) (uV i)) g)

private theorem candidate_sat {k : Fin 4} {g : G} {C : ℝ} {p : Cand}
    (h : TranslatedData k g C) (hp : DoubleData k g C p) :
    RSat (candLedger k p) g := by
  obtain ⟨hC,hband,_⟩ := h
  obtain ⟨he,hcp,hgap,hord,hnz⟩ := hp
  refine ⟨?_,?_,?_⟩
  · intro e hm
    simp only [candLedger,List.mem_singleton] at hm
    rw [hm]
    exact he
  · intro p' hm
    change p'∈candPos k p at hm
    rw [candPos,List.mem_append] at hm
    rcases hm with hm|hm
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl|rfl
      · rw [hcp]; exact hC
      · exact hgap
      · exact hord
    · obtain ⟨i,hi,hm'⟩ := List.mem_flatMap.mp hm
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm'
      rcases hm' with rfl|rfl
      · rw [ev_sub,hcp]
        linarith [(hband i).1]
      · rw [ev_sub,ev_add,ev_scale,hcp]
        norm_num
        linarith [(hband i).2]
  · intro n hn
    change n∈candNZ k p at hn
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hn
    have hs := (mem_singleCells k i j).mp hij
    rw [ev_sub,ev_scale,ev_scale,singleGapV,ev_add,hcp]
    norm_num
    exact sub_ne_zero.mpr (hnz i j hs)

private theorem pair_sat {k : Fin 4} {g : G} {C : ℝ} {p q : Cand}
    (h : TranslatedData k g C) (hp : DoubleData k g C p) (hq : DoubleData k g C q)
    (hd : ev (gapV k p) g ≠ ev (gapV k q) g) :
    RSat (pairLedger k p q) g := by
  have hps := candidate_sat h hp
  have hqs := candidate_sat h hq
  refine ⟨?_,?_,?_⟩
  · intro e he
    simp only [pairLedger,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact hp.1
    · exact hq.1
    · rw [ev_sub,hp.2.1,hq.2.1,sub_self]
  · intro v hv
    change v∈candPos k p ++ candPos k q at hv
    rw [List.mem_append] at hv
    rcases hv with hv|hv
    · exact hps.2.1 v hv
    · exact hqs.2.1 v hv
  · intro v hv
    change v∈candNZ k p ++ candNZ k q ++ [vs (gapV k p) (gapV k q)] ++ sidonNZ at hv
    simp only [List.mem_append,List.mem_singleton] at hv
    rcases hv with ((hv|hv)|rfl)|hv
    · exact hps.2.2 v hv
    · exact hqs.2.2 v hv
    · rw [ev_sub]; exact sub_ne_zero.mpr hd
    · unfold sidonNZ at hv
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hv
      obtain ⟨hP',hne⟩ := List.mem_filter.mp hP
      obtain ⟨p',hp',hmap⟩ := List.mem_flatMap.mp hP'
      obtain ⟨q',hqmem,hpair⟩ := List.mem_map.mp hmap
      subst P
      have hpord := (mem_posDiffCells p'.1 p'.2).mp hp'
      have hqord := (mem_posDiffCells q'.1 q'.2).mp hqmem
      rw [ev_sub]
      exact sub_ne_zero.mpr (h.2.2 p'.1 p'.2 q'.1 q'.2 (Or.inl hpord.ne)
        (Or.inl hqord.ne) (by simpa using hne))

theorem translated_no_two_double (HT : PairTable) {k : Fin 4} {g : G} {C : ℝ} {p q : Cand}
    (hg : posG g) (h : TranslatedData k g C) (hp : DoubleData k g C p) (hq : DoubleData k g C q)
    (hcell : ci p≠ci q ∨ cj p≠cj q)
    (hd : ev (gapV k p) g ≠ ev (gapV k q) g) : False := by
  have hne : p≠q := by
    intro e
    rcases hcell with h|h <;> exact h (by rw [e])
  have hc : candCode p≠candCode q := fun e => hne (candCode_inj e)
  rcases lt_or_gt_of_ne hc with hlt|hgt
  · exact no_ordered_pair_sat HT hg (candidate_sat h hp) (candidate_sat h hq) hlt hcell (pair_sat h hp hq hd)
  · have hcell' : ci q≠ci p ∨ cj q≠cj p := by
      rcases hcell with h|h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    exact no_ordered_pair_sat HT hg (candidate_sat h hq) (candidate_sat h hp) hgt hcell' (pair_sat h hq hp hd.symm)

/-! ## Exact crossed-corner saturation, independent of coordinates -/

open scoped BigOperators

noncomputable def coll {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (f : α→β) : Finset (α×α) :=
  E.offDiag.filter fun p => f p.1=f p.2

theorem collision_lower {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (f : α→β) :
    2*E.card ≤ (coll E f).card+2*(E.image f).card := by
  classical
  let T := E.image f
  let Q := coll E f
  have hE : E.card = ∑ s∈T, (E.filter fun a => f a=s).card :=
    card_eq_sum_card_fiberwise (f:=f) (by intro a ha; exact mem_image.mpr ⟨a,ha,rfl⟩)
  have hQ : Q.card = ∑ s∈T, (Q.filter fun p => f p.1=s).card :=
    card_eq_sum_card_fiberwise (f:=fun p : α×α => f p.1) (by
      intro p hp
      have h := mem_offDiag.mp (mem_filter.mp hp).1
      exact mem_image.mpr ⟨p.1,h.1,rfl⟩)
  have eqs (s : β) : (Q.filter fun p => f p.1=s) =
      (E.filter fun a => f a=s).offDiag := by
    ext p
    simp only [Q,coll,mem_filter,mem_offDiag]
    constructor
    · rintro ⟨⟨⟨ha,hb,hn⟩,he⟩,hs⟩
      exact ⟨⟨ha,hs⟩,⟨hb,by rw [←he]; exact hs⟩,hn⟩
    · rintro ⟨⟨ha,hsa⟩,⟨hb,hsb⟩,hn⟩
      exact ⟨⟨⟨ha,hb,hn⟩,by rw [hsa,hsb]⟩,hsa⟩
  have hbound (n : ℕ) : 2*n≤n*n-n+2 := by
    have hn : n≤n*n := Nat.le_mul_self n
    have h' : 3*n≤n*n+2 := by
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ n => nlinarith [Nat.zero_le (n*n)]
    omega
  have hfib (s : β) :
      2*(E.filter fun a => f a=s).card ≤ (Q.filter fun p => f p.1=s).card+2 := by
    rw [eqs,Finset.offDiag_card]
    exact hbound _
  have hs := Finset.sum_le_sum (s:=T) (fun s _ => hfib s)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←hE,←hQ] at hs
  simpa [T,Q,Nat.mul_comm] using hs

abbrev Cell := ℝ×ℝ
def csum (p : Cell) := p.1+p.2
def cdiff (p : Cell) := p.2-p.1

def crossCell (p : Cell×Cell) : Cell×Cell :=
  ((p.1.1,p.2.2),(p.2.1,p.1.2))

/-- Thirteen occupied cells, seven sums and distinct differences force all
three holes into one difference fibre. Its occupied fourth cell identifies
the translated diagonal. -/
theorem saturated_thirteen_cells {L R : Finset ℝ} {E : Finset Cell}
    (hL : L.card=4) (hR : R.card=4) (hE : E⊆L.product R) (h13 : E.card=13)
    (hs : (E.image csum).card≤7)
    (hd : ∀ p∈E, ∀ q∈E, cdiff p=cdiff q → p=q) :
    ∃ C : ℝ, ∃ e : Cell, e∈E ∧ cdiff e=C ∧
      R=L.image (fun a => a+C) ∧ (E.image csum).card=7 ∧
      ∀ p∈L.product R, p∈E ↔ cdiff p≠C ∨ p=e := by
  classical
  let A := L.product R
  let H := A\E
  let Q := coll E csum
  let F := coll A cdiff
  let HH := H.offDiag.filter fun p => cdiff p.1=cdiff p.2
  let HE := (H.product E).filter fun p => cdiff p.1=cdiff p.2
  let EH := (E.product H).filter fun p => cdiff p.1=cdiff p.2
  have hA : A.card=16 := by simp [A,hL,hR]
  have hH : H.card=3 := by
    have h := card_sdiff_add_card_eq_card hE
    change H.card+E.card=A.card at h
    omega
  have hQ : 12≤Q.card := by
    have h := collision_lower E csum
    change 2*E.card≤Q.card+2*(E.image csum).card at h
    omega
  have hQF : Q.card≤F.card := by
    apply card_le_card_of_injOn crossCell
    · intro p hp
      have h := mem_filter.mp (mem_coe.mp hp : p∈Q)
      have hn := mem_offDiag.mp h.1
      have hm1 := mem_product.mp (hE hn.1)
      have hm2 := mem_product.mp (hE hn.2.1)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_product.mpr ⟨hm1.1,hm2.2⟩,
        mem_product.mpr ⟨hm2.1,hm1.2⟩,?_⟩,?_⟩)
      · intro he
        apply hn.2.2
        have hfst : p.1.1=p.2.1 := by
          have hh := congrArg (fun z : Cell => z.1) he
          exact hh
        have hsnd : p.2.2=p.1.2 := by
          have hh := congrArg (fun z : Cell => z.2) he
          exact hh
        exact Prod.ext hfst hsnd.symm
      · simp only [crossCell,cdiff,csum] at h ⊢
        linarith [h.2]
    · intro p _ q _ he
      have h' := congrArg crossCell he
      simpa [crossCell] using h'
  have hcover : F⊆HH∪HE∪EH := by
    intro p hp
    have h := mem_filter.mp hp
    have hn := mem_offDiag.mp h.1
    by_cases h1 : p.1∈E
    · have h2 : p.2∉E := fun h2 => hn.2.2 (hd _ h1 _ h2 h.2)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1,mem_sdiff.mpr ⟨hn.2.1,h2⟩⟩,h.2⟩)
    · by_cases h2 : p.2∈E
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hn.1,h1⟩,h2⟩,h.2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_sdiff.mpr ⟨hn.1,h1⟩,mem_sdiff.mpr ⟨hn.2.1,h2⟩,hn.2.2⟩,h.2⟩))
  have hHH : HH.card≤6 := by
    have h := card_le_card (filter_subset (fun p => cdiff p.1=cdiff p.2) H.offDiag)
    rw [Finset.offDiag_card,hH] at h
    exact h
  have heInj : Set.InjOn (Prod.fst : Cell×Cell→Cell) HE := by
    intro p hp q hq he
    have hp' := mem_filter.mp (mem_coe.mp hp : p∈HE)
    have hq' := mem_filter.mp (mem_coe.mp hq : q∈HE)
    have pE := (mem_product.mp hp'.1).2
    have qE := (mem_product.mp hq'.1).2
    have eq : p.2=q.2 := hd _ pE _ qE (by rw [←hp'.2,he,hq'.2])
    exact Prod.ext he eq
  have hHEsub : HE.image Prod.fst ⊆ H := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp (mem_filter.mp hp).1).1
  have hHE : HE.card≤3 := by
    have h := card_le_card hHEsub
    rw [card_image_of_injOn heInj,hH] at h
    exact h
  have hEH : EH.card≤3 := by
    rw [←hH]
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      exact mem_coe.mpr ((mem_product.mp (mem_filter.mp (mem_coe.mp hp : p∈EH)).1).2)
    · intro p hp q hq he
      have hp' := mem_filter.mp (mem_coe.mp hp : p∈EH)
      have hq' := mem_filter.mp (mem_coe.mp hq : q∈EH)
      have eq : p.1=q.1 := hd _ (mem_product.mp hp'.1).1 _ (mem_product.mp hq'.1).1
        (by rw [hp'.2,he,←hq'.2])
      exact Prod.ext eq he
  have hF := card_le_card hcover
  have hU1 := card_union_le HH HE
  have hU2 := card_union_le (HH∪HE) EH
  have hHH' : HH.card=6 := by omega
  have hHE' : HE.card=3 := by omega
  have hHHeq : HH=H.offDiag :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [Finset.offDiag_card,hH,hHH'])
  have hHEeq : HE.image Prod.fst=H :=
    eq_of_subset_of_card_le hHEsub (by rw [card_image_of_injOn heInj,hH,hHE'])
  obtain ⟨h0,hh0⟩ := card_pos.mp (show 0<H.card by omega)
  have hh0' : h0∈HE.image Prod.fst := by rw [hHEeq]; exact hh0
  obtain ⟨p,hp,heq⟩ := mem_image.mp hh0'
  have hp' := mem_filter.mp hp
  let e := p.2
  let C := cdiff e
  have heE : e∈E := (mem_product.mp hp'.1).2
  have heH : e∉H := fun h => (mem_sdiff.mp h).2 heE
  have hsame : ∀ a∈H, cdiff a=C := by
    intro a ha
    by_cases h : a=h0
    · rw [h,←heq]
      exact hp'.2
    · have hm : (a,h0)∈HH := by
        rw [hHHeq]
        exact mem_offDiag.mpr ⟨ha,hh0,h⟩
      have hd' := (mem_filter.mp hm).2
      change cdiff a=cdiff h0 at hd'
      rw [hd',←heq]
      exact hp'.2
  let B := insert e H
  have hBc : B.card=4 := by rw [Finset.card_insert_of_notMem heH,hH]
  have hBsub : B⊆A := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hE heE
    · exact (mem_sdiff.mp ha).1
  have hBdiff : ∀ a∈B, cdiff a=C := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rfl
    · exact hsame a ha
  have hfst : B.image Prod.fst=L := by
    have hsub : B.image Prod.fst⊆L := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact (mem_product.mp (hBsub hp)).1
    have hinj : Set.InjOn (Prod.fst : Cell→ℝ) B := by
      intro p hp q hq he
      have pD := hBdiff p hp
      have qD := hBdiff q hq
      unfold cdiff at pD qD
      exact Prod.ext he (by linarith)
    exact eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj,hBc,hL])
  have hsnd : B.image Prod.snd=R := by
    have hsub : B.image Prod.snd⊆R := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact (mem_product.mp (hBsub hp)).2
    have hinj : Set.InjOn (Prod.snd : Cell→ℝ) B := by
      intro p hp q hq he
      have pD := hBdiff p hp
      have qD := hBdiff q hq
      unfold cdiff at pD qD
      exact Prod.ext (by linarith) he
    exact eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj,hBc,hR])
  have htranslate : R=L.image (fun a=>a+C) := by
    ext y
    constructor
    · intro hy
      rw [←hsnd] at hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      have h := hBdiff p hp
      exact mem_image.mpr ⟨p.1,(mem_product.mp (hBsub hp)).1,by unfold cdiff at h; linarith⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [←hfst] at hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      have h := hBdiff p hp
      have h' : p.1+C=p.2 := by unfold cdiff at h; linarith
      rw [h']
      exact (mem_product.mp (hBsub hp)).2
  have hsumExact : (E.image csum).card=7 := by
    have hlow := collision_lower E csum
    change 2*E.card≤Q.card+2*(E.image csum).card at hlow
    omega
  refine ⟨C,e,heE,rfl,htranslate,hsumExact,?_⟩
  intro p hp
  constructor
  · intro h
    by_cases he : cdiff p=C
    · exact Or.inr (hd p h e heE he)
    · exact Or.inl he
  · rintro (h|rfl)
    · by_contra hn
      exact h (hsame p (mem_sdiff.mpr ⟨hp,hn⟩))
    · exact heE


/-- Seven center forms consist of six unordered pair sums and one retained
diagonal. The finite indexing claims are kernel checked. -/
theorem mV_cases (k : Fin 4) (s : Fin 7) :
    (∃ i j : Fin 4, i≠j ∧ mV k s=va (uV i) (uV j)) ∨ mV k s=vm 2 (uV k) := by
  fin_cases s
  · exact Or.inl ⟨0,1,by decide,rfl⟩
  · exact Or.inl ⟨0,2,by decide,rfl⟩
  · exact Or.inl ⟨0,3,by decide,rfl⟩
  · exact Or.inl ⟨1,2,by decide,rfl⟩
  · exact Or.inl ⟨1,3,by decide,rfl⟩
  · exact Or.inl ⟨2,3,by decide,rfl⟩
  · exact Or.inr rfl

theorem mV_pair (k i j : Fin 4) (h : i≠j) :
    ∃ s : Fin 7, mV k s=va (uV i) (uV j) := by
  have H : ∀ k i j : Fin 4, i≠j → ∃ s : Fin 7, mV k s=va (uV i) (uV j) := by decide
  exact H k i j h

/-- The actual saturated three-band profile cannot contain two distinct
four-term rows in addition to the thirteen distinct single-step triples.
Every middle and outer mark is retained; the coefficient ledger is invoked
only after deriving the translate and exact seven-center inventory. -/
theorem saturated_profile_no_two_double (HT : PairTable)
    {L M R : Finset ℝ} {E : Finset Cell} {p q : Cell}
    (hL : L.card=4) (hM : M.card=7) (hR : R.card=4)
    (hE : E⊆L.product R) (h13 : E.card=13)
    (hsums : ∀ e∈E, csum e/2∈M)
    (hdiff : ∀ e∈E, ∀ e'∈E, cdiff e=cdiff e' → e=e')
    (hleft : ∀ a∈L, ∀ b∈M, a<b) (hright : ∀ b∈M, ∀ c∈R, b<c)
    (hp : p∈L.product R) (hq : q∈L.product R)
    (hp1 : (2*p.1+p.2)/3∈M) (hp2 : (p.1+2*p.2)/3∈M)
    (hq1 : (2*q.1+q.2)/3∈M) (hq2 : (q.1+2*q.2)/3∈M)
    (hd : cdiff p≠cdiff q)
    (hsteps : ∀ e∈E, 2*cdiff p≠3*cdiff e ∧ 2*cdiff q≠3*cdiff e) : False := by
  classical
  have hsumSub : E.image csum⊆M.image (fun z : ℝ => 2*z) := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨csum e/2,hsums e he,by ring⟩
  have hsumCard := card_le_card hsumSub
  have hMimg : (M.image (fun z : ℝ => 2*z)).card≤M.card := card_image_le
  obtain ⟨C,e,he,hcd,ht,hSum7,hchar⟩ := saturated_thirteen_cells hL hR hE h13 (by omega) hdiff
  let u := L.orderEmbOfFin hL
  have hu (i : Fin 4) : u i∈L := Finset.orderEmbOfFin_mem L hL i
  have huinj : Function.Injective u := u.injective
  have hLsurj (z : ℝ) (hz : z∈L) : ∃ i : Fin 4, u i=z := by
    rw [←Finset.image_orderEmbOfFin_univ L hL] at hz
    obtain ⟨i,_,hi⟩ := mem_image.mp hz
    exact ⟨i,hi⟩
  have hRmem (i : Fin 4) : u i+C∈R := by
    rw [ht]
    exact mem_image.mpr ⟨u i,hu i,rfl⟩
  have hRsurj (z : ℝ) (hz : z∈R) : ∃ i : Fin 4, u i+C=z := by
    rw [ht] at hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi⟩ := hLsurj a ha
    exact ⟨i,by rw [hi]⟩
  obtain ⟨k,hk⟩ := hLsurj e.1 (mem_product.mp (hE he)).1
  have hke : (u k,u k+C)=e := by
    apply Prod.ext hk
    change u k+C=e.2
    unfold cdiff at hcd
    linarith
  have cell_mem (i j : Fin 4) (hs : i≠j ∨ i=k) : (u i,u j+C)∈E := by
    apply (hchar _ (mem_product.mpr ⟨hu i,hRmem j⟩)).mpr
    by_cases h : i=j
    · have h' := hs.resolve_left (not_not_intro h)
      have hj : j=k := h.symm.trans h'
      rw [h',hj]
      exact Or.inr hke
    · left
      intro heq
      unfold cdiff at heq
      exact h (huinj (by linarith))
  let g : G := (u 1-u 0,u 2-u 1,u 3-u 2)
  have hg : posG g := by
    refine ⟨sub_pos.mpr (u.strictMono (by decide)),sub_pos.mpr (u.strictMono (by decide)),
      sub_pos.mpr (u.strictMono (by decide))⟩
  have evu (i : Fin 4) : ev (uV i) g=u i-u 0 := by
    fin_cases i <;> simp [uV,ev,g] <;> ring
  let mid : Fin 7→ℝ := fun s => (ev (mV k s) g+C+2*u 0)/2
  have center_mem (i j : Fin 4) (hs : i≠j ∨ i=k) :
      (u i+u j+C)/2∈M := by
    have h := hsums _ (cell_mem i j hs)
    unfold csum at h
    convert h using 1 <;> ring
  have hmid (s : Fin 7) : mid s∈M := by
    rcases mV_cases k s with ⟨i,j,hij,heq⟩ | heq
    · have h := center_mem i j (Or.inl hij)
      change (ev (mV k s) g+C+2*u 0)/2∈M
      rw [heq,ev_add,evu,evu]
      convert h using 1 <;> ring
    · have h := center_mem k k (Or.inr rfl)
      change (ev (mV k s) g+C+2*u 0)/2∈M
      rw [heq,ev_scale,evu]
      norm_num
      convert h using 1 <;> ring
  have center_index (i j : Fin 4) (hs : i≠j ∨ i=k) :
      ∃ s : Fin 7, mid s=(u i+u j+C)/2 := by
    by_cases h : i=j
    · have h' := hs.resolve_left (not_not_intro h)
      refine ⟨6,?_⟩
      dsimp [mid]
      have hj : j=k := h.symm.trans h'
      rw [show mV k 6=vm 2 (uV k) by rfl,ev_scale,evu,h',hj]
      push_cast
      ring
    · obtain ⟨s,hs⟩ := mV_pair k i j h
      refine ⟨s,?_⟩
      dsimp [mid]
      rw [hs,ev_add,evu,evu]
      ring
  let T : Finset ℝ := Finset.univ.image mid
  have hT : T⊆M := by
    intro y hy
    obtain ⟨s,_,rfl⟩ := mem_image.mp hy
    exact hmid s
  have hsumSub' : E.image csum⊆T.image (fun z : ℝ => 2*z) := by
    intro y hy
    obtain ⟨e',he',rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi⟩ := hLsurj e'.1 (mem_product.mp (hE he')).1
    obtain ⟨j,hj⟩ := hRsurj e'.2 (mem_product.mp (hE he')).2
    have hsel : i≠j ∨ i=k := by
      by_cases h : i=j
      · right
        have heq : cdiff e'=C := by unfold cdiff; rw [←hi,←hj,h]; ring
        have he' := hdiff e' he' e he (heq.trans hcd.symm)
        exact huinj (hi.trans ((congrArg Prod.fst he').trans hk.symm))
      · exact Or.inl h
    obtain ⟨s,hs⟩ := center_index i j hsel
    exact mem_image.mpr ⟨mid s,mem_image.mpr ⟨s,mem_univ _,rfl⟩,
      by rw [hs]; unfold csum; linarith⟩
  have hc1 := card_le_card hsumSub'
  have hc2 : (T.image (fun z : ℝ => 2*z)).card≤T.card := card_image_le
  have hTeq : T=M := eq_of_subset_of_card_le hT (by omega)
  have mid_surj (z : ℝ) (hz : z∈M) : ∃ s : Fin 7, mid s=z := by
    rw [←hTeq] at hz
    obtain ⟨s,_,hs⟩ := mem_image.mp hz
    exact ⟨s,hs⟩
  have hC : 0 < C := by
    have hl := hleft (u 0) (hu 0) (mid 0) (hmid 0)
    have hr := hright (mid 0) (hmid 0) (u 0+C) (hRmem 0)
    linarith
  have htrans : TranslatedData k g C := by
    refine ⟨hC,?_,?_⟩
    · intro s
      have hl := hleft (u 3) (hu 3) (mid s) (hmid s)
      have hr := hright (mid s) (hmid s) (u 0+C) (hRmem 0)
      dsimp [mid] at hl hr
      rw [evu]
      constructor <;> linarith
    · intro i j i' j' hs hs' hne hEq
      simp only [ev_sub,evu] at hEq
      have heq := hdiff _ (cell_mem i j hs) _ (cell_mem i' j' hs') (by unfold cdiff; dsimp; linarith)
      apply hne
      refine Prod.ext (huinj (congrArg Prod.fst heq)) (huinj ?_)
      have hh := congrArg Prod.snd heq
      dsimp at hh
      linarith
  have build (P : Cell) (hP : P∈L.product R)
      (hP1 : (2*P.1+P.2)/3∈M) (hP2 : (P.1+2*P.2)/3∈M)
      (hsep : ∀ z∈E, 2*cdiff P≠3*cdiff z) :
      ∃ c : Cand, DoubleData k g C c ∧ ev (gapV k c) g=cdiff P ∧
        u (ci c)=P.1 ∧ u (cj c)+C=P.2 := by
    obtain ⟨i,hi⟩ := hLsurj P.1 (mem_product.mp hP).1
    obtain ⟨j,hj⟩ := hRsurj P.2 (mem_product.mp hP).2
    obtain ⟨a,ha⟩ := mid_surj _ hP1
    obtain ⟨b,hb⟩ := mid_surj _ hP2
    have hm1 : ev (mV k a) g=2*((2*P.1+P.2)/3)-C-2*u 0 := by
      dsimp [mid] at ha
      linarith
    have hm2 : ev (mV k b) g=2*((P.1+2*P.2)/3)-C-2*u 0 := by
      dsimp [mid] at hb
      linarith
    let c : Cand := (i,j,a,b)
    have hC' : ev (cV k c) g=C := by
      simp only [cV,ci,cj,cm,c,ev_sub,ev_add,ev_scale,evu,hm1]
      norm_num
      linarith
    have hgap : ev (gapV k c) g=cdiff P := by
      rw [gapV,ev_add,hC',ev_sub,evu,evu]
      simp only [ci,cj,c,cdiff]
      linarith
    have hpos : P.1<P.2 := (hleft P.1 (mem_product.mp hP).1 (mid 0) (hmid 0)).trans
      (hright (mid 0) (hmid 0) P.2 (mem_product.mp hP).2)
    refine ⟨c,⟨?_,hC',?_,?_,?_⟩,hgap,hi,hj⟩
    · simp only [eqV,ci,cj,cm,cn,c,ev_sub,ev_add,ev_scale,evu,hm1,hm2]
      norm_num
      linarith
    · rw [hgap]
      exact sub_pos.mpr hpos
    · simp only [ordV,cm,cn,c,ev_sub,hm1,hm2]
      linarith
    · intro i j hs
      rw [hgap,ev_sub,evu,evu]
      have h := hsep _ (cell_mem i j hs)
      unfold cdiff at h
      dsimp at h
      intro hh
      unfold cdiff at hh
      apply h
      linarith
  obtain ⟨p',hp',hgapP,hpi,hpj⟩ := build p hp hp1 hp2 (fun e he => (hsteps e he).1)
  obtain ⟨q',hq',hgapQ,hqi,hqj⟩ := build q hq hq1 hq2 (fun e he => (hsteps e he).2)
  have hcell : ci p'≠ci q' ∨ cj p'≠cj q' := by
    by_contra! h
    apply hd
    unfold cdiff
    rw [←hpi,←hpj,←hqi,←hqj,h.1,h.2]
  exact translated_no_two_double HT hg htrans hp' hq' hcell (by rw [hgapP,hgapQ]; exact hd)

/-- A double-center row in the exact real full-window model. -/
def ActualDouble (x N : ℝ) (Pool : Finset ℝ) (d : ℝ) : Prop :=
  ∃ p : ℝ, ∃ U : Finset ℝ, ∃ a b : ℝ, FullRow x N d p U ∧ U.card≤6 ∧
    a∈U ∧ b∈U ∧ x+N<a ∧ b≤x+2*N ∧ d=b-a ∧ U⊆Pool

theorem actual_13_single_two_double_no_profile (HT : PairTable)
    {x N d1 d2 : ℝ} {Pool T : Finset ℝ}
    (hL : (Pool.filter fun a => a≤x+N).card=4)
    (hM : (Pool.filter fun b => x+N<b ∧ b≤x+2*N).card=7)
    (hR : (Pool.filter fun c => x+2*N<c).card=4)
    (h13 : T.card=13)
    (hSingle : ∀ d∈T, ∃ b∈Pool, x+N<b ∧ b≤x+2*N ∧
      b-d∈Pool ∧ b-d≤x+N ∧ b+d∈Pool ∧ x+2*N<b+d)
    (hD1 : ActualDouble x N Pool d1) (hD2 : ActualDouble x N Pool d2)
    (hd : d1≠d2) (hd1 : d1∉T) (hd2 : d2∉T) : False := by
  classical
  let L := Pool.filter fun a => a≤x+N
  let M := Pool.filter fun b => x+N<b ∧ b≤x+2*N
  let R := Pool.filter fun c => x+2*N<c
  let b : ℝ→ℝ := fun d => if h : d∈T then Classical.choose (hSingle d h) else 0
  have hB (d : ℝ) (hd : d∈T) : b d∈M ∧ b d-d∈L ∧ b d+d∈R := by
    have h := Classical.choose_spec (hSingle d hd)
    have he : b d=Classical.choose (hSingle d hd) := by simp [b,hd]
    rw [he]
    exact ⟨mem_filter.mpr ⟨h.1,h.2.1,h.2.2.1⟩,
      mem_filter.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩,
      mem_filter.mpr ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩
  let cell (d : ℝ) : Cell := (b d-d,b d+d)
  let E := T.image cell
  have hcell : ∀ d∈T, cell d∈L.product R := by
    intro d hd
    exact mem_product.mpr ⟨(hB d hd).2.1,(hB d hd).2.2⟩
  have hdiffCell (d : ℝ) : cdiff (cell d)=2*d := by unfold cdiff cell; ring
  have hE : E⊆L.product R := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact hcell d hd
  have hE13 : E.card=13 := by
    have hinj : Set.InjOn cell T := by
      intro d _ d' _ h
      have hh := congrArg cdiff h
      rw [hdiffCell,hdiffCell] at hh
      linarith
    rw [show E.card=T.card from card_image_of_injOn hinj,h13]
  have hsums : ∀ e∈E, csum e/2∈M := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    have he : csum (cell d)/2=b d := by unfold csum cell; ring
    rw [he]
    exact (hB d hd).1
  have hdiff : ∀ e∈E, ∀ e'∈E, cdiff e=cdiff e' → e=e' := by
    intro e he e' he' h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    obtain ⟨d',hd',rfl⟩ := mem_image.mp he'
    rw [hdiffCell,hdiffCell] at h
    rw [show d=d' by linarith]
  have hleft : ∀ a∈L, ∀ c∈M, a<c := by
    intro a ha c hc
    linarith [(mem_filter.mp ha).2,(mem_filter.mp hc).2.1]
  have hright : ∀ a∈M, ∀ c∈R, a<c := by
    intro a ha c hc
    linarith [(mem_filter.mp ha).2.2,(mem_filter.mp hc).2]
  have double_outer (d : ℝ) (h : ActualDouble x N Pool d) :
      ∃ p∈L.product R, (2*p.1+p.2)/3∈M ∧ (p.1+2*p.2)/3∈M ∧ cdiff p=3*d := by
    obtain ⟨p,U,a,b,W,hs,ha,hb,hlo,hhi,hgap,hsub⟩ := h
    have hab : a<b := by linarith [W.positive]
    have ho := middle_double_outer W hs ha hb hab hlo hhi hgap
    refine ⟨(2*a-b,2*b-a),mem_product.mpr ⟨mem_filter.mpr ⟨hsub ho.1,ho.2.1⟩,
      mem_filter.mpr ⟨hsub ho.2.2.1,ho.2.2.2⟩⟩,?_,?_,?_⟩
    · change (2*(2*a-b)+(2*b-a))/3∈M
      rw [show (2*(2*a-b)+(2*b-a))/3=a by ring]
      exact mem_filter.mpr ⟨hsub ha,hlo,by linarith⟩
    · change ((2*a-b)+2*(2*b-a))/3∈M
      rw [show ((2*a-b)+2*(2*b-a))/3=b by ring]
      exact mem_filter.mpr ⟨hsub hb,by linarith,hhi⟩
    · unfold cdiff; dsimp; linarith
  obtain ⟨p,hp,hp1,hp2,hpd⟩ := double_outer d1 hD1
  obtain ⟨q,hq,hq1,hq2,hqd⟩ := double_outer d2 hD2
  have hpq : cdiff p≠cdiff q := by rw [hpd,hqd]; intro h; exact hd (by linarith)
  have hsteps : ∀ e∈E, 2*cdiff p≠3*cdiff e ∧ 2*cdiff q≠3*cdiff e := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    rw [hdiffCell,hpd,hqd]
    constructor
    · intro h; apply hd1; rwa [show d1=d by linarith]
    · intro h; apply hd2; rwa [show d2=d by linarith]
  exact saturated_profile_no_two_double HT hL hM hR hE hE13 hsums hdiff hleft hright
    hp hq hp1 hp2 hq1 hq2 hpq hsteps

theorem nat_cast_filter_card (M : Finset ℕ) (p : ℝ→Prop) [DecidablePred p] :
    ((M.image (fun n : ℕ => (n:ℝ))).filter p).card =
      (M.filter fun n : ℕ => p (n:ℝ)).card := by
  classical
  have heq : (M.image (fun n : ℕ => (n:ℝ))).filter p =
      (M.filter fun n : ℕ => p (n:ℝ)).image (fun n : ℕ => (n:ℝ)) := by
    ext y
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨n,hn,rfl⟩,hp⟩
      exact ⟨n,⟨hn,hp⟩,rfl⟩
    · rintro ⟨n,⟨hn,hp⟩,rfl⟩
      exact ⟨⟨n,hn,rfl⟩,hp⟩
  rw [heq]
  exact card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)

/-- Consumer for the exact natural WindowAnchor fields, using the already
extracted center-single triples and actual middle-double divisibility data.
No extra copies of MiddleBand's center-single extraction proof are needed. -/
theorem nat_window_13_single_two_double_no_profile (HT : PairTable)
    {x : ℝ} {N d1 d2 : ℕ} {S Pool T : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈Pool ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (hL : (Pool.filter fun a : ℕ => (a:ℝ)≤x+N).card=4)
    (hM : (Pool.filter fun b : ℕ => x+N<(b:ℝ) ∧ (b:ℝ)≤x+2*N).card=7)
    (hR : (Pool.filter fun c : ℕ => x+2*N<(c:ℝ)).card=4)
    (h13 : T.card=13)
    (hSingle : ∀ d∈T, ∃ b∈Pool, d≤b ∧ x+N<(b:ℝ) ∧ (b:ℝ)≤x+2*N ∧
      b-d∈Pool ∧ ((b-d:ℕ):ℝ)≤x+N ∧ b+d∈Pool ∧ x+2*N<((b+d:ℕ):ℝ))
    (hdS1 : d1∈S) (hdS2 : d2∈S)
    (hD1 : ∃ a∈Pool, ∃ b∈Pool, d1∣a ∧ d1∣b ∧ a+d1=b ∧
      x+N<(a:ℝ) ∧ (b:ℝ)≤x+2*N ∧ (Pool.filter fun m => d1∣m).card≤6)
    (hD2 : ∃ a∈Pool, ∃ b∈Pool, d2∣a ∧ d2∣b ∧ a+d2=b ∧
      x+N<(a:ℝ) ∧ (b:ℝ)≤x+2*N ∧ (Pool.filter fun m => d2∣m).card≤6)
    (hd : d1≠d2) (hd1 : d1∉T) (hd2 : d2∉T) : False := by
  classical
  let A := Pool.image (fun n : ℕ => (n:ℝ))
  let B := T.image (fun n : ℕ => (n:ℝ))
  have hL' : (A.filter fun a => a≤x+N).card=4 := by
    change ((Pool.image (fun n : ℕ => (n:ℝ))).filter _).card=4
    rw [nat_cast_filter_card]
    exact hL
  have hM' : (A.filter fun b => x+N<b ∧ b≤x+2*N).card=7 := by
    change ((Pool.image (fun n : ℕ => (n:ℝ))).filter _).card=7
    rw [nat_cast_filter_card]
    exact hM
  have hR' : (A.filter fun c => x+2*N<c).card=4 := by
    change ((Pool.image (fun n : ℕ => (n:ℝ))).filter _).card=4
    rw [nat_cast_filter_card]
    exact hR
  have hB : B.card=13 := by
    have he : B.card=T.card := card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)
    omega
  have hmem (a : ℕ) (ha : a∈Pool) : (a:ℝ)∈A := mem_image.mpr ⟨a,ha,rfl⟩
  have hSingle' : ∀ d∈B, ∃ b∈A, x+N<b ∧ b≤x+2*N ∧
      b-d∈A ∧ b-d≤x+N ∧ b+d∈A ∧ x+2*N<b+d := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    obtain ⟨b,hb,hjle,hlo,hhi,hLmem,hLhi,hRmem,hRlo⟩ := hSingle j hj
    have hc : ((b-j:ℕ):ℝ)=(b:ℝ)-j := Nat.cast_sub hjle
    have hc' : ((b+j:ℕ):ℝ)=(b:ℝ)+j := Nat.cast_add _ _
    refine ⟨(b:ℝ),hmem b hb,hlo,hhi,?_,?_,?_,?_⟩
    · rw [←hc]; exact hmem _ hLmem
    · rw [←hc]; exact hLhi
    · rw [←hc']; exact hmem _ hRmem
    · rw [←hc']; exact hRlo
  have hdouble (d : ℕ) (hd : d∈S)
      (h : ∃ a∈Pool, ∃ b∈Pool, d∣a ∧ d∣b ∧ a+d=b ∧
        x+N<(a:ℝ) ∧ (b:ℝ)≤x+2*N ∧ (Pool.filter fun m => d∣m).card≤6) :
      ActualDouble x N A (d:ℝ) := by
    obtain ⟨a,ha,b,hb,hda,hdb,hgap,hlo,hhi,hsize⟩ := h
    refine ⟨0,castNatRow Pool d,(a:ℝ),(b:ℝ),castNatRow_full hx hd steps marks,?_,?_,?_,hlo,hhi,?_,
      castNatRow_subset Pool d⟩
    · rw [castNatRow_card]; exact hsize
    · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hda⟩,rfl⟩
    · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hdb⟩,rfl⟩
    · have h : (a:ℝ)+d=b := by exact_mod_cast hgap
      linarith
  have h1 : (d1:ℝ)∉B := by
    intro h
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    have he' : d=d1 := by exact_mod_cast he
    exact hd1 (he' ▸ hd)
  have h2 : (d2:ℝ)∉B := by
    intro h
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    have he' : d=d2 := by exact_mod_cast he
    exact hd2 (he' ▸ hd)
  exact actual_13_single_two_double_no_profile HT hL' hM' hR' hB hSingle'
    (hdouble d1 hdS1 hD1) (hdouble d2 hdS2 hD2) (by exact_mod_cast hd) h1 h2

#print axioms proportional_zero
#print axioms cross_parallel
#print axioms sat_pruned
#print axioms sat_cross_ray
#print axioms pairBad_no_sat
#print axioms no_ordered_pair_sat
#print axioms translated_no_two_double
#print axioms collision_lower
#print axioms saturated_thirteen_cells
#print axioms saturated_profile_no_two_double
#print axioms actual_13_single_two_double_no_profile
#print axioms nat_cast_filter_card
#print axioms nat_window_13_single_two_double_no_profile
end Tyler650.Mixed13
