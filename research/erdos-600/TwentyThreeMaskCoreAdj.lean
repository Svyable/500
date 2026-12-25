import TwentyThreeMaskLedger

namespace Erdos600
namespace TwentyThreeMaskTransport
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

/-- The four canonical within-neighborhood adjacency matrices, row masks
ordered X then S. The finite relation is checked below, not presumed. -/
def coreNeighbors : List (List Nat) :=
  [[3840,3648,3264,2496,960,1920,30,60,57,51,39,15],[3840,3648,3264,3456,960,960,54,60,57,51,15,15],[3840,3648,3712,2496,960,1472,58,60,57,23,39,15],[3840,3840,3264,3264,960,960,60,60,51,51,15,15]]

/-- Numeric core entries are derived from the missing row patterns. -/
theorem core_neighbor_table : ∀ k : Fin 4, ∀ i j : Fin 12,
    bit ((((coreNeighbors[k.val]?).getD [])[i.val]?).getD 0) j.val =
      (if i.val<6 ∧ j.val<6 then 0
      else if i.val≥6 ∧ j.val≥6 then 0
      else if i.val<6 then 1-bit ((((canonical[k.val]?).getD [])[i.val]?).getD 0) (j.val-6)
      else 1-bit ((((canonical[k.val]?).getD [])[j.val]?).getD 0) (i.val-6)) := by decide

private theorem degree_zero_absent {A : List V} {x y : V}
    (h : deg G A x=0) (hy : y∈A) : ¬G x y := by
  intro e
  have no := List.countP_eq_zero.mp
    (show A.countP (fun z=>decide (G x z))=0 from h)
  simpa [e] using no y hy

/-- Each side of the actual normalized core is independent. -/
theorem actual_core_independence (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) :
    (∀ x∈f.X, ∀ y∈f.X, ¬G x y) ∧
    (∀ x∈f.S, ∀ y∈f.S, ¬G x y) := by
  have h := high_six_neighborhood (G := G) len nd sym old f.high_saturation f.v
    f.center_degree f.center_six
  constructor
  · intro x hx y hy
    exact degree_zero_absent
      (h.2.2.1 x (f.x_perm.mem_iff.mpr hx)).1 (f.x_perm.mem_iff.mpr hy)
  · intro x hx y hy
    exact degree_zero_absent
      (h.2.2.2 x (f.s_perm.mem_iff.mp hx)).2 (f.s_perm.mem_iff.mp hy)

def coreVertex (f : Roster G L) (i : Fin 12) : V :=
  f.N.get ⟨i.val,by rw [f.n_len];exact i.isLt⟩

theorem coreVertex_x (f : Roster G L) (i : Fin 12) (hi : i.val<6) :
    coreVertex f i=f.X.get ⟨i.val,by rw [f.nx];exact hi⟩ := by
  unfold coreVertex Roster.N
  simp [List.getElem_append_left,f.nx,hi]

theorem coreVertex_s (f : Roster G L) (i : Fin 12) (hi : 6≤i.val) :
    coreVertex f i=f.S.get ⟨i.val-6,by rw [f.ns];have := i.isLt;omega⟩ := by
  unfold coreVertex Roster.N
  simp [List.getElem_append_right,f.nx,hi]

/-- The actual cross incidence is exactly the canonical row bit. -/
theorem canonical_cross_bit (f : Roster G L) (i j : Fin 6) :
    bit ((((canonical[f.k.val]?).getD [])[i.val]?).getD 0) j.val =
      boolNum (decide (¬G (f.X.get ⟨i.val,by rw [f.nx];exact i.isLt⟩)
        (f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩))) := by
  have h := congrArg (fun l : List Nat=>l[i.val]?.getD 0) f.canonical_rows
  simp [List.getElem?_map,List.getElem?_eq_getElem,f.nx,i.isLt] at h
  rw [←h]
  have a := missing_bit G f.S (f.X.get ⟨i.val,by rw [f.nx];exact i.isLt⟩)
    f.ns j.val j.isLt
  simpa [boolNum] using a

/-- Genuine normalized core adjacency equals the finite twelve-bit table. -/
theorem core_adj_bit (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (i j : Fin 12) :
    bit ((((coreNeighbors[f.k.val]?).getD [])[i.val]?).getD 0) j.val =
      boolNum (decide (G (coreVertex f i) (coreVertex f j))) := by
  have ind := actual_core_independence f len nd sym old
  have table := core_neighbor_table f.k i j
  by_cases hi : i.val<6
  · by_cases hj : j.val<6
    · rw [table,if_pos ⟨hi,hj⟩,coreVertex_x f i hi,coreVertex_x f j hj]
      let x := f.X.get ⟨i.val,by rw [f.nx];exact hi⟩
      let y := f.X.get ⟨j.val,by rw [f.nx];exact hj⟩
      change 0=boolNum (decide (G x y))
      have ne : ¬G x y := ind.1 x (List.get_mem _ _) y (List.get_mem _ _)
      simp [boolNum,ne]
    have hj' : 6≤j.val := by omega
    have hi' : ¬6≤i.val := by omega
    rw [table,if_neg (fun h=>hj h.2),if_neg (fun h=>hi' h.1),if_pos hi,
      coreVertex_x f i hi,coreVertex_s f j hj']
    have q := canonical_cross_bit f ⟨i.val,hi⟩ ⟨j.val-6,by have := j.isLt;omega⟩
    rw [q]
    let x := f.X.get ⟨i.val,by rw [f.nx];exact hi⟩
    let z := f.S.get ⟨j.val-6,by rw [f.ns];have := j.isLt;omega⟩
    change 1 - boolNum (decide (¬G x z)) = boolNum (decide (G x z))
    by_cases e : G x z <;> simp [boolNum,e]
  have hi' : 6≤i.val := by omega
  by_cases hj : j.val<6
  · have hj' : ¬6≤j.val := by omega
    rw [table,if_neg (fun h=>hi h.1),if_neg (fun h=>hj' h.2),if_neg hi,
      coreVertex_s f i hi',coreVertex_x f j hj]
    have q := canonical_cross_bit f ⟨j.val,hj⟩ ⟨i.val-6,by have := i.isLt;omega⟩
    rw [q]
    let x := f.X.get ⟨j.val,by rw [f.nx];exact hj⟩
    let z := f.S.get ⟨i.val-6,by rw [f.ns];have := i.isLt;omega⟩
    change 1 - boolNum (decide (¬G x z)) = boolNum (decide (G z x))
    by_cases e : G x z
    · simp [boolNum,e,sym e]
    · have ne : ¬G z x := fun p=>e (sym p)
      simp [boolNum,e,ne]
  have hj' : 6≤j.val := by omega
  rw [table,if_neg (fun h=>hi h.1),if_pos ⟨hi',hj'⟩,
    coreVertex_s f i hi',coreVertex_s f j hj']
  let x := f.S.get ⟨i.val-6,by rw [f.ns];have := i.isLt;omega⟩
  let y := f.S.get ⟨j.val-6,by rw [f.ns];have := j.isLt;omega⟩
  change 0=boolNum (decide (G x y))
  have ne : ¬G x y := ind.2 x (List.get_mem _ _) y (List.get_mem _ _)
  simp [boolNum,ne]

/-- The shared neighborhood of an outside vertex and a core vertex
has exactly the population of the corresponding numeric mask. -/
theorem core_page_pop (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (x : V) (i : Fin 12) :
    popN 12 (((coreNeighbors[f.k.val]?).getD [])[i.val]?.getD 0 &&&
      (4095 ^^^ rowMask f x))=Lower.pg G f.N x (coreVertex f i) := by
  let z := coreVertex f i
  let cm := (((coreNeighbors[f.k.val]?).getD [])[i.val]?.getD 0)
  let bs := f.N.map (fun w=>decide (Page G x z w))
  have hlen : bs.length=12 := by simp [bs,f.n_len]
  have p := popN_from_bits bs (cm &&& (4095 ^^^ rowMask f x)) (by
    intro j hj
    have hj' : j<12 := by omega
    have h1 := rowMask_bit f x j hj'
    have h2 := core_adj_bit f len nd sym old i ⟨j,hj'⟩
    change bit cm j=boolNum (decide (G z (f.N.get ⟨j,by rw [f.n_len];exact hj'⟩))) at h2
    have c : Nat.testBit 4095 j=true := by
      have h := Nat.testBit_two_pow_sub_one 12 j
      rw [show (2:Nat)^12-1=4095 by decide,show decide (j<12)=true by simp [hj']] at h
      exact h
    rw [bit_bool,Nat.testBit_and,Nat.testBit_xor,c]
    rw [bit_bool] at h1 h2
    have b1 := boolNum_inj _ _ h1
    have b2 := boolNum_inj _ _ h2
    rw [b1,b2]
    simp [bs,List.getElem?_map,List.getElem?_eq_getElem,f.n_len,hj',Page,Bool.and_comm])
  rw [hlen] at p
  change popN 12 (cm &&& (4095 ^^^ rowMask f x))=_
  rw [p]
  have count (A : List V) : (A.map (fun w=>decide (Page G x z w))).countP id=Lower.pg G A x z := by
    induction A with
    | nil => rfl
    | cons w ws ih =>
      by_cases e : Page G x z w <;>
        simp [Lower.pg,Lower.cnt,List.countP_cons,e] at ih ⊢ <;> omega
  exact count f.N

/-- For high-high outside adjacency the shared high-neighborhood bits
must vanish, because any common high vertex would be a fifth page. -/
theorem core_common_x_zero (f : Roster G L) (x y : V)
    (h : Lower.pg G f.X x y=0) :
    (4095 ^^^ (rowMask f x ||| rowMask f y))%64=0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow]
  by_cases hj : j<6
  · simp only [show decide (j<6)=true by simp [hj],Bool.and_true,Bool.true_and,Nat.testBit_zero]
    have hx := rowMask_bit f x j (by omega)
    have hy := rowMask_bit f y j (by omega)
    let i : Fin 12 := ⟨j,by omega⟩
    have xx := coreVertex_x f i hj
    change f.N.get ⟨j,by rw [f.n_len];omega⟩=f.X.get ⟨j,by rw [f.nx];exact hj⟩ at xx
    rw [xx,bit_bool] at hx hy
    have b1 := boolNum_inj _ _ hx
    have b2 := boolNum_inj _ _ hy
    rw [Nat.testBit_xor,Nat.testBit_or,b1,b2]
    have c' : Nat.testBit 4095 j=true := by
      have ht := Nat.testBit_two_pow_sub_one 12 j
      rw [show (2:Nat)^12-1=4095 by decide,show decide (j<12)=true by simp [show j<12 by omega]] at ht
      exact ht
    rw [c']
    have no := List.countP_eq_zero.mp
      (show f.X.countP (fun w=>decide (Page G x y w))=0 from h)
    have z := no _ (List.get_mem f.X ⟨j,by rw [f.nx];exact hj⟩)
    let w := f.X.get ⟨j,by rw [f.nx];exact hj⟩
    change ¬(decide (Page G x y w)=true) at z
    have zr : Nat.testBit 0 j=false := by simp [Nat.testBit_to_div_mod]
    rw [zr]
    change (Bool.xor true (decide (¬G x w) || decide (¬G y w))) = false
    by_cases e1 : G x w <;> by_cases e2 : G y w <;> simp [Page,e1,e2] at z ⊢
  · simp [hj]

/-- The actual allowable-edge ledger really implies the executable
compatibility predicate used by the finite checker. -/
theorem actual_allowedEdge (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (s : Scenario) (hs : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (x y : V) (h : f.allowed x y) (hh : Bool)
    (hhigh : hh=true →12≤deg G L x ∧ 12≤deg G L y) :
    allowedEdge s (rowMask f x) (rowMask f y) hh=true := by
  unfold allowedEdge
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [rowMask_common]
    exact h.2.1
  · cases hh with
    | false => rfl
    | true =>
      have high := hhigh rfl
      have z := core_common_x_zero f x y (h.2.2.1 high.1 high.2)
      simp [z]
  · apply List.all_eq_true.mpr
    intro j hj
    have hj' : j<12 := List.mem_range.mp hj
    let i : Fin 12 := ⟨j,hj'⟩
    by_cases p : Page G x y (coreVertex f i)
    · have q := h.2.2.2 (coreVertex f i) (List.get_mem _ _) p
      have a := core_page_pop f len nd sym old x i
      have b := core_page_pop f len nd sym old y i
      simp [hs,i,a,b,q.1,q.2]
    · have hx := rowMask_bit f x j hj'
      have hy := rowMask_bit f y j hj'
      change bit (rowMask f x) j=boolNum (decide (¬G x (coreVertex f i))) at hx
      change bit (rowMask f y) j=boolNum (decide (¬G y (coreVertex f i))) at hy
      rw [bit_bool] at hx hy
      have b1 := boolNum_inj _ _ hx
      have b2 := boolNum_inj _ _ hy
      have c : Nat.testBit 4095 j=true := by
        have ht := Nat.testBit_two_pow_sub_one 12 j
        rw [show (2:Nat)^12-1=4095 by decide,show decide (j<12)=true by simp [show j<12 by omega]] at ht
        exact ht
      have zero : bit (4095 ^^^ (rowMask f x ||| rowMask f y)) j=0 := by
        rw [bit_bool,Nat.testBit_xor,Nat.testBit_or,c,b1,b2]
        by_cases e1 : G x (coreVertex f i) <;> by_cases e2 : G y (coreVertex f i) <;>
          simp [Page,e1,e2,boolNum] at p ⊢
      simp [zero]

/-- The ordinary-column overlap test is an actual consequence of page
saturation whenever the marked special column contains every degree-ten
neighbor. -/
theorem actual_ordinaryOK (f : Roster G L) (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (s : Scenario) (hs : s.missing=(canonical[f.k.val]?).getD [])
    (hspecial : ∀ j : Fin 6,j.val≠s.special →
      deg G L (f.S.get ⟨j.val,by rw [f.ns];exact j.isLt⟩)=11)
    (w : V) (hw : w∈f.O) : ordinaryOK s (rowMask f w)=true := by
  unfold ordinaryOK
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases eq : j=s.special
  · simp [eq]
  let x := f.X.get ⟨i,by rw [f.nx];exact hi'⟩
  let z := f.S.get ⟨j,by rw [f.ns];exact hj'⟩
  have a := canonical_cross_bit f ⟨i,hi'⟩ ⟨j,hj'⟩
  have b := rowMask_bit f w i (by omega)
  have xx := coreVertex_x f ⟨i,by omega⟩ hi'
  change bit ((((canonical[f.k.val]?).getD [])[i]?).getD 0) j=boolNum (decide (¬G x z)) at a
  change bit (rowMask f w) i=boolNum (decide (¬G w (coreVertex f ⟨i,by omega⟩))) at b
  rw [xx] at b
  change bit (rowMask f w) i=boolNum (decide (¬G w x)) at b
  have cz : coreVertex f ⟨6+j,by omega⟩=z := by
    have hh : 6≤(⟨6+j,by omega⟩ : Fin 12).val := by simp
    rw [coreVertex_s f _ hh]
    congr 1
    apply Fin.ext
    simp
    omega
  have c := rowMask_bit f w (6+j) (by omega)
  change bit (rowMask f w) (6+j)=boolNum (decide (¬G w (coreVertex f ⟨6+j,by omega⟩))) at c
  rw [cz] at c
  rw [hs,a,b,c]
  by_cases e : G x z
  · have q := (f.overlap_bill len nd sym old (List.get_mem _ _) (List.get_mem _ _) e).1
      (hspecial ⟨j,hj'⟩ eq)
    by_cases ex : G w x
    · simp [eq,e,ex,boolNum]
    by_cases ez : G w z
    · simp [eq,e,ex,ez,boolNum]
    exfalso
    change (part f.O (fun u=>¬G x u ∧ ¬G z u)).length=0 at q
    have hm : w∈part f.O (fun u=>¬G x u ∧ ¬G z u) :=
      part_mem.mpr ⟨hw,fun h=>ex (sym h),fun h=>ez (sym h)⟩
    have hne : (part f.O (fun u=>¬G x u ∧ ¬G z u)).length>0 := by
      cases h : part f.O (fun u=>¬G x u ∧ ¬G z u) with
      | nil => simp [h] at hm
      | cons _ _ => simp
    omega
  · simp [eq,e,boolNum]

#print axioms actual_ordinaryOK
#print axioms actual_allowedEdge
#print axioms core_common_x_zero
#print axioms core_page_pop
#print axioms core_neighbor_table
#print axioms actual_core_independence
#print axioms canonical_cross_bit
#print axioms core_adj_bit

end
end Erdos600.TwentyThreeMaskTransport
