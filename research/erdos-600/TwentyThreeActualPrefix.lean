import TwentyThreeTypeFit
import TwentyThreeFinitePrefix

namespace Erdos600
namespace TwentyThreeActualPrefix
open Classical Seventeen TwentyThree TwentyThreeMasks TwentyThreeCycle TwentyThreeFinite
open TwentyThreeRoster TwentyThreeMaskTransport TwentyThreeOrdered TwentyThreeLayout TwentyThreeTypeFit
noncomputable section
variable {V : Type} {G : V→V→Prop} {L : List V}

def globalKey (f : Roster G L) (w : V) : Nat :=
  (12-deg G L w)*409600+key f w

private theorem high_d (f : Roster G L) {w : V} (h : w∈R' f) :
    deg G L w=12 := by
  have hw := (f.r_mem w).mp ((r_perm f).mem_iff.mp h)
  exact (f.high_degrees w (part_mem.mpr ⟨hw.1,hw.2.1⟩)).1

private theorem low_d (f : Roster G L) {w : V} (h : w∈T' f) :
    deg G L w=10 ∨ deg G L w=11 := by
  have hw := (f.t_mem w).mp ((t_perm f).mem_iff.mp h)
  exact f.low_degrees w (part_mem.mpr ⟨hw.1,hw.2.1⟩)

private theorem low_global (f : Roster G L) {w : V} (h : w∈T' f) :
    globalKey f w=409600+lowKey f w := by
  rcases low_d f h with e|e <;> simp [globalKey,lowKey,e] <;> omega

/-- Sort by degree class first, then by miss type, then by exact mask.
The existing high/low sort realizes this global ordering. -/
theorem global_sorted (f : Roster G L) :
    (O' f).Pairwise (fun x y=>globalKey f x≤globalKey f y) := by
  unfold O'
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · exact List.Pairwise.imp_of_mem (fun {x y} hx hy h=>by
      simpa [globalKey,high_d f hx,high_d f hy] using h) (r_sorted f)
  · exact List.Pairwise.imp_of_mem (fun {x y} hx hy h=>by
      rw [low_global f hx,low_global f hy]
      omega) (t_sorted f)
  · intro x hx y hy
    have a := key_bound f x
    have b := high_d f hx
    rw [low_global f hy]
    simp [globalKey,b]
    omega

/-- The actual special-column paired-miss count is at most one. -/
theorem actual_overlap (f : Roster G L) (lay : Layout f)
    (s : Scenario) (hsS : s.special=lay.special)
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (len : L.length=23) (nd : L.Nodup)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (special : s.special≠6) (j : Nat) (hj : j<6) :
    overlap s (rows f) j≤1 := by
  have hs : s.special<6 := by
    rcases lay.special_range with a|a|a <;> omega
  let i : Fin 12 := ⟨j,by omega⟩
  let k : Fin 12 := ⟨6+s.special,by omega⟩
  let x := f.X.get ⟨j,by rw [f.nx];exact hj⟩
  let z := f.S.get ⟨s.special,by rw [f.ns];exact hs⟩
  have xi : coreVertex f i=x := coreVertex_x f i hj
  have zk : coreVertex f k=z := by
    rw [coreVertex_s f k (by change 6≤6+s.special;omega)]
    congr 1
    apply Fin.ext
    simp [k]
    omega
  have b := core_adj_bit f len nd sym old k i
  rw [xi,zk] at b
  change bit (((coreNeighbors[f.k.val]?).getD [])[6+s.special]?.getD 0) j=
    boolNum (decide (G z x)) at b
  unfold overlap rows
  rw [List.filter_map,hsN,b]
  by_cases edge : G z x
  · have e := sym edge
    have bill := (f.overlap_bill len nd sym old (List.get_mem _ _) (List.get_mem _ _) e).2
    have eq : ((O' f).filter ((fun m=>decide (bit m j=1) &&
      decide (bit m (6+s.special)=1) && decide (boolNum (decide (G z x))=1)) ∘ rowMask f)).length=
      (part (O' f) (fun w=>¬G x w ∧ ¬G z w)).length := by
      simp only [part,Function.comp_def]
      apply congrArg List.length
      apply List.filter_congr
      intro w hw
      have a := rowMask_bit f w j i.isLt
      have c := rowMask_bit f w (6+s.special) k.isLt
      change bit (rowMask f w) j=boolNum (decide (¬G w (coreVertex f i))) at a
      change bit (rowMask f w) (6+s.special)=boolNum (decide (¬G w (coreVertex f k))) at c
      rw [xi] at a
      rw [zk] at c
      rw [a,c]
      by_cases ex : G w x <;> by_cases ez : G w z
      · simp [boolNum,ex,ez,edge,sym ex,sym ez]
      · have nz : ¬G z w := fun h=>ez (sym h)
        simp [boolNum,ex,ez,edge,sym ex,nz]
      · have nx : ¬G x w := fun h=>ex (sym h)
        simp [boolNum,ex,ez,edge,nx,sym ez]
      · have nx : ¬G x w := fun h=>ex (sym h)
        have nz : ¬G z w := fun h=>ez (sym h)
        simp [boolNum,ex,ez,edge,nx,nz]
    rw [List.length_map,eq]
    rw [part_count_transport ((o_perm f).nodup_iff.mpr (f.o_nd nd)) (f.o_nd nd)
      (fun _=> (o_perm f).mem_iff)]
    exact bill
  · simp [boolNum,edge]

/-- The tie pruner follows from the globally sorted actual row roster:
equal flags and equal miss types can only be in increasing mask order. -/
theorem actual_tie (f : Roster G L) (lay : Layout f) (s : Scenario)
    (hsR : s.R=f.R.length) (hsS : s.special=lay.special) (nd : L.Nodup)
    (a b : List Nat) (eq : rows f=a++b) :
    (if a.length≤1 then true else
      let i := a.length-1
      if flag s (i-1)=flag s i ∧ ((a++b).map rowType)[i-1]?.getD 0=((a++b).map rowType)[i]?.getD 0 then
        decide (a[i-1]?.getD 0≤a[i]?.getD 0)
      else true)=true := by
  by_cases small : a.length≤1
  · simp [small]
  rw [if_neg small]
  let j := a.length-1
  let i := j-1
  have aLen : a.length≤(O' f).length := by
    have h := congrArg List.length eq
    simp [rows] at h
    omega
  have ij : i<j := by unfold i j;omega
  have hi : i<a.length := by unfold i j;omega
  have hj : j<a.length := by unfold j;omega
  let I : Fin (O' f).length := ⟨i,by omega⟩
  let J : Fin (O' f).length := ⟨j,by omega⟩
  have hI : a[i]?.getD 0=rowMask f ((O' f).get I) := by
    rw [←mask_get f I]
    change a[i]?.getD 0=(rows f)[i]?.getD 0
    rw [eq,List.getElem?_append_left hi]
  have hJ : a[j]?.getD 0=rowMask f ((O' f).get J) := by
    rw [←mask_get f J]
    change a[j]?.getD 0=(rows f)[j]?.getD 0
    rw [eq,List.getElem?_append_left hj]
  have order : globalKey f ((O' f).get I)≤globalKey f ((O' f).get J) :=
    pairwise_index (O' f) (global_sorted f) i j I.isLt J.isLt ij
  change (if flag s i=flag s j ∧ ((a++b).map rowType)[i]?.getD 0=((a++b).map rowType)[j]?.getD 0 then
        decide (a[i]?.getD 0≤a[j]?.getD 0) else true)=true
  by_cases tie : flag s i=flag s j ∧ ((a++b).map rowType)[i]?.getD 0=((a++b).map rowType)[j]?.getD 0
  · rw [if_pos tie]
    have di := degree_flag f lay s hsR hsS nd I
    have dj := degree_flag f lay s hsR hsS nd J
    change deg G L ((O' f).get I)+flag s i=12 at di
    change deg G L ((O' f).get J)+flag s j=12 at dj
    have d : deg G L ((O' f).get I)=deg G L ((O' f).get J) := by omega
    unfold globalKey at order
    rw [d] at order
    have keyle : key f ((O' f).get I)≤key f ((O' f).get J) := by omega
    have te := tie.2
    rw [←eq] at te
    change (types f)[I.val]?.getD 0=(types f)[J.val]?.getD 0 at te
    rw [type_get f I,type_get f J] at te
    rw [hI,hJ]
    exact decide_eq_true_eq.mpr ((key_mono f _ _ keyle).2 te)
  · simp [tie]

/-- Every prefix of every actual graph-derived row roster satisfies
the executable branch pruning tests. -/
theorem actual_partialOK (f : Roster G L) (lay : Layout f) (s : Scenario)
    (hsR : s.R=f.R.length) (hsS : s.special=lay.special)
    (hsN : s.neighbors=(coreNeighbors[f.k.val]?).getD [])
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y)
    (a b : List Nat) (eq : rows f=a++b) :
    partialOK s (types f) a=true := by
  unfold types
  rw [eq]
  apply prefix_pruning s a b
  · intro j hj
    rw [←eq]
    exact decide_eq_true_eq.mp (List.all_eq_true.mp
      (actual_column_exact f lay s hsS len nd all irr sym old) j (List.mem_range.mpr hj))
  · intro j hj
    rw [←eq]
    exact (actual_high_column_bounds f s hsR len nd all irr sym old
      ⟨j,hj⟩).2
  · intro sp j hj
    rw [←eq]
    exact actual_overlap f lay s hsS hsN len nd sym old sp j hj
  · exact actual_tie f lay s hsR hsS nd a b eq

/-- Exactly the finite evidence needed to rule out an actual
normalized layout. Nothing about the existence of such evidence is
assumed in the underlying graph-to-mask transport. -/
structure CaseCertificate (f : Roster G L) (lay : Layout f) where
  s : Scenario
  candidates : List (List Nat)
  r_eq : s.R=f.R.length
  special_eq : s.special=lay.special
  missing_eq : s.missing=(TwentyThreeCycle.canonical[f.k.val]?).getD []
  neighbor_eq : s.neighbors=(coreNeighbors[f.k.val]?).getD []
  matching : matchingTables s=true
  type_fit : fitTable s=true
  cover : (profiles s).all (fun p=>candidates.contains p)=true
  closed : candidates.all (fun p=>!(explore s p p []))=true

/-- A concrete finite certificate eliminates the actual graph, using
all graph-derived profile, prefix, and terminal contracts. -/
theorem no_actual_case (f : Roster G L) (lay : Layout f) (c : CaseCertificate f lay)
    (len : L.length=23) (nd : L.Nodup) (all : ∀ x,x∈L) (irr : ∀ x,¬G x x)
    (sym : ∀ {x y},G x y→G y x) (old : ∀ x y,G x y→Book G 4 x y) : False :=
  no_checked_model c.s c.candidates (types f) (rows f) c.cover c.closed
    (actual_profile_member f lay c.s c.r_eq c.special_eq c.missing_eq c.neighbor_eq
      c.matching c.type_fit len nd all irr sym old)
    (actual_follows f lay c.s c.special_eq c.missing_eq c.matching len nd sym old)
    (fun a b eq=>actual_partialOK f lay c.s c.r_eq c.special_eq c.neighbor_eq
      len nd all irr sym old a b eq)
    (actual_fullOK f lay c.s c.r_eq c.special_eq c.neighbor_eq len nd all irr sym old)

def CompleteCertificate : Prop :=
  ∀ {V : Type} {G : V→V→Prop} {L : List V} (f : Roster G L) (lay : Layout f),
    Nonempty (CaseCertificate f lay)

/-- Conditional on concrete certificate coverage of the thirteen
canonical scenarios, the actual 23-vertex cap-four graph is impossible. -/
theorem no_twentyThree_of_certificates (h : CompleteCertificate) {m : Nat}
    (gr : Realized 23 5 m) (dense : 529≤2*m) : False := by
  have em := OddPage.twentythree_edges gr dense
  obtain ⟨V,L,G,len,nd,all,irr,sym,old,rfl⟩ := gr
  change ∀ x y,G x y→Book G 4 x y at old
  obtain ⟨f⟩ := actual_roster len nd all irr sym old em
  obtain ⟨f',⟨lay⟩⟩ := actual_layout f nd
  obtain ⟨c⟩ := h f' lay
  exact no_actual_case f' lay c len nd all irr sym old

/-- The exact quarter-density value at n=23 follows once the finite
case table is fully certified; this does not claim that table is closed. -/
theorem quarter_twentyThree_of_certificates (h : CompleteCertificate) :
    LeastLevel 1 4 23 6 := by
  obtain ⟨r,hr,lo,up,_⟩ := grid_upper 23 (by decide)
  have eq : r=6 := by
    by_cases e : r=5
    · subst r
      have dense := hr.2.1
      exact False.elim (no_twentyThree_of_certificates h (maximum_A 5 23).1 (by omega))
    omega
  rwa [eq] at hr

#print axioms no_actual_case
#print axioms no_twentyThree_of_certificates
#print axioms quarter_twentyThree_of_certificates
#print axioms actual_tie
#print axioms actual_partialOK
#print axioms global_sorted
#print axioms actual_overlap
end
end Erdos600.TwentyThreeActualPrefix
