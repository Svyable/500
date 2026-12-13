module

public import TripleCount

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

abbrev F := Fin 4

def tag (i j k r : I) : F :=
  if r=i then 0 else if r=j then 1 else if r=k then 2 else 3

def table {R : Type*} [Zero R] (O U T P C : R) : F → F → F → R :=
  ![![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]],
    ![![0,0,0,T],![0,0,0,0],![C,0,0,P],![P,0,0,U]],
    ![![0,C,0,P],![0,0,0,0],![0,0,0,0],![T,P,0,U]],
    ![![0,P,0,U],![0,0,0,0],![P,T,0,U],![U,U,0,O]]]

set_option maxHeartbeats 2500000 in
lemma classify (he : Even (Fintype.card I)) {a b i j k x y z : I}
    (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (r s t : I) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t) :
    let H := mass3 a b i j k
    H r s t = table (H x y z) (H k x y) (H k x i) (H k x j) (H j k i)
      (tag i j k r) (tag i j k s) (tag i j k t) := by
  dsimp only
  by_cases ri : r = i
  · rw [zero3 _ _ _ _ _ _ _ _ ab ij ik jk (by grind)]
    simp [tag,ri,table]; split_ifs <;> rfl
  by_cases sj : s = j
  · rw [zero3 _ _ _ _ _ _ _ _ ab ij ik jk (by grind)]
    simp [tag,sj,ij.symm,table]; split_ifs <;> rfl
  by_cases tk : t = k
  · rw [zero3 _ _ _ _ _ _ _ _ ab ij ik jk (by grind)]
    simp [tag,tk,ik.symm,jk.symm,table]; split_ifs <;> rfl
  have R : (r=j ∧ tag i j k r = 1) ∨ (r=k ∧ tag i j k r = 2) ∨
      (out i j k r ∧ tag i j k r = 3) := by unfold tag out; grind
  have S : (s=i ∧ tag i j k s = 0) ∨ (s=k ∧ tag i j k s = 2) ∨
      (out i j k s ∧ tag i j k s = 3) := by unfold tag out; grind
  have V : (t=i ∧ tag i j k t = 0) ∨ (t=j ∧ tag i j k t = 1) ∨
      (out i j k t ∧ tag i j k t = 3) := by unfold tag out; grind
  rcases R with hr|hr|hr <;> rcases S with hs|hs|hs <;> rcases V with ht|ht|ht
  · exfalso; grind
  · exfalso; grind
  · rw [hr.2,hs.2,ht.2,hr.1,hs.1]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij,ik,ij.symm,ht.1.1,ht.1.2.1,ht.1.2.2,↓reduceIte]
    exact (align1 (a := a) (b := b) he ht.1 x0).1
  · rw [hr.2,hs.2,ht.2,hr.1,hs.1,ht.1]
    rfl
  · exfalso; grind
  · rw [hr.2,hs.2,ht.2,hr.1,hs.1]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij.symm,ik.symm,jk.symm,ht.1.1,ht.1.2.1,↓reduceIte]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ik.symm,jk.symm,ht.1.1,ht.1.2.1,ht.1.2.2,↓reduceIte]
    exact (align1 (a := a) (b := b) he ht.1 x0).2
  · rw [hr.2,hs.2,ht.2,hr.1,ht.1]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij,ik,ij.symm,hs.1.1,hs.1.2.1,hs.1.2.2,↓reduceIte]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ik.symm,jk.symm,hs.1.1,hs.1.2.1,↓reduceIte]
    exact (align1 (a := a) (b := b) he hs.1 x0).2
  · exfalso; grind
  · rw [hr.2,hs.2,ht.2,hr.1]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij.symm,hs.1.1,hs.1.2.1,ht.1.1,ht.1.2.1,↓reduceIte]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,hs.1.1,hs.1.2.1,hs.1.2.2,ht.1.1,ht.1.2.1,ht.1.2.2,↓reduceIte]
    exact align2 he ht.1 hs.1 st.symm x0 y0 xy
  · exfalso; grind
  · rw [hr.2,hs.2,ht.2,hr.1,hs.1,ht.1]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij.symm,ik.symm,jk.symm,↓reduceIte]
    rfl
  · rw [hr.2,hs.2,ht.2,hr.1,hs.1]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ik.symm,jk.symm,ht.1.1,ht.1.2.1,ht.1.2.2,↓reduceIte]
    exact (align1 (a := a) (b := b) he ht.1 x0).2
  · exfalso; grind
  · exfalso; grind
  · exfalso; grind
  · rw [hr.2,hs.2,ht.2,hr.1,ht.1]
    exact (align1 (a := a) (b := b) he hs.1 x0).1
  · rw [hr.2,hs.2,ht.2,hr.1,ht.1]
    exact (align1 (a := a) (b := b) he hs.1 x0).2
  · rw [hr.2,hs.2,ht.2,hr.1]
    exact align2 he hs.1 ht.1 st x0 y0 xy
  · exfalso; grind
  · rw [hr.2,hs.2,ht.2,hs.1,ht.1]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij,ik,ij.symm,hr.1.1,hr.1.2.1,hr.1.2.2,↓reduceIte]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ik.symm,jk.symm,hr.1.1,hr.1.2.1,hr.1.2.2,↓reduceIte]
    exact (align1 (a := a) (b := b) he hr.1 x0).2
  · rw [hr.2,hs.2,ht.2,hs.1]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,hr.1.1,hr.1.2.1,hr.1.2.2,ht.1.1,ht.1.2.1,ht.1.2.2,↓reduceIte]
    exact align2 he ht.1 hr.1 rt.symm x0 y0 xy
  · rw [hr.2,hs.2,ht.2,hs.1,ht.1]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ik.symm,jk.symm,hr.1.1,hr.1.2.1,↓reduceIte]
    exact (align1 (a := a) (b := b) he hr.1 x0).2
  · rw [hr.2,hs.2,ht.2,hs.1,ht.1]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij.symm,ik.symm,jk.symm,hr.1.1,hr.1.2.1,↓reduceIte]
    exact (align1 (a := a) (b := b) he hr.1 x0).1
  · rw [hr.2,hs.2,ht.2,hs.1]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ik.symm,jk.symm,hr.1.1,hr.1.2.1,ht.1.1,ht.1.2.1,↓reduceIte]
    exact align2 he hr.1 ht.1 rt x0 y0 xy
  · rw [hr.2,hs.2,ht.2,ht.1]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,hr.1.1,hr.1.2.1,hr.1.2.2,hs.1.1,hs.1.2.1,hs.1.2.2,↓reduceIte]
    rw [spin he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ik.symm,jk.symm,hr.1.1,hr.1.2.1,hs.1.1,hs.1.2.1,↓reduceIte]
    exact align2 he hs.1 hr.1 rs.symm x0 y0 xy
  · rw [hr.2,hs.2,ht.2,ht.1]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,ij,ik,ij.symm,hr.1.1,hr.1.2.1,hr.1.2.2,hs.1.1,hs.1.2.1,hs.1.2.2,↓reduceIte]
    rw [turn3 he _ _ _ _ _ _ _ _ ij ik jk]
    simp only [swap_apply_def,hr.1.1,hr.1.2.1,hr.1.2.2,hs.1.1,hs.1.2.1,hs.1.2.2,↓reduceIte]
    exact align2 he hr.1 hs.1 rs x0 y0 xy
  · rw [hr.2,hs.2,ht.2]
    exact align he hr.1 hs.1 ht.1 rs rt st x0 y0 z0 xy xz yz

end PrimeRota.Two
