module

public import Alternate

/-! Attainment by concatenating oriented eight-word blocks. -/
@[expose] public section
namespace Contact399.Blocks
open Finset
open scoped Classical
variable {m : ℕ}

/-- Rows 0,1,2 are cyclic rotations on the first three coordinates,
rows 3,4,5 their negatives. Rows 6,7 support the alternate mask. -/
def cell (k : Fin 8) (j : Fin 4) : Fin 3 :=
  let w := match k.val with
    | 0 => 121
    | 1 => 2011
    | 2 => 1201
    | 3 => 212
    | 4 => 1022
    | 5 => 2102
    | 6 => 0
    | _ => 2220
  ⟨w / 10^(3-j.val) % 10 % 3, Nat.mod_lt _ (by decide)⟩

def plus (k : Fin 8) : Bool := decide (k.val < 3 ∨ k.val = 7)
def out (i j : Fin m) (k : Fin 8) : Fin 3 :=
  if (i < j ↔ plus k = true) then 1 else 2

noncomputable def ix (m : ℕ) : (Fin m × Fin 4) ≃ Fin (4*m) :=
  Fintype.equivOfCardEq (by simp [mul_comm])

noncomputable def row (i : Fin m) (k : Fin 8) : W (4*m) :=
  fun j => let t := (ix m).symm j
           if t.1 = i then cell k t.2 else out i t.1 k

noncomputable def code (m : ℕ) : Finset (W (4*m)) :=
  univ.image (fun p : Fin m × Fin 8 => row p.1 p.2)

@[simp] theorem at_ix (i j : Fin m) (k : Fin 8) (r : Fin 4) :
    row i k (ix m (j,r)) = if j = i then cell k r else out i j k := by simp [row]

theorem nz (i j : Fin m) (k : Fin 8) : out i j k ≠ 0 := by unfold out; split <;> decide

def Sep (x y z : W (4*m)) := ∃ j, Rainbow (x j) (y j) (z j)

theorem Sep.rot {x y z : W (4*m)} (h : Sep x y z) : Sep y z x := by
  obtain ⟨i,a,b,c⟩ := h
  exact ⟨i,c,a.symm,b.symm⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem local_tri : ∀ x y z : Fin 8, x ≠ y → x ≠ z → y ≠ z →
    ∃ j, cell x j ≠ cell y j ∧ cell x j ≠ cell z j ∧ cell y j ≠ cell z j := by
  decide +kernel

theorem local_same : ∀ x y : Fin 8, x ≠ y → plus x = plus y →
    ∀ z : Fin 3, z ≠ 0 → ∃ j, cell x j ≠ cell y j ∧ cell x j ≠ z ∧ cell y j ≠ z := by
  decide +kernel

theorem zero : ∀ x : Fin 8, ∃ j, cell x j = 0 := by decide +kernel

theorem at_one {i j k : Fin m} (x y z : Fin 8) (ij : i ≠ j) (ik : i ≠ k)
    (e : out j i y ≠ out k i z) : Sep (row i x) (row j y) (row k z) := by
  obtain ⟨t,h⟩ := zero x
  refine ⟨ix m (i,t),?_⟩
  simp only [at_ix,ite_true,ite_false,ij,ik,h]
  exact ⟨(nz _ _ _).symm,(nz _ _ _).symm,e⟩

theorem at_two {i k : Fin m} (x y z : Fin 8) (ik : i ≠ k) (xy : x ≠ y) :
    Sep (row i x) (row i y) (row k z) := by
  by_cases s : plus x = plus y
  · obtain ⟨t,p⟩ := local_same x y xy s (out k i z) (nz _ _ _)
    refine ⟨ix m (i,t),?_⟩
    simp only [at_ix,ite_true,ite_false,ik]
    exact p
  have e : out i k x ≠ out i k y := by
    unfold out
    cases hx : plus x <;> cases hy : plus y <;> by_cases lt : i < k <;> simp_all
  exact (at_one z x y (Ne.symm ik) (Ne.symm ik) e).rot

theorem tri (m : ℕ) : Trifferent (code m) := by
  intro u mu v mv w mw uv uw vw
  obtain ⟨⟨i,x⟩,_,rfl⟩ := mem_image.mp mu
  obtain ⟨⟨j,y⟩,_,rfl⟩ := mem_image.mp mv
  obtain ⟨⟨k,z⟩,_,rfl⟩ := mem_image.mp mw
  change Sep (row i x) (row j y) (row k z)
  by_cases ij : i = j
  · subst j
    by_cases ik : i = k
    · subst k
      obtain ⟨t,p⟩ := local_tri x y z (fun e => uv (congrArg (row i) e))
        (fun e => uw (congrArg (row i) e)) (fun e => vw (congrArg (row i) e))
      refine ⟨ix m (i,t),?_⟩
      simp only [at_ix,ite_true]
      exact p
    exact at_two x y z ik (fun e => uv (congrArg (row i) e))
  by_cases ik : i = k
  · subst k
    exact (at_two z x y ij (fun e => uw (congrArg (row i) e.symm))).rot
  by_cases jk : j = k
  · subst k
    exact (at_two y z x (Ne.symm ij) (fun e => vw (congrArg (row j) e))).rot.rot
  by_cases e : out j i y = out k i z
  · by_cases f : out k j z = out i j x
    · have g : out i k x ≠ out j k y := by
        have opp (a b : Fin m) (ne : a ≠ b) : a < b ↔ ¬ b < a := by omega
        have := opp i j ij
        have := opp i k ik
        have := opp j k jk
        unfold out at *
        have neq : (1 : Fin 3) ≠ 2 := by decide
        grind -lia -linarith -ring only
      exact (at_one z x y (Ne.symm ik) (Ne.symm jk) g).rot
    exact (at_one y z x jk (Ne.symm ij) f).rot.rot
  exact at_one x y z ij ik e

def alt (j : Fin 4) : Fin 3 := if j = 3 then 0 else 1
noncomputable def mask (i : Fin m) (b : Fin 4 → Fin 3) : W (4*m) :=
  fun j => let t := (ix m).symm j
           if t.1 = i then b t.2 else 0

def Local (b : Fin 4 → Fin 3) (j : Fin 4) (x : Fin 8) : Prop :=
  ∀ k, cell x k = b k ↔ k = j

instance localDec (b : Fin 4 → Fin 3) (j : Fin 4) (x : Fin 8) : Decidable (Local b j x) := by
  unfold Local
  infer_instance

theorem lift_pair (i : Fin m) (b : Fin 4 → Fin 3) (j : Fin 4)
    (h : ∃ x y, Local b j x ∧ Local b j y ∧ ∃ k, cell x k ≠ cell y k) :
    PairAt (code m) (mask i b) (ix m (i,j)) := by
  obtain ⟨x,y,hx,hy,k,ne⟩ := h
  have lift (u : Fin 8) (hu : Local b j u) : Touch (code m) (mask i b) (ix m (i,j)) (row i u) := by
    refine ⟨mem_image.mpr ⟨(i,u),mem_univ _,rfl⟩,?_,?_⟩
    · simp [mask,(hu j).mpr rfl]
    intro t nt
    obtain ⟨⟨l,r⟩,rfl⟩ := (ix m).surjective t
    by_cases li : l = i
    · subst l
      have rj : r ≠ j := by rintro rfl; contradiction
      simpa [mask] using mt (hu r).mp rj
    simpa [mask,li] using nz i l u
  refine ⟨_,_,lift x hx,lift y hy,fun e => ne ?_⟩
  simpa using congrFun e (ix m (i,k))

theorem basic (i : Fin m) (j : Fin 4) (hj : j ≠ 3) :
    PairAt (code m) (fun _ => 0) (ix m (i,j)) := by
  have l : ∀ t : Fin 4, t ≠ 3 → ∃ x y, Local (fun _ => 0) t x ∧
      Local (fun _ => 0) t y ∧ ∃ k, cell x k ≠ cell y k := by decide +kernel
  have e : mask i (fun _ => 0) = (fun _ => 0) := by funext k; simp [mask]
  rw [← e]
  exact lift_pair i _ j (l j hj)

theorem alternate (i : Fin m) (j : Fin 4) :
    PairAt (code m) (mask i alt) (ix m (i,j)) := by
  have l : ∀ t : Fin 4, ∃ x y, Local alt t x ∧
      Local alt t y ∧ ∃ k, cell x k ≠ cell y k := by decide +kernel
  exact lift_pair i _ j (l j)

theorem fourth_unique (i : Fin m) {x : W (4*m)}
    (hx : Touch (code m) (fun _ => 0) (ix m (i,3)) x) : x = row i 7 := by
  obtain ⟨⟨l,u⟩,_,rfl⟩ := mem_image.mp hx.mem
  have e : row l u (ix m (i,3)) = 0 := hx.hit
  by_cases il : i = l
  · subst l
    have z : cell u 3 = 0 := by simpa using e
    have ht : cell u 0 ≠ 0 := by
      simpa using hx.miss (ix m (i,0)) (by simp)
    have only7 : ∀ v : Fin 8, cell v 3 = 0 → cell v 0 ≠ 0 → v = 7 := by decide +kernel
    exact congrArg (row i) (only7 u z ht)
  exact False.elim (nz l i u (by simpa [il] using e))

theorem degree (m : ℕ) : (dirs (code m) (fun _ => 0)).card = 3*m := by
  let f := fun p : Fin m × Fin 3 => ix m (p.1,p.2.castSucc)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨l,r⟩ h
    obtain ⟨e,t⟩ := Prod.mk.inj ((ix m).injective h)
    change i = l at e
    change j.castSucc = r.castSucc at t
    have : j = r := Fin.ext (congrArg (fun z : Fin 4 => z.val) t)
    subst l; subst r; rfl
  have eq : dirs (code m) (fun _ => 0) = univ.image f := by
    ext t
    obtain ⟨⟨i,j⟩,rfl⟩ := (ix m).surjective t
    rw [mem_dirs]
    constructor
    · intro h
      have ne : j ≠ 3 := by
        rintro rfl
        obtain ⟨x,y,hx,hy,xy⟩ := h
        exact xy ((fourth_unique i hx).trans (fourth_unique i hy).symm)
      have sm : j.val < 3 := by omega
      exact mem_image.mpr ⟨(i,⟨j.val,sm⟩),mem_univ _,rfl⟩
    · intro h
      obtain ⟨⟨l,r⟩,_,e⟩ := mem_image.mp h
      rw [← e]
      exact basic l r.castSucc ((show ∀ j : Fin 3, j.castSucc ≠ 3 by decide) r)
  rw [eq,card_image_of_injective _ inj]
  simp [mul_comm]

theorem live (i : Fin m) :
    Extendible (code m) (fun _ => 0) (ix m (i,0)) (ix m (i,1)) (ix m (i,2)) := by
  have block (b : W (4*m))
      (p : ∀ t : Fin 4, t ≠ 3 → PairAt (code m) b (ix m (i,t))) :
      Valid (code m) b (ix m (i,0)) (ix m (i,1)) (ix m (i,2)) := by
    refine ⟨by simp,by simp,by simp,p 0 (by decide),p 1 (by decide),p 2 (by decide)⟩
  refine ⟨block _ (basic i),mask i alt,?_,?_,block _ (fun t _ => alternate i t),?_⟩
  · intro e
    have := congrFun e (ix m (i,0))
    simp [mask,alt] at this
  · intro t ht
    obtain ⟨⟨l,r⟩,rfl⟩ := (ix m).surjective t
    by_cases li : l = i
    · subst l
      simp [Outside] at ht
      have : r = 3 := by omega
      simp [this,mask,alt]
    simp [mask,li]
  · let f := fun j : Fin 4 => ix m (i,j)
    have inj : Function.Injective f := fun _ _ e => (Prod.mk.inj ((ix m).injective e)).2
    have sub : univ.image f ⊆ dirs (code m) (mask i alt) := by
      intro t mt
      obtain ⟨j,_,rfl⟩ := mem_image.mp mt
      exact mem_dirs.mpr (alternate i j)
    simpa [card_image_of_injective _ inj] using card_le_card sub

end Contact399.Blocks
