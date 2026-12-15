module

public import Attainment

/-! Prescribing an arbitrary degree by keeping complete blocks and enough
additional directions to reach the desired cardinality. -/
public section
namespace Contact399.Blocks
open Finset
open scoped Classical

theorem all_degrees (d : ℕ) :
    ∃ (n : ℕ) (C : Finset (W n)) (q : W n) (f : Fin (d/3) × Fin 3 → Fin n),
      Trifferent C ∧ (dirs C q).card = d ∧ Function.Injective f ∧
      ∀ i, Extendible C q (f (i,0)) (f (i,1)) (f (i,2)) := by
  let m := d/3+1
  let q : W (4*m) := fun _ => 0
  let J := dirs (code m) q
  let f := fun t : Fin (d/3) × Fin 3 => ix m (t.1.castSucc,t.2.castSucc)
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨l,r⟩ h
    obtain ⟨e,t⟩ := Prod.mk.inj ((ix m).injective h)
    have h1 : i = l := Fin.ext (congrArg (fun z : Fin m => z.val) e)
    have h2 : j = r := Fin.ext (congrArg (fun z : Fin 4 => z.val) t)
    subst l; subst r; rfl
  have sub : univ.image f ⊆ J := by
    intro t mt
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp mt
    exact mem_dirs.mpr (basic i.castSucc j.castSucc ((show ∀ j : Fin 3, j.castSucc ≠ 3 by decide) j))
  have lo : (univ.image f).card ≤ d := by
    rw [card_image_of_injective _ inj]
    simp
    omega
  have hi : d ≤ J.card := by
    change d ≤ (dirs (code m) (fun _ => 0)).card
    rw [degree]
    unfold m
    omega
  obtain ⟨S,inc,sj,sz⟩ := exists_subsuperset_card_eq sub lo hi
  let E := J \ S
  let D := (code m).filter fun x => ∀ j ∈ E, x j ≠ 0
  have tr : Trifferent D := by
    intro x mx y my z mz
    exact tri m x (mem_filter.mp mx).1 y (mem_filter.mp my).1 z (mem_filter.mp mz).1
  have keep {p : W (4*m)} {k : Fin (4*m)} (pk : PairAt (code m) p k)
      (safe : ∀ j ∈ E, j ≠ k ∧ p j = 0) : PairAt D p k := by
    obtain ⟨x,y,hx,hy,ne⟩ := pk
    have lift {z} (hz : Touch (code m) p k z) : Touch D p k z := by
      refine ⟨mem_filter.mpr ⟨hz.mem,?_⟩,hz.hit,hz.miss⟩
      intro j mj
      obtain ⟨jk,eq⟩ := safe j mj
      exact fun e => hz.miss j jk (e.trans eq.symm)
    exact ⟨x,y,lift hx,lift hy,ne⟩
  have eq : dirs D q = S := by
    ext k
    rw [mem_dirs]
    constructor
    · rintro ⟨x,y,hx,hy,xy⟩
      obtain ⟨mx,ex⟩ := mem_filter.mp hx.mem
      have mk : k ∈ J := mem_dirs.mpr ⟨x,y,⟨mx,hx.hit,hx.miss⟩,
        ⟨(mem_filter.mp hy.mem).1,hy.hit,hy.miss⟩,xy⟩
      by_contra nk
      exact ex k (mem_sdiff.mpr ⟨mk,nk⟩) hx.hit
    · intro mk
      exact keep (mem_dirs.mp (sj mk)) (fun j mj =>
        ⟨fun e => (mem_sdiff.mp mj).2 (e.symm ▸ mk),rfl⟩)
  refine ⟨4*m,D,q,f,tr,by rw [eq,sz],inj,?_⟩
  intro i
  let l : Fin m := i.castSucc
  have inS (r : Fin 3) : f (i,r) ∈ S := inc (mem_image_of_mem f (mem_univ _))
  have atq (r : Fin 3) : PairAt D q (f (i,r)) := mem_dirs.mp (eq.symm ▸ inS r)
  have valid (b : W (4*m)) (p : ∀ r : Fin 3, PairAt D b (f (i,r))) :
      Valid D b (f (i,0)) (f (i,1)) (f (i,2)) :=
    ⟨fun e => (by decide : (0:Fin 3) ≠ 1) (Prod.mk.inj (inj e)).2,
     fun e => (by decide : (0:Fin 3) ≠ 2) (Prod.mk.inj (inj e)).2,
     fun e => (by decide : (1:Fin 3) ≠ 2) (Prod.mk.inj (inj e)).2,p 0,p 1,p 2⟩
  have outside (j : Fin (4*m)) (mj : j ∈ E) (r : Fin 4) : j ≠ ix m (l,r) := by
    rintro rfl
    obtain ⟨p,ns⟩ := mem_sdiff.mp mj
    by_cases z : r = 3
    · subst r
      obtain ⟨x,y,hx,hy,xy⟩ := mem_dirs.mp p
      exact xy ((fourth_unique l hx).trans (fourth_unique l hy).symm)
    exact ns (inS ⟨r.val,by omega⟩)
  have atp (r : Fin 4) : PairAt D (mask l alt) (ix m (l,r)) := by
    apply keep (alternate l r)
    intro j mj
    refine ⟨outside j mj r,?_⟩
    obtain ⟨⟨b,t⟩,rfl⟩ := (ix m).surjective j
    have ne : b ≠ l := by rintro rfl; exact outside _ mj t rfl
    simp [mask,ne]
  refine ⟨valid q atq,mask l alt,?_,?_,valid _ (fun r => atp r.castSucc),?_⟩
  · intro e
    have h := congrFun e (ix m (l,0))
    simp [q,mask,alt] at h
  · intro t ht
    obtain ⟨⟨b,r⟩,rfl⟩ := (ix m).surjective t
    by_cases bl : b = l
    · subst b
      change Outside (ix m (l,0)) (ix m (l,1)) (ix m (l,2)) (ix m (l,r)) at ht
      simp [Outside] at ht
      have : r = 3 := by omega
      simp [this,q,mask,alt]
    simp [q,mask,bl]
  · let g := fun j : Fin 4 => ix m (l,j)
    have gi : Function.Injective g := fun _ _ e => (Prod.mk.inj ((ix m).injective e)).2
    have ss : univ.image g ⊆ dirs D (mask l alt) := by
      intro t mt
      obtain ⟨j,_,rfl⟩ := mem_image.mp mt
      exact mem_dirs.mpr (atp j)
    simpa [card_image_of_injective _ gi] using card_le_card ss

end Contact399.Blocks
