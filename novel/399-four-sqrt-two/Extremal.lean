module

public import Anchored
public import AllDegrees

/-! Exact maximum number of extendible three-sets at a mask of prescribed degree. -/

@[expose] public section
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {q : W n} {a b c : Fin n}

theorem Extendible.rot (e : Extendible C q a b c) : Extendible C q b c a := by
  obtain ⟨⟨ab,ac,bc,pa,pb,pc⟩,r,ne,s,⟨_,_,_,ra,rb,rc⟩,big⟩ := e
  exact ⟨⟨bc,ab.symm,ac.symm,pb,pc,pa⟩,r,ne,fun i hi => s i ⟨hi.2.2,hi.1,hi.2.1⟩,
    ⟨bc,ab.symm,ac.symm,rb,rc,ra⟩,big⟩

/-- Each unordered triple counts once, even if several masks witness extension. -/
noncomputable def extensions (C : Finset (W n)) (q : W n) : Finset (Finset (Fin n)) :=
  univ.filter fun S => ∃ a b c, Extendible C q a b c ∧ S = {a,b,c}

theorem reanchor {S : Finset (Fin n)} (m : S ∈ extensions C q) (ma : a ∈ S) :
    ∃ b c, Extendible C q a b c ∧ S = {a,b,c} := by
  obtain ⟨i,j,k,e,rfl⟩ := (mem_filter.mp m).2
  simp only [mem_insert,mem_singleton] at ma
  rcases ma with rfl|rfl|rfl
  · exact ⟨j,k,e,rfl⟩
  · exact ⟨k,i,e.rot,by ext; simp; grind only⟩
  · exact ⟨i,j,e.rot.rot,by ext; simp; grind only⟩

theorem upper (h : Trifferent C) (big : 5 ≤ (dirs C q).card) :
    (extensions C q).card ≤ (dirs C q).card / 3 := by
  have dis : (↑(extensions C q) : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro S ms T mt ne
    apply disjoint_left.mpr
    intro i si ti
    obtain ⟨j,k,e,rfl⟩ := reanchor ms si
    obtain ⟨u,v,g,rfl⟩ := reanchor mt ti
    apply ne
    rcases unique_anchored h big e g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · ext; simp; grind only
  have size (S : Finset (Fin n)) (m : S ∈ extensions C q) : (id S).card = 3 := by
    obtain ⟨i,j,k,e,rfl⟩ := (mem_filter.mp m).2
    simp [e.1.1,e.1.2.1,e.1.2.2.1]
  have sub : (extensions C q).biUnion id ⊆ dirs C q := by
    intro i mi
    obtain ⟨S,ms,si⟩ := mem_biUnion.mp mi
    obtain ⟨j,k,e,_⟩ := reanchor ms si
    exact mem_dirs.mpr e.1.2.2.2.1
  have bound := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl size,sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  omega

/-- Sharpness at every d ≥ 5, with no asymptotic qualification. -/
theorem attained (d : ℕ) (hd : 5 ≤ d) :
    ∃ (n : ℕ) (C : Finset (W n)) (q : W n),
      Trifferent C ∧ (dirs C q).card = d ∧ (extensions C q).card = d/3 := by
  obtain ⟨n,C,q,f,h,deg,inj,live⟩ := Blocks.all_degrees d
  let g := fun i : Fin (d/3) => ({f (i,0),f (i,1),f (i,2)} : Finset (Fin n))
  have gi : Function.Injective g := by
    intro i j eq
    have mem : f (i,0) ∈ g j := eq ▸ (show f (i,0) ∈ g i from mem_insert_self ..)
    simp only [g,mem_insert,mem_singleton] at mem
    rcases mem with e|e|e <;> exact (Prod.mk.inj (inj e)).1
  have sub : univ.image g ⊆ extensions C q := by
    intro S ms
    obtain ⟨i,_,rfl⟩ := mem_image.mp ms
    exact mem_filter.mpr ⟨mem_univ _,_,_,_,live i,rfl⟩
  have lo := card_le_card sub
  rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin] at lo
  have hi := upper h (q := q) (by omega)
  exact ⟨n,C,q,h,deg,by omega⟩

end Contact399
