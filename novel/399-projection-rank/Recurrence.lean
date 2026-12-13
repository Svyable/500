import Tags

namespace ProofAtlas500.Trifference.Network.Model
open Finset
open scoped Classical
variable {t : ℕ} {α : Type} [Fintype α] (B : Body t α) {i j k : Idx t α}

noncomputable def teams : Family (N t) :=
  (code B).powerset.filter fun D => D.card = 3 ∧
    Set.InjOn (fun x : Word (N t) => x (loc t none)) ↑D

theorem mem_code (i : Idx t α) : word B i ∈ code B := mem_image_of_mem _ (mem_univ _)

theorem realize (h : cross i.1 j.1 k.1) :
    Realizes (teams B) (word B i) (word B j) (word B k) := by
  have ne (u v : Idx t α) (e : u.1 ≠ v.1) : word B u ≠ word B v :=
    fun g => e (congrArg Prod.fst (inj B g))
  have a := ne i j h.1
  have b := ne i k h.2.1
  have c := ne j k h.2.2
  refine ⟨a,b,c,{word B i,word B j,word B k},?_,by simp,by simp,by simp⟩
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,by simp [a,b,c],?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact mem_code ..
  intro x hx y hy e
  simp only [mem_coe,mem_insert,mem_singleton] at hx hy
  unfold cross at h
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    simp only [head_word] at e <;> grind

theorem decode {x y z : Word (N t)} (h : Realizes (teams B) x y z) :
    ∃ i j k, x = word B i ∧ y = word B j ∧ z = word B k ∧ cross i.1 j.1 k.1 := by
  obtain ⟨a,b,c,D,hd,hx,hy,hz⟩ := h
  obtain ⟨sub,_,hinj⟩ := mem_filter.mp hd
  have s := mem_powerset.mp sub
  obtain ⟨i,_,rfl⟩ := mem_image.mp (s hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (s hy)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (s hz)
  refine ⟨i,j,k,rfl,rfl,rfl,fun g => a (hinj hx hy ?_),fun g => b (hinj hx hz ?_),
    fun g => c (hinj hy hz ?_)⟩ <;> simpa only [head_word] using g

theorem valid (ht : 2 ≤ t) {S : Block (N t)} (hs : tags t ⊆ S) (sz : S.card = N t/100)
    (D) (hd : D ∈ teams B) : Valid (code B) S D := by
  refine ⟨mem_powerset.mp (mem_filter.mp hd).1,(mem_filter.mp hd).2.1,?_⟩
  intro x hx y hy z hz a b c
  obtain ⟨i,j,k,rfl,rfl,rfl,h⟩ := decode B ⟨a,b,c,D,hd,hx,hy,hz⟩
  exact geometry B ht hs sz h


end ProofAtlas500.Trifference.Network.Model
namespace ProofAtlas500.Trifference.Network.Model
open Finset
open scoped Classical
variable {t : ℕ} (B : Body t) {i j k : Idx t}
noncomputable def side (k : Idx t) :=
  univ.image fun r : Fin (R t) => word B (k.1,k.2.1,r)

theorem side_size (k : Idx t) : (side B k).card = R t := by
  unfold side
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  exact fun _ _ e => congrArg (fun u : Idx t => u.2.2) (inj B e)

theorem exact_fiber (h : cross i.1 j.1 k.1) :
    fiber (code B) (teams B) (word B i) (word B j)
      (rain (word B i) (word B j) (word B k)) = side B k := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hr,e⟩ := mem_filter.mp hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b,c,ea,eb,ec,g⟩ := decode B hr
    have ga := inj B ea
    have gb := inj B eb
    have gc := inj B ec
    subst a b c
    have key := (same_tag B g h).mp e
    have aux : ∀ a b c d : Fin 3, cross a b c → cross a b d → c = d := by
      unfold cross; decide
    exact mem_image.mpr ⟨w.2.2,mem_univ _,congrArg (word B)
      (Prod.ext (aux _ _ _ _ h g) (Prod.ext key.symm rfl))⟩
  intro hz
  obtain ⟨r,_,rfl⟩ := mem_image.mp hz
  let w : Idx t := (k.1,k.2.1,r)
  have g : cross i.1 j.1 w.1 := h
  exact mem_filter.mpr ⟨mem_code ..,realize B g,(same_tag B g h).mpr rfl⟩

theorem diverse_labels (ht : 2 ≤ t) {x y} (h : Joins (teams B) x y) :
    2^(N t/900) < (labels (code B) (teams B) x y).card := by
  obtain ⟨ne,D,hd,hx,hy⟩ := h
  have sz := (mem_filter.mp hd).2.1
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
    ((card_le_two (a := x) (b := y)).trans_lt (show 2 < D.card by omega))
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨i,j,k,rfl,rfl,rfl,g⟩ := decode B ⟨ne,Ne.symm out.1,Ne.symm out.2,D,hd,hx,hy,hz⟩
  let w := fun p : Tag t => ((k.1,p,k.2.2) : Idx t)
  have cg (p) : cross i.1 j.1 (w p).1 := g
  have a : 2^(N t/900) < (univ : Finset (Tag t)).card := by
    simp only [card_univ,Tag,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (by unfold N; omega)
  apply a.trans_le
  apply card_le_card_of_injOn (fun p => rain (word B i) (word B j) (word B (w p)))
  · exact fun p _ => mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_code ..,realize B (cg p)⟩,rfl⟩
  exact fun p _ q _ e => (same_tag B (cg p) (cg q)).mp e

theorem exists_team : (teams B).Nonempty := by
  let u : Key t := (fun _ => false,⟨0,Nat.succ_pos _⟩)
  obtain ⟨D,hD,_⟩ := (realize B (i := (0,u)) (j := (1,u)) (k := (2,u))
    (by change cross 0 1 2; unfold cross; decide)).2.2.2
  exact ⟨D,hD⟩

end ProofAtlas500.Trifference.Network.Model
