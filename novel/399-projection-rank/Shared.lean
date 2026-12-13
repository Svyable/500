import Latin
namespace ProofAtlas500.Trifference.Network.Model
open Finset
open scoped Classical
variable {t : ℕ} (B : Body t (Ticket t))

theorem latin_labels (ht : 2 ≤ t) {x y} (h : Joins (latin B) x y) :
    2^(N t/900) < (labels (code B) (latin B) x y).card := by
  obtain ⟨ne,D,hd,hx,hy⟩ := h
  have sz := (mem_filter.mp (sublatin B hd)).2.1
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
    ((card_le_two (a := x) (b := y)).trans_lt (show 2 < D.card by omega))
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨i,j,k,rfl,rfl,rfl,g,l⟩ := from_latin B ⟨ne,Ne.symm out.1,Ne.symm out.2,D,hd,hx,hy,hz⟩
  let w := fun p : Tag t => ((k.1,p,k.2.2) : Node t)
  have cg (p) : cross i.1 j.1 (w p).1 := g
  have a : 2^(N t/900) < (univ : Finset (Tag t)).card := by
    simp only [card_univ,Tag,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (by unfold N; omega)
  apply a.trans_le
  apply card_le_card_of_injOn (fun p => rain (word B i) (word B j) (word B (w p)))
  · exact fun p _ => mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_code ..,(latin_iff B).mpr ⟨cg p,l⟩⟩,rfl⟩
  exact fun p _ q _ e => (same_tag B (cg p) (cg q)).mp e

theorem indistinguishable {i j k u v : Node t}
    (g : cross i.1 j.1 k.1) (a : j.1 = u.1) (b : k.1 = v.1)
    (s : j.2.1 = u.2.1) (r : k.2.1 = v.2.1) :
    rain (word B i) (word B j) (word B k) = rain (word B i) (word B u) (word B v) := by
  have h : cross i.1 u.1 v.1 := by rwa [← a,← b]
  ext l
  obtain ⟨w,rfl⟩ := (loc t).surjective l
  rcases w with _|⟨d,m|m⟩
  · simp [rain,a,b]
  · exact iff_of_false (off_body B g d m) (off_body B h d m)
  simp [rain,marker,a,b,s,r]

theorem in_cell {i j : Node t} (h : word B i ∈ cell B j) :
    i.1 = j.1 ∧ idB i = idB j := by
  obtain ⟨r,_,he⟩ := mem_image.mp h
  rw [← inj B he]
  exact ⟨rfl,rfl⟩

/-- The same label and the same anchor occur in an exponential number
of genuinely different invariant pools. -/
theorem shared_anchor {x} (hx : x ∈ code B) :
    ∃ T : Block (N t), T.Nonempty ∧
      ∃ f g : Bucket t → Word (N t),
        (∀ b, Realizes (latin B) x (f b) (g b) ∧ rain x (f b) (g b) = T) ∧
        Function.Injective (fun b => pool (code B) (latin B) x (f b) (g b)) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have he : ∀ a : Fin 3, ∃ b c : Fin 3, cross a b c := by unfold cross; decide
  obtain ⟨a,b,h⟩ := he i.1
  let j := fun d : Bucket t => ((a,i.2.1,d,i.2.2.2) : Node t)
  let k := fun d : Bucket t => ((b,i.2.1,-(idB i+d),i.2.2.2) : Node t)
  have hg (d) : cross i.1 (j d).1 (k d).1 := h
  have hl (d) : line i (j d) (k d) := add_neg_cancel _
  refine ⟨rain (word B i) (word B (j 0)) (word B (k 0)),⟨loc t none,
    mem_filter.mpr ⟨mem_univ _,by simpa only [head_word,cross] using hg 0⟩⟩,
    fun d => word B (j d),fun d => word B (k d),fun d =>
    ⟨(latin_iff B).mpr ⟨hg d,hl d⟩,indistinguishable B (hg d) rfl rfl rfl rfl⟩,?_⟩
  intro d e eq
  dsimp only at eq
  rw [pool_eq B (hg d) (hl d),pool_eq B (hg e) (hl e)] at eq
  have hm : word B (j d) ∈ cell B (k e) ∪ cell B i ∪ cell B (j e) := by
    rw [← eq]
    exact mem_union_right _ (mem_image.mpr ⟨i.2.2.2,mem_univ _,rfl⟩)
  simp only [mem_union] at hm
  rcases hm with (u|u)|u
  · exact False.elim (h.2.2 (in_cell B u).1)
  · exact False.elim (h.1 (in_cell B u).1.symm)
  exact (in_cell B u).2

theorem size (ht : 8 ≤ t) : (code B).card < 2^(N t/8) := by
  unfold Model.code
  rw [card_image_of_injective _ (inj B),card_univ]
  simp only [Idx,Key,Tag,Ticket,Bucket,ZMod.card,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  have h : R t ≤ 2^(N t/25+1) := by
    unfold R
    rw [pow_succ]
    have := Nat.pow_pos (by decide : 0 < 2) (n := N t/25)
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul (show 3 ≤ 2^2 by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold N; omega)

theorem shared_pools (ht : 8 ≤ t) :
    ∃ (C : Finset (Word (N t))) (S : Block (N t)) (F : Family (N t)),
      Trifferent C ∧ far (N t) C ∧ S.card = N t/100 ∧ C.Nonempty ∧
      (∀ D ∈ F, Valid C S D) ∧
      (∀ x y, Joins F x y → 2^(N t/900) < (labels C F x y).card) ∧
      (∀ x y z, Realizes F x y z → (choices C F x y z).card = R t ∧
        ∀ w ∈ choices C F x y z, pool C F x y w = pool C F x y z) ∧
      (∀ x ∈ C, ∃ T : Block (N t), T.Nonempty ∧ ∃ f g : Bucket t → Word (N t),
        (∀ b, Realizes F x (f b) (g b) ∧ rain x (f b) (g b) = T) ∧
        Function.Injective (fun b => pool C F x (f b) (g b))) ∧
      Fintype.card (Bucket t) = 2^(t/4) ∧ C.card < 2^(N t/8) := by
  obtain ⟨A⟩ := latin_body ht
  obtain ⟨S,hs,sz⟩ := block_exists (show 2 ≤ t by omega)
  let i : Node t := (0,fun _ => false,0,⟨0,Nat.succ_pos _⟩)
  exact ⟨code A,S,latin A,triff A,separated A,sz,⟨_,mem_code A i⟩,
    fun D hd => valid A (by omega) hs sz D (sublatin A hd),
    fun _ _ h => latin_labels A (by omega) h,fun _ _ _ h => stable A h,
    fun _ hx => shared_anchor A hx,ZMod.card _,size A ht⟩

#print axioms shared_anchor
#print axioms shared_pools
end ProofAtlas500.Trifference.Network.Model
