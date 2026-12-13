import PrivateBlocks
namespace ProofAtlas500.Trifference.Network.Model
open Finset
variable {t : ℕ} {α : Type} (B : Body t α) {i j k : Idx t α}

def mark (a b : Fin 3) (v : Bool) : Fin 3 :=
  if b = a then (if v then 2 else 0) else if b < a then
    (if b = 0 then 0 else 1) else (if b = 2 then 1 else 0)

private theorem read : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∀ u v w : Bool, (mark c a u ≠ mark c b v ∧ mark c a u ≠ mark c c w ∧
      mark c b v ≠ mark c c w) ↔ w = true := by decide

theorem recover (h : cross i.1 j.1 k.1) (l : Fin (4*t)) :
    loc t (some (k.1,.inr l)) ∈ rain (word B i) (word B j) (word B k) ↔ k.2.1 l = true := by
  simp only [rain,mem_filter,mem_univ,true_and,flag_word]
  exact read _ _ _ h.1 h.2.1 h.2.2 _ _ _

theorem off_body (h : cross i.1 j.1 k.1) (a : Fin 3) (l : Fin (1000*t)) :
    loc t (some (a,.inl l)) ∉ rain (word B i) (word B j) (word B k) := by
  simp only [rain,mem_filter,mem_univ,true_and,body_word,part]
  unfold cross at h
  grind

theorem same_tag {w : Idx t α} (h : cross i.1 j.1 k.1) (g : cross i.1 j.1 w.1) :
    rain (word B i) (word B j) (word B k) = rain (word B i) (word B j) (word B w) ↔
    k.2.1 = w.2.1 := by
  have a : k.1 = w.1 := by
    have aux : ∀ a b c d : Fin 3, cross a b c → cross a b d → c = d := by
      unfold cross; decide
    exact aux _ _ _ _ h g
  constructor
  · intro e
    funext l
    have r := recover B h l
    rw [e,a,recover B g] at r
    exact Bool.eq_iff_iff.mpr r.symm
  intro e
  ext l
  obtain ⟨u,rfl⟩ := (loc t).surjective l
  rcases u with _|⟨b,l|l⟩
  · simp [rain,a]
  · exact iff_of_false (off_body B h b l) (off_body B g b l)
  simp [rain,marker,a,e]

noncomputable def tags (t : ℕ) : Block (N t) :=
  insert (loc t none) (univ.image fun p : Fin 3 × Fin (4*t) =>
    loc t (some (p.1,.inr p.2)))

theorem block_exists (ht : 2 ≤ t) : ∃ S : Block (N t), tags t ⊆ S ∧ S.card = N t/100 := by
  apply exists_superset_card_eq
  · apply (card_insert_le ..).trans
    apply (Nat.add_le_add_right card_image_le _).trans
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin,N]
    omega
  simp only [Fintype.card_fin]; omega

theorem geometry (ht : 2 ≤ t) {S : Block (N t)} (hs : tags t ⊆ S) (sz : S.card = N t/100)
    (h : cross i.1 j.1 k.1) :
    rain (word B i) (word B j) (word B k) ⊆ S ∧
    scale (N t) ≤ (extra S (word B i) (word B j) (word B k)).card := by
  constructor
  · intro l hl
    obtain ⟨u,rfl⟩ := (loc t).surjective l
    rcases u with _|⟨a,l|l⟩
    · exact hs (mem_insert_self ..)
    · exact False.elim (off_body B h a l hl)
    exact hs (mem_insert_of_mem (mem_image.mpr ⟨(a,l),mem_univ _,rfl⟩))
  let W := supp (word B i) (word B k) \ supp (word B i) (word B j)
  have he : (supp B.p (B.u k.2)).card ≤ W.card := by
    apply card_le_card_of_injOn (fun l => loc t (some (k.1,.inl l)))
    · intro l hl
      change _ ∈ W
      simpa [W,supp,part,h.2.1,h.2.2] using (mem_filter.mp hl).2
    intro l _ m _ e
    simpa using (loc t).injective e
  have g := B.sep _ B.hp _ (B.hu k.2) (B.ne _).symm
  have sub : W \ S ⊆ extra S (word B i) (word B j) (word B k) := by
    intro l hl
    simp only [W,extra,mem_sdiff] at *
    grind
  apply le_trans _ (card_le_card sub)
  have := card_le_card_sdiff_add_card (s := W) (t := S)
  unfold scale
  unfold N at sz ⊢
  omega

end ProofAtlas500.Trifference.Network.Model
