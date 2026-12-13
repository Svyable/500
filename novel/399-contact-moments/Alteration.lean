module

public import Shell

@[expose] public section

/-! A rational, finite form of thinning and alteration for arbitrary random
pools of ternary words. Count unordered pairs and triples exactly once. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical

section Sampling
variable {α : Type} [DecidableEq α] {C : Finset α}

def chance (C : Finset α) (p : ℚ) (S : Finset α) : ℚ :=
  p^S.card * (1-p)^(C \ S).card

theorem inclusion (p : ℚ) (T : Finset α) (h : T ⊆ C) :
    (∑ S ∈ C.powerset, chance C p S * (if T ⊆ S then 1 else 0)) = p^T.card := by
  let g (x : α) := if x ∈ T then (0:ℚ) else 1-p
  have e := prod_add (fun _ => p) g C
  have he (x : α) : p + g x = if x ∈ T then p else 1 := by
    by_cases m : x ∈ T <;> simp [g,m]
  have eq : (C.filter fun x => x ∈ T) = T := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun m => h m
  simp_rw [he] at e
  rw [← prod_filter,eq,prod_const] at e
  rw [e]
  apply sum_congr rfl
  intro S _
  rw [prod_const]
  by_cases ht : T ⊆ S
  · have gg : ∏ x ∈ C \ S, g x = (1-p)^(C \ S).card := by
      rw [← prod_const]
      apply prod_congr rfl
      exact fun x hx => ite_eq_right (fun m => (mem_sdiff.mp hx).2 (ht m))
    simp [gg,ht,chance]
  · obtain ⟨x,m,ms⟩ := not_subset.mp ht
    have gg := prod_eq_zero (f := g) (s := C \ S) (mem_sdiff.mpr ⟨h m,ms⟩)
      (by simp [g,m])
    simp [ht,gg]

theorem thin_card (p : ℚ) (C : Finset α) :
    (∑ S ∈ C.powerset, chance C p S * S.card) = p * C.card := by
  have e (S : Finset α) (m : S ∈ C.powerset) :
      (S.card : ℚ) = ∑ x ∈ C, if ({x} : Finset α) ⊆ S then (1:ℚ) else 0 := by
    simp [sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp m)]
  have t (x : α) (mx : x ∈ C) := inclusion p {x} (singleton_subset_iff.mpr mx)
  calc
    _ = ∑ S ∈ C.powerset, ∑ x ∈ C, chance C p S *
        (if ({x} : Finset α) ⊆ S then 1 else 0) := by
      apply sum_congr rfl
      intro S m
      rw [e S m,mul_sum]
    _ = _ := by rw [sum_comm,sum_congr rfl t]; simp [mul_comm]

def kept (F : Finset (Finset α)) (S : Finset α) := F.filter fun T => T ⊆ S

theorem thin_edges (p : ℚ) {j : ℕ} (F : Finset (Finset α))
    (h : ∀ T ∈ F, T ⊆ C ∧ T.card = j) :
    (∑ S ∈ C.powerset, chance C p S * (kept F S).card) = p^j * F.card := by
  have t (T : Finset α) (m : T ∈ F) :
      (∑ S ∈ C.powerset, chance C p S * (if T ⊆ S then 1 else 0)) = p^j := by
    rw [inclusion p T (h T m).1,(h T m).2]
  simp only [kept,← sum_boole,mul_sum]
  rw [sum_comm,sum_congr rfl t,sum_const,nsmul_eq_mul,mul_comm]

theorem thin {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {F G : Finset (Finset α)}
    (hf : ∀ T ∈ F, T ⊆ C ∧ T.card = 2) (hg : ∀ T ∈ G, T ⊆ C ∧ T.card = 3) :
    ∃ S ⊆ C, p * C.card - p^2 * F.card - p^3 * G.card ≤
      (S.card : ℚ) - (kept F S).card - (kept G S).card := by
  let net := fun S : Finset α => (S.card : ℚ) - (kept F S).card - (kept G S).card
  obtain ⟨S,m,high⟩ := exists_max_image C.powerset net ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨S,mem_powerset.mp m,?_⟩
  have unit : (∑ T ∈ C.powerset, chance C p T) = 1 := by
    simpa using inclusion p ∅ (empty_subset C)
  have avg : (∑ T ∈ C.powerset, chance C p T * net T) ≤ ∑ T ∈ C.powerset, chance C p T * net S :=
    sum_le_sum fun T mt => mul_le_mul_of_nonneg_left (high T mt)
      (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
  rw [← sum_mul,unit,one_mul] at avg
  unfold net at avg
  simp only [mul_sub,sum_sub_distrib,thin_card,thin_edges p F hf,thin_edges p G hg] at avg
  exact avg

theorem delete (S : Finset α) (H : Finset (Finset α))
    (ne : ∀ T ∈ H, T.Nonempty) :
    ∃ B ⊆ S, (∀ T ∈ H, ¬ T ⊆ B) ∧ S.card ≤ B.card + H.card := by
  let pick : ↥H → α := fun T => (ne T.val T.property).choose
  let D := H.attach.image pick
  refine ⟨S \ D,sdiff_subset,?_,?_⟩
  · intro T m sub
    let t : ↥H := ⟨T,m⟩
    have hit : pick t ∈ T := (ne T m).choose_spec
    exact (mem_sdiff.mp (sub hit)).2 (mem_image_of_mem pick (mem_attach H t))
  · have hd : D.card ≤ H.card := card_image_le.trans card_attach.le
    have he := card_le_card (show S ⊆ (S \ D) ∪ D by
      intro x mx
      by_cases e : x ∈ D
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mx,e⟩))
    exact he.trans ((card_union_le ..).trans (Nat.add_le_add_left hd _))
end Sampling

variable {n : ℕ}

def Separated (r : ℕ) (C : Finset (W n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (agreements x y).card + r ≤ n

noncomputable def close (r : ℕ) (C : Finset (W n)) :=
  (C.powersetCard 2).filter fun T => ¬ Separated r T

noncomputable def bad (r : ℕ) (C : Finset (W n)) :=
  (C.powersetCard 3).filter fun T => Separated r T ∧ ¬ Trifferent T

noncomputable def yieldAt (r : ℕ) (p : ℚ) (C : Finset (W n)) : ℚ :=
  p * C.card - p^2 * (close r C).card - p^3 * (bad r C).card

theorem alteration (r : ℕ) (C : Finset (W n)) {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ B ⊆ C, Trifferent B ∧ Separated r B ∧ yieldAt r p C ≤ B.card := by
  let F := close r C
  let G := bad r C
  have hf : ∀ T ∈ F, T ⊆ C ∧ T.card = 2 :=
    fun _ m => mem_powersetCard.mp (mem_filter.mp m).1
  have hg : ∀ T ∈ G, T ⊆ C ∧ T.card = 3 :=
    fun _ m => mem_powersetCard.mp (mem_filter.mp m).1
  obtain ⟨S,sc,bound⟩ := thin hp hp' hf hg
  have ne : ∀ T ∈ kept F S ∪ kept G S, T.Nonempty := by
    intro T mt
    apply card_pos.mp
    rcases mem_union.mp mt with u|u
    · rw [(hf T (mem_filter.mp u).1).2]; decide
    · rw [(hg T (mem_filter.mp u).1).2]; decide
  obtain ⟨B,bs,safe,cap⟩ := delete S _ ne
  have bc := bs.trans sc
  have sep : Separated r B := by
    intro x mx y my xy
    by_contra no
    have sub : ({x,y} : Finset (W n)) ⊆ B := insert_subset mx (singleton_subset_iff.mpr my)
    have fail : ¬ Separated r {x,y} := fun h => no (h x (by simp) y (by simp) xy)
    have m : ({x,y} : Finset (W n)) ∈ F := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub.trans bc,by simp [xy]⟩,fail⟩
    exact safe _ (mem_union_left _ (mem_filter.mpr ⟨m,sub.trans bs⟩)) sub
  refine ⟨B,bc,?_,sep,?_⟩
  · intro x mx y my z mz xy xz yz
    by_contra no
    have sub : ({x,y,z} : Finset (W n)) ⊆ B := insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz))
    have fail : ¬ Trifferent {x,y,z} :=
      fun h => no (h x (by simp) y (by simp) z (by simp) xy xz yz)
    have m : ({x,y,z} : Finset (W n)) ∈ G := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub.trans bc,by simp [xy,xz,yz]⟩,
        fun u mu v mv => sep u (sub mu) v (sub mv),fail⟩
    exact safe _ (mem_union_right _ (mem_filter.mpr ⟨m,sub.trans bs⟩)) sub
  · have cap' : (S.card : ℚ) ≤ B.card + ((kept F S).card + (kept G S).card : ℚ) := by
      exact_mod_cast cap.trans (Nat.add_le_add_left (card_union_le ..) _)
    exact bound.trans (by linarith)

end Contact399
