import Layers
open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

theorem fill (s : Finset α) (k : ℕ) (hk : k+1 < s.card) (b : ℤ)
    (W : MatrixCounts α) (nn : ∀ e ∈ s.powersetCard k, 0 ≤ W e)
    (cap : ∀ t ∈ s.powersetCard (k+1), level t k W ≤ b)
    (n p : ℤ) (np : 0 ≤ p) (pn : p ≤ n) (pw : p ≤ level s k W)
    (room : ((s.card:ℤ)-(k+1))*p+n ≤ b*s.card.choose (k+1)) :
    ∃ F, Feasible s (k+1) b F ∧ cols s F = n ∧
      ones s F = ((s.card:ℤ)-(k+1))*n+p := by
  obtain ⟨P,hP,uP,cP⟩ := thin _ W nn p np pw
  change level s k P = p at cP
  let r := fun t => b - level t k P
  have nr (t) (ht : t ∈ s.powersetCard (k+1)) : 0 ≤ r t := by
    apply sub_nonneg.mpr
    apply le_trans _ (cap t ht)
    apply sum_le_sum
    intro e he
    obtain ⟨et,sz⟩ := mem_powersetCard.mp he
    exact uP e (mem_powersetCard.mpr ⟨et.trans (mem_powersetCard.mp ht).1,sz⟩)
  have av : n-p ≤ ∑ t ∈ s.powersetCard (k+1), r t := by
    unfold r
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,usage s k hk,cP]
    linarith only [room]
  obtain ⟨Q,hQ,uQ,cQ⟩ := thin _ r nr (n-p) (by omega) av
  let F := fun e : Finset α =>
    (if e.card = k then P e else 0) + (if e.card = k+1 then Q e else 0)
  have eq (t) : cols t F = level t k P + level t (k+1) Q := by
    unfold cols F level
    rw [sum_add_distrib,layer,layer]
  change level s (k+1) Q = n-p at cQ
  refine ⟨F,⟨?_,?_⟩,by rw [eq,cP,cQ]; omega,?_⟩
  · intro e
    unfold F
    apply add_nonneg
    · split <;> first | exact hP e | exact le_rfl
    · split <;> first | exact hQ e | exact le_rfl
  · intro t ht
    rw [eq]
    have h : level t (k+1) Q = Q t := by
      unfold level
      rw [← (mem_powersetCard.mp ht).2,powersetCard_self,sum_singleton]
    rw [h]
    have := uQ t ht
    unfold r at this
    omega
  · unfold ones F
    simp_rw [mul_add]
    rw [sum_add_distrib,weigh,weigh,cP,cQ]
    push_cast
    ring

/-- Statements use actual columns, with k+1 rows left outside the forbidden set. -/
def Exact (m n k : ℕ) (b z : ℤ) :=
  let ok := fun A : Columns m n => ∀ r : Finset (Fin m), r.card = m-(k+1) →
    ((univ.filter (fun j => r ⊆ A j)).card:ℤ) ≤ b
  (∀ A, ok A → ((∑ j, (A j).card : ℕ):ℤ) ≤ z) ∧
  ∃ A, ok A ∧ ((∑ j, (A j).card : ℕ):ℤ) = z

theorem transfer {m n k : ℕ} (hk : k+1 < m) (b z : ℤ)
    (up : ∀ F : MatrixCounts (Fin m), Feasible univ (k+1) b F → cols univ F = n → ones univ F ≤ z)
    (lo : ∃ F : MatrixCounts (Fin m), Feasible univ (k+1) b F ∧ cols univ F = n ∧ ones univ F = z) :
    Exact m n k b z := by
  constructor
  · intro A ok
    obtain ⟨F,nn,h⟩ := encode A
    rw [← h.total]
    apply up F _ h.size
    refine ⟨nn,?_⟩
    intro t ht
    rw [h.rows]
    exact ok _ (by rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp ht).2])
  · obtain ⟨F,ok,c,e⟩ := lo
    obtain ⟨A,h⟩ := decode F ok.1 c
    refine ⟨A,?_,by rw [← h.total,e]⟩
    intro r hr
    have sz : rᶜ.card = k+1 := by rw [card_compl,Fintype.card_fin,hr]; omega
    have p := ok.2 rᶜ (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)
    rw [h.rows,compl_compl] at p
    exact p

end Atlas213
