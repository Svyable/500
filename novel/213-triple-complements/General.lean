import Envelope
open Finset
namespace Atlas213

theorem ramp {m n k : ℕ} (hk : k+1 < m) (b P : ℤ)
    (W : MatrixCounts (Fin m)) (nn : ∀ e ∈ univ.powersetCard k, 0 ≤ W e)
    (cap : ∀ t ∈ univ.powersetCard (k+1), level t k W ≤ b)
    (sz : level univ k W = P)
    (hn : P ≤ n) (hl : (n:ℤ) ≤ b*m.choose (k+1))
    (start : b*m.choose (k+1) < ((m:ℤ)-(k+1))*(P+1)+n) :
    Exact m n k b (((m:ℤ)-(k+1))*n + (b*m.choose (k+1)-n)/((m:ℤ)-(k+1))) := by
  have pos : 0 < (m:ℤ)-(k+1) := by omega
  have l : (b*m.choose (k+1)-n)/((m:ℤ)-(k+1)) ≤ P := by
    have lt : (b*m.choose (k+1)-n)/((m:ℤ)-(k+1)) < P+1 := by
      rw [Int.ediv_lt_iff_lt_mul pos]
      linarith only [start]
    omega
  have h := envelope hk b P W nn cap sz hn hl (by
    intro F _ _ inc
    apply le_trans _ l
    rw [Int.le_ediv_iff_mul_le pos]
    linarith only [inc])
  rw [min_eq_right l] at h
  exact h

theorem uniformCap {m k : ℕ} (a : ℤ) (t : Finset (Fin m)) (ht : t.card = k+1) :
    level t k (fun _ => a) = ((k:ℤ)+1)*a := by
  unfold level
  rw [sum_const,nsmul_eq_mul,card_powersetCard,ht,← Nat.choose_symm (show k ≤ k+1 by omega),
    show k+1-k = 1 by omega,Nat.choose_one_right]
  push_cast; rfl

theorem divisible {m n k : ℕ} (hk : k+1 < m) (a : ℤ) (ha : 0 ≤ a)
    (hn : a*m.choose k ≤ n) (hl : (n:ℤ) ≤ ((k:ℤ)+1)*a*m.choose (k+1)) :
    Exact m n k (((k:ℤ)+1)*a)
      (((m:ℤ)-(k+1))*n + (((k:ℤ)+1)*a*m.choose (k+1)-n)/((m:ℤ)-(k+1))) := by
  let s := (univ : Finset (Fin m))
  have c : s.card = m := card_fin _
  have eq : ∀ t ∈ s.powersetCard (k+1), level t k (fun _ => a) = ((k:ℤ)+1)*a :=
    fun t ht => uniformCap a t (mem_powersetCard.mp ht).2
  have sz : level s k (fun _ => a) = a*m.choose k := by
    unfold level
    rw [sum_const,nsmul_eq_mul,card_powersetCard,c,mul_comm]
  apply ramp hk _ _ (fun _ => a) (fun _ _ => ha) (fun t ht => (eq t ht).le) sz hn hl
  have h := sum_congr rfl eq
  rw [usage s k (by omega),sz,sum_const,nsmul_eq_mul,card_powersetCard,c] at h
  linarith only [hn,h,show (k:ℤ)+1 < m by omega]

theorem beyond {m n k : ℕ} (hk : k+1 < m) (b : ℤ) (hb : 0 ≤ b)
    (hn : b*m.choose (k+1) ≤ n) :
    Exact m n k b (((m:ℤ)-(k+1))*n + b*m.choose (k+1)-n) := by
  let s := (univ : Finset (Fin m))
  have c : s.card = m := card_fin _
  apply transfer hk
  · intro F ok size
    have t := incidence s (k+1) (by omega) b F ok 1 le_rfl (by omega)
    change cols s F = n at size
    rw [c,size] at t
    push_cast at t
    change ones s F ≤ _
    linarith only [t]
  obtain ⟨e,sub,sz⟩ := exists_subset_card_eq (show k+2 ≤ s.card by omega)
  let F := fun t : Finset (Fin m) =>
    (if t.card = k+1 then b else 0) + (if t = e then (n:ℤ)-b*m.choose (k+1) else 0)
  have nn (t) : 0 ≤ F t := by unfold F; split_ifs <;> omega
  refine ⟨F,⟨nn,?_⟩,?_,?_⟩
  · intro t ht
    have h := (mem_powersetCard.mp ht).2
    unfold cols
    rw [sum_eq_single t]
    · have ne : t ≠ e := by rintro rfl; omega
      simp [F,h,ne]
    · intro u hu hne
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu,hne⟩)
      have ne : u ≠ e := by rintro rfl; omega
      simp [F,ne,show u.card ≠ k+1 by omega]
    · simp
  · change cols s F = _
    unfold cols F
    rw [sum_add_distrib,layer s (k+1) (fun _ => b),sum_const,nsmul_eq_mul,card_powersetCard,c]
    simp [sub,mul_comm]
  · change ones s F = _
    unfold ones F
    simp_rw [mul_add]
    rw [sum_add_distrib,weigh s (k+1) (fun _ => b)]
    unfold level
    rw [sum_const,nsmul_eq_mul,card_powersetCard,c]
    simp [mul_ite,sub,sz]; ring

#print axioms divisible
#print axioms beyond
end Atlas213
