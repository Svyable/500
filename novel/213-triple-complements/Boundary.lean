import Tail
open Finset
namespace Atlas213

variable {α : Type} [DecidableEq α]

private def hit (u e : Finset α) : ℤ := if e ⊆ u then 1 else 0

private theorem hitCount {s u : Finset α} (us : u ⊆ s) (k : ℕ) :
    ∑ e ∈ s.powersetCard k, hit u e = (u.card.choose k : ℤ) := by
  unfold hit
  rw [sum_boole]
  have eq : (s.powersetCard k).filter (· ⊆ u) = u.powersetCard k := by
    ext e
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans us,h.2⟩,h.1⟩⟩
  rw [eq,card_powersetCard]

private def special (u : Finset α) (a : ℤ) (Q : MatrixCounts α) (e : Finset α) : ℤ :=
  (if e.card = 1 then hit u e else 0) +
  (if e.card = 2 then a - hit u e else 0) +
  (if e.card = 3 then Q e else 0)

private theorem special_count {s u : Finset α} (us : u ⊆ s) (hu : u.card = 3)
    (a : ℤ) (Q : MatrixCounts α) :
    cols s (special u a Q) = base s a + ∑ e ∈ s.powersetCard 3, Q e ∧
    gain s (special u a Q) = base s a + 3 := by
  have one := hitCount us 1
  have two := hitCount us 2
  rw [hu,show Nat.choose 3 1 = 3 by decide] at one
  rw [hu,show Nat.choose 3 2 = 3 by decide] at two
  have pair : (∑ e ∈ s.powersetCard 2, (a - hit u e)) = base s a - 3 := by
    rw [sum_sub_distrib,two,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm _ a]
    norm_num [base]
  constructor
  · unfold cols special
    rw [sum_add_distrib,sum_add_distrib,layer,layer s 2 (fun e => a - hit u e),layer,one,pair]
    norm_num
  · have h (e : Finset α) : (3-(e.card:ℤ))*special u a Q e =
        2*(if e.card = 1 then hit u e else 0) + (if e.card = 2 then a-hit u e else 0) := by
      by_cases h : e.card = 1
      · norm_num [special,h]
      by_cases j : e.card = 2
      · norm_num [special,j]
      by_cases l : e.card = 3
      · norm_num [special,l]
      simp [special,h,j,l]
    unfold gain
    simp_rw [h]
    rw [sum_add_distrib,← mul_sum,layer,layer s 2 (fun e => a - hit u e),one,pair]
    norm_num
    ring

private theorem special_free {s u w : Finset α} (hu : u.card = 3) (dj : Disjoint u w)
    (a : ℤ) (ha : 1 ≤ a) (Q : MatrixCounts α) (nn : ∀ e, 0 ≤ Q e)
    (b : ∀ e ∈ s.powersetCard 3, Q e ≤ if e = u ∨ e = w then 1 else 0) :
    Free s a (special u a Q) := by
  constructor
  · intro e
    have := nn e
    unfold special hit
    split_ifs <;> omega
  intro t ht
  have hq := b t ht
  have sz := (mem_powersetCard.mp ht).2
  rw [cols_three t sz]
  by_cases eq : t = u
  · subst t
    have l := (special_count (Subset.refl u) hu a Q).1
    rw [show u.powersetCard 3 = {u} by rw [← hu,powersetCard_self], sum_singleton] at l
    rw [← cols_three _ sz,l]
    unfold base
    rw [hu,show Nat.choose 3 2 = 3 by decide]
    norm_num at hq ⊢
    omega
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp sz
  have qone : Q {i,j,k} ≤ 1 := by split at hq <;> omega
  have vanish (h : i ∈ u ∨ j ∈ u ∨ k ∈ u) : Q {i,j,k} ≤ 0 := by
    have ne : ({i,j,k} : Finset α) ≠ w := by
      intro same
      have := disjoint_left.mp dj
      rcases h with hi|hj|hk
      · exact this hi (by rw [← same]; simp)
      · exact this hj (by rw [← same]; simp)
      · exact this hk (by rw [← same]; simp)
    simpa [eq,ne] using hq
  rw [pair_three i j k ij ik jk,sum_insert (by simp [ij,ik]),
    sum_insert (by simpa using jk),sum_singleton]
  have notall : ¬ ({i,j,k} : Finset α) ⊆ u := by
    intro sub
    exact eq (eq_of_subset_of_card_le sub (by omega))
  simp only [insert_subset_iff,singleton_subset_iff] at notall
  have it : ({i,j,k} : Finset α).card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  simp [special,hit,insert_subset_iff,ij,ik,jk,it]
  by_cases h : i ∈ u ∨ j ∈ u ∨ k ∈ u
  · have := vanish h
    split_ifs <;> grind
  · push Not at h
    simp [h.1,h.2.1,h.2.2]
    linarith only [qone]

theorem boundary (s : Finset α) (hs : 6 ≤ s.card) (a : ℤ) (ha : 1 ≤ a)
    (n : ℤ) (lo : base s a ≤ n) (hi : n ≤ base s a + 2) :
    ∃ F : MatrixCounts α, Free s a F ∧ cols s F = n ∧ gain s F = base s a + 3 := by
  obtain ⟨u,us,hu⟩ := exists_subset_card_eq (show 3 ≤ s.card by omega)
  obtain ⟨w,ws,hw⟩ := exists_subset_card_eq (show 3 ≤ (s \ u).card by rw [card_sdiff_of_subset us]; omega)
  have dj : Disjoint u w := disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (ws k)).2 h)
  have ne : u ≠ w := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by omega)
    intro e
    exact disjoint_left.mp dj hx (e ▸ hx)
  let r := fun e => if e = u ∨ e = w then (1:ℤ) else 0
  have total : ∑ e ∈ s.powersetCard 3, r e = 2 := by
    have h : (s.powersetCard 3).filter (fun e => e = u ∨ e = w) = {u,w} := by
      ext e
      simp only [mem_filter,mem_insert,mem_singleton]
      refine ⟨And.right, fun he => ⟨?_,he⟩⟩
      rcases he with rfl|rfl
      · exact mem_powersetCard.mpr ⟨us,hu⟩
      · exact mem_powersetCard.mpr ⟨ws.trans sdiff_subset,hw⟩
    unfold r
    rw [sum_boole,h]
    simp [ne]
  obtain ⟨Q,nn,b,t⟩ := thin (s.powersetCard 3) r (by intro i _; unfold r; split <;> decide)
    (n-base s a) (by omega) (by omega)
  obtain ⟨p,q⟩ := special_count us hu a Q
  exact ⟨_,special_free hu dj a ha Q nn b,by omega,q⟩

end Atlas213
