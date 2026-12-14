import Envelope
import Bipartite
open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

theorem offsetTwo (s : Finset α) (hs : 6 ≤ s.card) (a : ℤ) (F : MatrixCounts α)
    (ok : Feasible s 3 (3*a+2) F) :
    gain s F ≤ base s a + (s.card:ℤ)*s.card/4 := by
  obtain ⟨M,_,_,tri,sz⟩ := matching s
  let f := fun e => F e - a + F ∅ * M e
  let v := fun i => F {i}
  have cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + v i + v j + v k ≤ 1+1 := by
    intro i hi j hj k hk ij ik jk
    have e : ({i,j,k} : Finset α).card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
    have t := ok.2 {i,j,k} (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hi,hj,hk],e⟩)
    rw [cols_three _ e,pair_three i j k ij ik jk,sum_insert (by simp [ij,ik]),
      sum_insert (by simpa using jk),sum_singleton] at t
    unfold f v
    linarith only [t,ok.1 {i,j,k},mul_le_mul_of_nonneg_left (tri i j k ij ik jk) (ok.1 ∅)]
  have cost : pairs s f = pairs s F - base s a + F ∅ * ((s.card:ℤ)/2) := by
    unfold f pairs base
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_powersetCard]
    unfold pairs at sz
    rw [sz,mul_comm a]
  have h := chargedTwo s (by omega) f v (fun i => ok.1 {i}) cap
  obtain ⟨p,q⟩ := small s F ok.1
  have u := ok.1 ∅
  have m : 3 ≤ (s.card:ℤ)/2 := by omega
  have l := mul_le_mul_of_nonneg_left m u
  unfold v at h
  linarith only [h,cost,p,l,u]

theorem residueTwo {m n : ℕ} (hm : 6 ≤ m) (a : ℤ) (ha : 0 ≤ a)
    (hn : a*m.choose 2 + (m:ℤ)*m/4 ≤ n) (hl : (n:ℤ) ≤ (3*a+2)*m.choose 3) :
    Exact m n 2 (3*a+2) (((m:ℤ)-3)*n +
      min (a*m.choose 2 + (m:ℤ)*m/4) (((3*a+2)*m.choose 3-n)/((m:ℤ)-3))) := by
  obtain ⟨M,nn,tri,sz⟩ := balanced (univ : Finset (Fin m))
  let W := fun e => a + M e
  apply envelope (k := 2) (by omega) (3*a+2) _ W _ _ _ hn hl
  · intro F ok c _
    have h := offsetTwo univ (by rw [card_fin]; omega) a F ok
    unfold base at h
    rw [card_fin] at h
    rw [count_ones,card_fin,c]
    norm_num
    linarith only [h]
  · exact fun e he => add_nonneg ha (nn e he)
  · intro t ht
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp ht).2
    change pairs {i,j,k} W ≤ _
    rw [pair_three i j k ij ik jk]
    unfold W
    linarith only [tri i j k ij ik jk]
  · unfold level W
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,card_fin,mul_comm _ a]
    unfold pairs at sz
    rw [card_fin] at sz
    rw [sz]

#print axioms residueTwo
end Atlas213
