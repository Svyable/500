import Budget
open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

/-- A pair occupies one slot at each triple containing it. -/
theorem used (s : Finset α) (hs : 3 ≤ s.card) (P : MatrixCounts α) :
    ∑ t ∈ s.powersetCard 3, pairs t P = ((s.card:ℤ)-2)*pairs s P := by
  let f := fun e : Finset α => if e.card = 2 then P e else 0
  have h (t : Finset α) : cols t f = pairs t P := layer _ _ _
  simp_rw [← h]
  rw [exchange]
  unfold cols
  rw [mul_sum]
  apply sum_congr rfl
  intro e he
  by_cases eq : e.card = 2
  · rw [extensions s e (mem_powerset.mp he) (by omega),eq,show 3-(2:ℕ) = 1 by decide,
      Nat.choose_one_right,Nat.cast_sub (by omega)]
    norm_num
  · simp [f,eq]

omit [DecidableEq α] in
private theorem assemble (s : Finset α) (P Q : MatrixCounts α) :
    let F := fun e : Finset α =>
      (if e.card = 2 then P e else 0) + (if e.card = 3 then Q e else 0)
    cols s F = pairs s P + ∑ t ∈ s.powersetCard 3, Q t ∧ gain s F = pairs s P := by
  intro F
  constructor
  · unfold cols F pairs
    rw [sum_add_distrib,layer,layer]
  · unfold gain
    rw [← show (∑ e ∈ s.powerset, if e.card = 2 then P e else 0) = pairs s P from layer _ _ _]
    apply sum_congr rfl
    intro e _
    by_cases u : e.card = 2
    · norm_num [F,u]
    by_cases v : e.card = 3
    · norm_num [F,v]
    simp [F,u,v]

/-- Retain p pair columns from the complete baseline plus a matching,
then fill any desired number of remaining slots with triple columns. -/
theorem build (s : Finset α) (hs : 3 ≤ s.card) (a : ℤ) (ha : 0 ≤ a)
    (n p : ℤ) (hp : 0 ≤ p) (pn : p ≤ n) (top : p ≤ peak s a)
    (room : ((s.card:ℤ)-3)*p + n ≤ budget s a) :
    ∃ F : MatrixCounts α, Free s a F ∧ cols s F = n ∧ gain s F = p := by
  obtain ⟨M,b,_,tri,sz⟩ := matching s
  have full : (∑ e ∈ s.powersetCard 2, (a+M e)) = peak s a := by
    unfold peak base
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm _ a,← sz]
    rfl
  obtain ⟨P,np,bp,sp⟩ := thin (s.powersetCard 2) (fun e => a+M e)
    (fun i _ => add_nonneg ha (b i).1) p hp (top.trans_eq full.symm)
  change pairs s P = p at sp
  let r := fun t => 3*a+1 - pairs t P
  have nr : ∀ t ∈ s.powersetCard 3, 0 ≤ r t := by
    intro t ht
    obtain ⟨ts,sz'⟩ := mem_powersetCard.mp ht
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp sz'
    have hi : i ∈ s := ts (by simp)
    have hj : j ∈ s := ts (by simp)
    have hk : k ∈ s := ts (by simp)
    have bound (u v : α) (hu : u ∈ s) (hv : v ∈ s) (ne : u ≠ v) :
        P {u,v} ≤ a + M {u,v} := bp {u,v}
      (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hu,hv],card_eq_two.mpr ⟨u,v,ne,rfl⟩⟩)
    unfold r
    rw [pair_three i j k ij ik jk]
    linarith only [bound i j hi hj ij,bound i k hi hk ik,bound j k hj hk jk,tri i j k ij ik jk]
  have avail : n-p ≤ ∑ t ∈ s.powersetCard 3, r t := by
    unfold r
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,used s hs,sp]
    unfold budget at room
    linarith only [room]
  obtain ⟨Q,nq,bq,sq⟩ := thin (s.powersetCard 3) r nr (n-p) (by omega) avail
  let F := fun e : Finset α =>
    (if e.card = 2 then P e else 0) + (if e.card = 3 then Q e else 0)
  obtain ⟨c,g⟩ := assemble s P Q
  change cols s F = _ at c
  refine ⟨F,⟨?_,?_⟩,by rw [c,sq,sp]; ring,g.trans sp⟩
  · intro e
    unfold F
    apply add_nonneg
    · split <;> first | exact np e | exact le_rfl
    · split <;> first | exact nq e | exact le_rfl
  · intro t ht
    have eq := (assemble t P Q).1
    change cols t F = _ at eq
    have sz' := (mem_powersetCard.mp ht).2
    have top3 : t.powersetCard 3 = {t} := by rw [← sz',powersetCard_self]
    rw [eq,top3,sum_singleton]
    have := bq t ht
    unfold r at this
    omega

end Atlas213
