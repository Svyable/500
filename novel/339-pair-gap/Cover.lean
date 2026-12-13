module

public import Cycles

@[expose] public section

namespace MatchingGap.Cover
open Finset Cycles
open scoped Classical

def Valid (S : Finset ℕ) (E : ℕ → ℕ → Edge) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → k ≠ i →
    Fit (E i j) (E j k) (E k i)

def targets (S : Finset ℕ) (E : ℕ → ℕ → Edge) (i : ℕ) :=
  S.filter fun j => i ≠ j ∧ 0 ∈ E i j

def marked (S : Finset ℕ) (E : ℕ → ℕ → Edge) :=
  ∑ i ∈ S, (targets S E i).card

private theorem amgm (a b : ℕ) : 4*(a*b) ≤ (a+b)*(a+b) := by
  have ordered (u v : ℕ) (h : u ≤ v) : 4*(u*v) ≤ (u+v)*(u+v) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm d u]
    omega
  rcases le_total a b with h|h
  · exact ordered a b h
  · rw [Nat.mul_comm a b,Nat.add_comm a b]
    exact ordered b a h

private theorem back {S : Finset ℕ} {E : ℕ → ℕ → Edge} (h : Valid S E)
    {i j k : ℕ} (hi : i ∈ S) (hj : j ∈ targets S E i) (hk : k ∈ targets S E j) :
    k = i := by
  obtain ⟨js,ij,ij0⟩ := mem_filter.mp hj
  obtain ⟨ks,jk,jk0⟩ := mem_filter.mp hk
  by_contra ki
  have z := h i hi j js k ks ij jk ki 1
  have pos {e : Edge} (he : 0 ∈ e) : 0 < height e 1 :=
    card_pos.mpr ⟨0,mem_inter.mpr ⟨he,by decide⟩⟩
  have := pos ij0
  have := pos jk0
  omega

/-- At the first prefix a marked two-step walk must be a return.
Either every row has at most one mark or all targets of a largest row
are sinks. The three-label exception uses the impossibility of an odd
set partitioning into digons. -/
theorem first_prefix {S : Finset ℕ} {E : ℕ → ℕ → Edge} (h : Valid S E)
    (sz : 3 ≤ S.card) : 4 * marked S E ≤ S.card * S.card := by
  let f := fun i => (targets S E i).card
  obtain ⟨a,ha,ma⟩ := exists_max_image S f (card_pos.mp (by omega))
  change 4 * (∑ i ∈ S, f i) ≤ _
  by_cases small : f a ≤ 1
  · have one (i) (hi : i ∈ S) := (ma i hi).trans small
    have le : (∑ i ∈ S, f i) ≤ S.card := (sum_le_sum one).trans (by simp)
    by_cases four : 4 ≤ S.card
    · exact (Nat.mul_le_mul_left _ le).trans (Nat.mul_le_mul_right _ four)
    have three : S.card = 3 := by omega
    rw [three]
    by_contra! bad
    have live (i) (hi : i ∈ S) : (targets S E i).Nonempty := by
      apply card_pos.mp
      have z : (∑ j ∈ S.erase i, f j) ≤ (S.erase i).card :=
        (sum_le_sum (fun j hj => one j (mem_of_mem_erase hj))).trans (by simp)
      rw [card_erase_of_mem hi] at z
      rw [← add_sum_erase S f hi] at bad
      change 0 < f i
      omega
    obtain ⟨b,hb⟩ := live a ha
    have bs := (mem_filter.mp hb).1
    have ab := (mem_filter.mp hb).2.1
    obtain ⟨c,hc⟩ := live b bs
    have ca := back h ha hb hc
    subst c
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((S.erase a).erase b).card by
      rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,bs⟩),card_erase_of_mem ha,three]; decide)
    obtain ⟨db,hd'⟩ := mem_erase.mp hd
    obtain ⟨da,ds⟩ := mem_erase.mp hd'
    obtain ⟨e,he⟩ := live d ds
    have es := (mem_filter.mp he).1
    have de := (mem_filter.mp he).2.1
    have ea : e ≠ a := by
      rintro rfl
      exact db (back h ds he hb).symm
    have eb : e ≠ b := by
      rintro rfl
      exact da (back h ds he hc).symm
    have z := card_pos.mpr (show (((S.erase a).erase b).erase d).Nonempty from
      ⟨e,mem_erase.mpr ⟨de.symm,mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,es⟩⟩⟩⟩)
    rw [card_erase_of_mem hd, card_erase_of_mem (mem_erase.mpr ⟨ab.symm,bs⟩),
      card_erase_of_mem ha,three] at z
    omega
  · let D := targets S E a
    have sub : D ⊆ S := filter_subset _ _
    have sink (i) (hi : i ∈ D) : f i = 0 := by
      by_contra bad
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (targets S E i).card from Nat.pos_of_ne_zero bad)
      have ja := back h ha hi hj
      subst j
      have sub' : D ⊆ {i} := fun _ hm => mem_singleton.mpr (back h (sub hi) hj hm)
      exact small ((card_le_card sub').trans (by simp))
    rw [← sum_sdiff sub, sum_eq_zero sink, Nat.add_zero]
    have z : (∑ i ∈ S \ D, f i) ≤ (S \ D).card * D.card :=
      (sum_le_sum (fun i hi => ma i (mem_sdiff.mp hi).1)).trans (by simp [f,D])
    have eq : (S \ D).card + D.card = S.card := by
      rw [card_sdiff_of_subset sub]; exact Nat.sub_add_cancel (card_le_card sub)
    apply (Nat.mul_le_mul_left 4 z).trans
    simpa only [eq] using amgm (S \ D).card D.card

def slots (S : Finset ℕ) := S.card * (S.card-1)
def cost (S : Finset ℕ) := S.card * S.card / 2

/-- Even rounding down the RHS, every nontrivial directed-cycle
template has strict slack against weights 3 at zero and 1 elsewhere,
in units of a third. -/
theorem slack {S : Finset ℕ} {E : ℕ → ℕ → Edge} (h : Valid S E) (sz : 3 ≤ S.card) :
    slots S + 2*marked S E < 3*cost S := by
  have h₁ := first_prefix h sz
  unfold slots cost
  rw [Nat.mul_sub,Nat.mul_one]
  have h₂ := Nat.mul_le_mul_left S.card (show 1 ≤ S.card by omega)
  rw [Nat.mul_one] at h₂
  by_cases ht : S.card = 3
  · simp only [ht] at h₁ ⊢
    omega
  omega

theorem layer_identity (k : ℕ) :
    (3*k+4).choose (k+1) + 2 * (3*k+3).choose k =
    3 * ((3*k+4).choose (k+1) - (3*k+2).choose (k+1)) := by
  have ratio : (3*k+2).choose (k+1) = 2 * (3*k+2).choose k := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+1)
    rw [Nat.choose_succ_right_eq, show 3*k+2 - k = 2*(k+1) by omega]
    ac_rfl
  have iden : (3*k+4).choose (k+1) =
      (3*k+3).choose k + ((3*k+2).choose k + (3*k+2).choose (k+1)) := by
    rw [← Nat.choose_succ_succ', ← Nat.choose_succ_succ']
  omega

/-- No finite nonnegative sum of directed-cycle cuts and individual
upper bounds can cover the full layer at the two-star cost. We allow
overcoverage, arbitrary repetitions and denominators cleared by L.
Only the total demand and the demand on the first star are needed. -/
theorem no_cycle_cover {ι : Type} (I : Finset ι) (S : ι → Finset ℕ)
    (E : ι → ℕ → ℕ → Edge) (w : ι → ℕ) (k L B : ℕ) (pos : 0 < L)
    (valid : ∀ i ∈ I, Valid (S i) (E i)) (size : ∀ i ∈ I, 3 ≤ (S i).card)
    (total : L * (3*k+4).choose (k+1) ≤ B + ∑ i ∈ I, w i * slots (S i))
    (star : L * (3*k+3).choose k ≤ B + ∑ i ∈ I, w i * marked (S i) (E i)) :
    L * ((3*k+4).choose (k+1) - (3*k+2).choose (k+1)) <
      B + ∑ i ∈ I, w i * cost (S i) := by
  by_cases alive : ∃ i ∈ I, 0 < w i
  · have z : (∑ i ∈ I, w i * (slots (S i) + 2*marked (S i) (E i))) <
        ∑ i ∈ I, w i * (3 * cost (S i)) := by
      apply sum_lt_sum
      · exact fun i hi => Nat.mul_le_mul_left _ (slack (valid i hi) (size i hi)).le
      · obtain ⟨i,hi,wi⟩ := alive
        exact ⟨i,hi,Nat.mul_lt_mul_of_pos_left (slack (valid i hi) (size i hi)) wi⟩
    simp only [Nat.mul_add, mul_left_comm (w _) 2, mul_left_comm (w _) 3,
      sum_add_distrib, ← mul_sum] at z
    have eq := congrArg (L * ·) (layer_identity k)
    simp only [Nat.mul_add, mul_left_comm L 2, mul_left_comm L 3] at eq
    omega
  · push Not at alive
    have zero (i) (hi : i ∈ I) : w i * slots (S i) = 0 := by rw [Nat.eq_zero_of_le_zero (alive i hi),zero_mul]
    rw [sum_eq_zero zero, Nat.add_zero] at total
    have lt : (3*k+4).choose (k+1) - (3*k+2).choose (k+1) < (3*k+4).choose (k+1) :=
      Nat.sub_lt (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact (Nat.mul_lt_mul_of_pos_left lt pos).trans_le (total.trans (Nat.le_add_right _ _))

end MatchingGap.Cover
