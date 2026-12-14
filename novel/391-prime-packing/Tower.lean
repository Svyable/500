import Recurrence

/-! A single sequence, fixed before choosing a target or a miss rate. -/
namespace PrimePatterns.Selection
open Finset
open scoped Classical

/-- Every integer mean-cost bound descends to some translated copy. -/
def Transfers (B H : Finset ℕ) : Prop :=
  ∀ (f : ℕ → ℕ) (c : ℕ), (∑ b ∈ B, f b) ≤ c*B.card →
    ∃ z : ℕ, (∑ t ∈ H, f (z+t)) ≤ c*H.card

variable {A B H T : Finset ℕ} {q : ℕ}

theorem Transfers.refl (A : Finset ℕ) : Transfers A A := by
  intro f c h
  exact ⟨0,by simpa using h⟩

theorem Transfers.trans (h : Transfers B A) (g : Transfers A H) : Transfers B H := by
  intro f c hcost
  obtain ⟨z,hz⟩ := h f c hcost
  obtain ⟨x,hx⟩ := g (fun i => f (z+i)) c hz
  exact ⟨z+x,by simpa only [Nat.add_assoc] using hx⟩

private theorem sum_copies (f : ℕ → ℕ) (T : Finset ℕ)
    (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ q) :
    (∑ x ∈ packed 0 q T H, f x) = ∑ i ∈ T, ∑ t ∈ H, f (i*q+t) := by
  rw [packed, sum_image (inj 0 T hi),sum_product]
  simp only [put,startAt,Nat.zero_add]

theorem transfers_base (ht : 0 < T.card) (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ q) :
    Transfers (packed 0 q T H) H := by
  intro f c h
  rw [sum_copies f T hi, packed_size 0 T hi, Nat.mul_left_comm c] at h
  have he : (∑ i ∈ T, ∑ t ∈ H, f (i*q+t)) ≤ ∑ _i ∈ T, c * H.card := by
    simpa only [sum_const,Nat.nsmul_eq_mul] using h
  obtain ⟨i,_,hh⟩ := exists_le_of_sum_le (card_pos.mp ht) he
  exact ⟨i*q,hh⟩

/-- Sum over the new coordinate *before* extracting a translate in the
old coordinates. This gives one common shift for the entire new grid. -/
theorem Transfers.grid (h : Transfers A H) (T : Finset ℕ)
    (ha : ∀ t ∈ A, 1 ≤ t ∧ t ≤ q) (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ q) :
    Transfers (packed 0 q T A) (packed 0 q T H) := by
  intro f c hcost
  rw [sum_copies f T ha,sum_comm,packed_size 0 T ha,← Nat.mul_assoc] at hcost
  obtain ⟨z,hz⟩ := h (fun t => ∑ i ∈ T, f (i*q+t)) (c*T.card) hcost
  refine ⟨z,?_⟩
  rw [sum_copies _ T hi,sum_comm,packed_size 0 T hi,← Nat.mul_assoc]
  simpa only [Nat.add_left_comm z] using hz

theorem repeat_admissible (ha : Admissible A) (hi : ∀ t ∈ A, 1 ≤ t ∧ t ≤ q)
    (hd : (T.card*A.card).factorial ∣ q) : Admissible (packed 0 q T A) := by
  intro p hp
  by_cases hle : p ≤ T.card*A.card
  · have dvd := dvd_trans (Nat.dvd_factorial hp.pos hle) hd
    obtain ⟨r,hr,hr'⟩ := ha p hp
    refine ⟨r,hr,?_⟩
    intro u hu
    obtain ⟨⟨i,t⟩,hit,rfl⟩ := mem_image.mp hu
    have hdiv : p ∣ i*q := dvd_mul_of_dvd_right dvd i
    change (0+i*q+t)%p ≠ r
    rw [Nat.zero_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod]
    exact hr' t (mem_product.mp hit).2
  · exact large_prime (by rw [packed_size 0 T hi]; omega)

def GridFor (d D : ℕ) (T : Finset ℕ) : Prop :=
  0 < T.card ∧ ∀ P : ℕ → Prop, T.card < D*toll T P →
    ∃ S ⊆ T, Cube d S ∧ ∀ i ∈ S, P i

/-- A countable chain whose later stages test every earlier grid. -/
theorem tower_exists (ph : Positive H) (hn : 0 < H.card) :
    ∃ J : ℕ → Finset ℕ, (∀ n, Positive (J n) ∧ 0 < (J n).card) ∧
      ∀ d D L : ℕ, 0 < D → ∃ q ≥ max L (H.sup id), ∃ T, GridFor d D T ∧
        ∃ m, ∀ n ≥ m, Transfers (J n) (packed 0 q T H) := by
  have grid (n : ℕ) : ∃ T, GridFor n.unpair.1 (n.unpair.2.unpair.1+1) T := by
    obtain ⟨T,ht,_,g⟩ := cube_grid n.unpair.1 (n.unpair.2.unpair.1+1) (by omega)
    exact ⟨T,ht,g⟩
  choose G hg using grid
  let stride := fun (n : ℕ) (A : Finset ℕ) =>
    (n.unpair.2.unpair.2 + H.sup id + A.sup id) * ((G n).card*A.card).factorial
  let J : ℕ → Finset ℕ := Nat.rec H fun n A => packed 0 (stride n A) (G n) A
  have wide (n : ℕ) : n.unpair.2.unpair.2 + H.sup id + (J n).sup id ≤ stride n (J n) :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have step (n : ℕ) : J (n+1) = packed 0 (stride n (J n)) (G n) (J n) := rfl
  have bounds (n : ℕ) (hp : Positive (J n)) :
      ∀ t ∈ J n, 1 ≤ t ∧ t ≤ stride n (J n) :=
    fun t h => ⟨hp.2 t h,(le_sup (f := id) h).trans ((Nat.le_add_left _ _).trans (wide n))⟩
  have valid (n : ℕ) : Positive (J n) ∧ 0 < (J n).card := by
    induction n with
    | zero => exact ⟨ph,hn⟩
    | succ n ih =>
      rw [step,packed_size 0 _ (bounds n ih.1)]
      refine ⟨⟨repeat_admissible ih.1.1 (bounds n ih.1) (dvd_mul_left _ _),?_⟩,
        Nat.mul_pos (hg n).1 ih.2⟩
      intro t ht
      obtain ⟨⟨i,u⟩,hu,rfl⟩ := mem_image.mp ht
      exact (ih.1.2 u (mem_product.mp hu).2).trans (Nat.le_add_left _ _)
  have down (m n : ℕ) (h : m ≤ n) : Transfers (J n) (J m) := by
    induction n,h using Nat.le_induction with
    | base => exact Transfers.refl _
    | succ n _ ih =>
      rw [step]
      exact (transfers_base (hg n).1 (bounds n (valid n).1)).trans ih
  refine ⟨J,valid,?_⟩
  intro d D L hD
  let m := Nat.pair d (Nat.pair (D-1) L)
  have hw := wide m
  have hg' : GridFor d D (G m) := by
    simpa only [m,Nat.unpair_pair,Nat.sub_add_cancel hD] using hg m
  have he : m.unpair.2.unpair.2 = L := by simp [m]
  rw [he] at hw
  refine ⟨stride m (J m),by omega,G m,hg',m+1,?_⟩
  intro n hn'
  apply (down _ _ hn').trans
  rw [step]
  have base : Transfers (J m) H := down 0 m (Nat.zero_le _)
  apply base.grid _ (bounds m (valid m).1)
  intro t ht
  have hle : t ≤ H.sup id := le_sup (f := id) ht
  exact ⟨ph.2 _ ht,by omega⟩

end PrimePatterns.Selection
