import Latin

/-! A constant nonzero imbalance in characteristic p forces connectivity
on p vertices. We grow just one component, counting edges as we go. -/

namespace PrimeRota.Flow
open Finset
open scoped Classical
variable {I E : Type} [DecidableEq I] [DecidableEq E]

lemma close (a b : E → I) (V T : Finset I) (S : Finset E) (sub : T ⊆ V)
    (inside : ∀ e ∈ S, a e ∈ V ∧ b e ∈ V) :
    ∃ W : Finset I, T ⊆ W ∧ W ⊆ V ∧ W.card ≤ T.card + S.card ∧
      ∀ e ∈ S, a e ∈ W ↔ b e ∈ W := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases ready : ∀ e ∈ S, a e ∈ T ↔ b e ∈ T
    · exact ⟨T,Subset.rfl,sub,Nat.le_add_right _ _,ready⟩
    obtain ⟨e,bad⟩ := not_forall.mp ready
    obtain ⟨he,ne⟩ := not_imp.mp bad
    let U := insert (a e) (insert (b e) T)
    have tu : T ⊆ U := fun x hx => by simp [U,hx]
    obtain ⟨ha,hb⟩ := inside e he
    have uv : U ⊆ V := insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,sub⟩⟩
    have size : U.card ≤ T.card+1 := by
      by_cases h : a e ∈ T
      · have h' : a e ∈ insert (b e) T := mem_insert_of_mem h
        unfold U
        rw [insert_eq_of_mem h']
        exact card_insert_le _ _
      have k : b e ∈ T := by by_contra e0; exact ne (iff_of_false h e0)
      unfold U
      rw [insert_eq_of_mem k]
      exact card_insert_le _ _
    obtain ⟨W,uw,wv,le,closed⟩ := ih (S.erase e) (erase_ssubset he) U uv
      (fun x hx => inside x (mem_erase.mp hx).2)
    rw [card_erase_of_mem he] at le
    have pos := card_pos.mpr (show S.Nonempty from ⟨e,he⟩)
    refine ⟨W,tu.trans uw,wv,by omega,?_⟩
    intro x hx
    by_cases xe : x = e
    · subst x
      exact iff_of_true (uw (by simp [U])) (uw (by simp [U]))
    exact closed x (mem_erase.mpr ⟨xe,hx⟩)

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

theorem divergence (V : Finset I) (S : Finset E) (a b : E → I) (w : E → K)
    (hp : 0 < p) (size : V.card = p) (inside : ∀ e ∈ S, a e ∈ V ∧ b e ∈ V)
    {c : K} (hc : c ≠ 0) (law : ∀ y ∈ V,
      (∑ e ∈ S with a e = y, w e) - (∑ e ∈ S with b e = y, w e) = c) :
    p-1 ≤ S.card := by
  obtain ⟨x,hx⟩ := card_pos.mp (hp.trans_eq size.symm)
  obtain ⟨W,xw,wv,le,closed⟩ := close a b V {x} S (singleton_subset_iff.mpr hx) inside
  have pos : 0 < W.card := card_pos.mpr ⟨x,xw (mem_singleton_self _)⟩
  have eq : (W.card : K) * c = 0 := by
    have h := sum_congr (show W = W from rfl) (fun y hy => law y (wv hy))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    rw [← h,sub_eq_zero]
    simp only [sum_filter]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro e he
    simp [closed e he]
  have dv := (CharP.cast_eq_zero_iff K p W.card).mp ((mul_eq_zero.mp eq).resolve_right hc)
  have lim := Nat.le_of_dvd pos dv
  rw [card_singleton] at le
  omega

end PrimeRota.Flow
