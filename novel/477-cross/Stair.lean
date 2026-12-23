import Family
import Lift
import PivotProof
open List Clock
namespace Cross
theorem extend {l r xs} (h : sprout l r xs) (ys : List E)
    (t : ∀ L R : List Nat, (∀ i, i ∈ L ↔ i ∈ l ∨ ∃ e ∈ xs, e.1 = i) →
      (∀ i, i ∈ R ↔ i ∈ r ∨ ∃ e ∈ xs, e.2 = i) → sprout L R ys) :
    sprout l r (xs ++ ys) := by
  induction xs generalizing l r with
  | nil => exact t l r (by simp) (by simp)
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    simp only [sprout,Bool.and_eq_true,cons_append] at h ⊢
    refine ⟨h.1,ih h.2 ?_⟩
    intro L R a b
    apply t L R
    · intro u;rw [a];simp [eq_comm,or_left_comm,or_assoc,or_comm]
    · intro u;rw [b];simp [eq_comm,or_left_comm,or_assoc,or_comm]

theorem more {k xs} (tr : Trace k (k+2) xs) (hk : 2 ≤ k)
    (last : ∃ i, (i,k+1) ∈ xs) (tip : ∃ j, (k,j) ∈ xs) :
    Trace (k+2) (k+4) (xs ++ [(k+2,k+1),(k+2,k+4),(k+1,k+4),(k+1,k+3)]) := by
  have vv : valid k (k+2) xs := by cases tr with | step _ _ _ _ _ v => exact v
  simp only [valid,Bool.and_eq_true,beq_iff_eq,all_eq_true,decide_eq_true_eq] at vv
  have add (a b : Nat) (ys : List E) (le : k ≤ a) (lb : k+2 ≤ b)
      (len : k+(k+2)+ys.length = a+b)
      (bd : ∀ e ∈ ys, e.1 ≤ a ∧ 0 < e.2 ∧ e.2 ≤ b)
      (ok : ∀ L R : List Nat, k ∈ L → k+1 ∉ L → k+2 ∉ L →
        k+1 ∈ R → k+3 ∉ R → k+4 ∉ R → sprout L R ys) :
      valid a b (xs ++ ys) := by
    simp only [valid,Bool.and_eq_true,beq_iff_eq,all_eq_true,decide_eq_true_eq]
    refine ⟨⟨by rw [length_append,vv.1.1,len],?_⟩,extend vv.2 ys ?_⟩
    · intro e he
      rcases mem_append.mp he with h|h
      · have := vv.1.2 e h;omega
      · exact bd e h
    intro L R f g
    obtain ⟨i,hi⟩ := last
    obtain ⟨j,hj⟩ := tip
    apply ok
    · exact (f _).mpr (.inr ⟨_,hj,rfl⟩)
    · rw [f];simp;intro i he;have := vv.1.2 _ he;simp only at this;omega
    · rw [f];simp;intro i he;have := vv.1.2 _ he;simp only at this;omega
    · exact (g _).mpr (.inr ⟨_,hi,rfl⟩)
    · rw [g];simp;intro i he;have := vv.1.2 _ he;simp only at this;omega
    · rw [g];simp;intro i he;have := vv.1.2 _ he;simp only at this;omega
  have h1 : Trace k (k+3) (xs ++ [(k,k+3)]) := by
    refine Trace.step (u := (k,k+3)) (v := (k,k+3)) tr (by omega) (Perm.refl _) (perm_append_comm (l₁ := [(k,k+3)])) rfl ?_
    refine add _ _ _ (by omega) (by omega) (by simp <;> omega) ?_ ?_
    · intro x hx; simp only [mem_cons,not_mem_nil,or_false] at hx; rcases hx with rfl <;> simp <;> omega
    · intro L R a b c d e f; simp [sprout,a,e]
  have h2 : Trace (k+1) (k+3) (xs ++ [(k,k+3),(k+1,k+3)]) := by
    refine Trace.step (u := (k+1,k+3)) (v := (k+1,k+3)) h1 (by omega) (Perm.refl _) ?_ rfl ?_
    · exact (perm_append_comm (l₁ := [(k+1,k+3)])).trans (by simp)
    refine add _ _ _ (by omega) (by omega) (by simp <;> omega) ?_ ?_
    · intro x hx; simp only [mem_cons,not_mem_nil,or_false] at hx; rcases hx with rfl|rfl <;> simp <;> omega
    · intro L R a b c d e f; simp [sprout,a,b,e]
  have h3 : Trace (k+1) (k+4) (xs ++ [(k,k+3),(k+1,k+3),(k+1,k+4)]) := by
    refine Trace.step (u := (k+1,k+4)) (v := (k+1,k+4)) h2 (by omega) (Perm.refl _) ?_ rfl ?_
    · exact (perm_append_comm (l₁ := [(k+1,k+4)])).trans (by simp)
    refine add _ _ _ (by omega) (by omega) (by simp <;> omega) ?_ ?_
    · intro x hx; simp only [mem_cons,not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl <;> simp <;> omega
    · intro L R a b c d e f; simp [sprout,a,b,e,f]
  let zs := [(k+1,k+3),(k+1,k+4),(k+2,k+4)]
  refine Trace.step (u := (k,k+3)) (v := (k+2,k+1)) (rest := xs ++ zs) h3 (by omega) ?_ ?_ (by simp;omega) ?_
  · apply (perm_append_comm (l₁ := [(k+2,k+4)])).trans
    change ((xs ++ [(k,k+3),(k+1,k+3),(k+1,k+4)]) ++ [(k+2,k+4)]).Perm _
    rw [append_assoc]; exact perm_middle (l₁ := xs) (a := (k,k+3)) (l₂ := zs)
  · apply perm_middle.symm.trans
    apply Perm.append_left
    apply Perm.cons
    exact reverse_perm _ |>.symm
  refine add _ _ _ (by omega) (by omega) (by simp <;> omega) ?_ ?_
  · intro x hx; simp only [mem_cons,not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl <;> simp <;> omega
  · intro L R a b c d e f; simp [sprout,b,c,d,e,f]
section
private theorem step2_0 : Trace 0 0 [] := Trace.start
private theorem step2_1 : Trace 0 1 [(0, 1)] :=
  Trace.step (u := (0, 1)) (v := (0, 1)) (rest := []) step2_0
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step2_2 : Trace 0 2 [(0, 1), (0, 2)] :=
  Trace.step (u := (0, 2)) (v := (0, 2)) (rest := [(0, 1)]) step2_1
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step2_3 : Trace 0 3 [(0, 1), (0, 2), (0, 3)] :=
  Trace.step (u := (0, 3)) (v := (0, 3)) (rest := [(0, 1), (0, 2)]) step2_2
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step2_4 : Trace 0 4 [(0, 1), (0, 2), (0, 3), (0, 4)] :=
  Trace.step (u := (0, 4)) (v := (0, 4)) (rest := [(0, 1), (0, 2), (0, 3)]) step2_3
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step2_5 : Trace 1 4 [(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)] :=
  Trace.step (u := (0, 4)) (v := (1, 3)) (rest := [(0, 1), (0, 2), (0, 3), (1, 4)]) step2_4
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step2_6 : Trace 2 4 [(0, 1), (0, 2), (2, 1), (2, 4), (1, 4), (1, 3)] :=
  Trace.step (u := (0, 3)) (v := (2, 1)) (rest := [(0, 1), (0, 2), (1, 3), (1, 4), (2, 4)]) step2_5
    (by decide) (by decide) (by decide) (by decide) (by decide)
end
theorem base2 : Trace 2 4 (row 2) := by
  exact step2_6
section
private theorem step3_0 : Trace 0 0 [] := Trace.start
private theorem step3_1 : Trace 0 1 [(0, 1)] :=
  Trace.step (u := (0, 1)) (v := (0, 1)) (rest := []) step3_0
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step3_2 : Trace 0 2 [(0, 1), (0, 2)] :=
  Trace.step (u := (0, 2)) (v := (0, 2)) (rest := [(0, 1)]) step3_1
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step3_3 : Trace 0 3 [(0, 1), (0, 2), (0, 3)] :=
  Trace.step (u := (0, 3)) (v := (0, 3)) (rest := [(0, 1), (0, 2)]) step3_2
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step3_4 : Trace 1 3 [(0, 1), (0, 2), (0, 3), (1, 3)] :=
  Trace.step (u := (1, 3)) (v := (1, 3)) (rest := [(0, 1), (0, 2), (0, 3)]) step3_3
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step3_5 : Trace 2 3 [(0, 1), (0, 2), (2, 1), (2, 3), (1, 3)] :=
  Trace.step (u := (0, 3)) (v := (2, 1)) (rest := [(0, 1), (0, 2), (1, 3), (2, 3)]) step3_4
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step3_6 : Trace 2 4 [(0, 1), (0, 2), (2, 1), (2, 3), (1, 3), (2, 4)] :=
  Trace.step (u := (2, 4)) (v := (2, 4)) (rest := [(0, 1), (0, 2), (2, 1), (1, 3), (2, 3)]) step3_5
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step3_7 : Trace 3 4 [(0, 1), (0, 2), (2, 1), (2, 3), (1, 3), (2, 4), (3, 4)] :=
  Trace.step (u := (3, 4)) (v := (3, 4)) (rest := [(0, 1), (0, 2), (2, 1), (1, 3), (2, 3), (2, 4)]) step3_6
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step3_8 : Trace 3 5 [(0, 1), (0, 2), (2, 1), (2, 3), (1, 3), (1, 5), (3, 5), (3, 4)] :=
  Trace.step (u := (2, 4)) (v := (1, 5)) (rest := [(0, 1), (0, 2), (2, 1), (1, 3), (2, 3), (3, 4), (3, 5)]) step3_7
    (by decide) (by decide) (by decide) (by decide) (by decide)
end
theorem base3 : Trace 3 5 (row 3) := by
  exact step3_8

theorem pattern (k : Nat) (hk : 2 ≤ k) :
    Trace k (k+2) (row k) ∧ (∃ i, (i,k+1) ∈ row k) ∧ (∃ j,(k,j) ∈ row k) := by
  match k with
  | 0 | 1 => omega
  | 2 => exact ⟨base2, ⟨1,by decide⟩,⟨1,by decide⟩⟩
  | 3 => exact ⟨base3, ⟨3,by decide⟩,⟨4,by decide⟩⟩
  | n+4 =>
    obtain ⟨tr,u,v⟩ := pattern (n+2) (by omega)
    rw [row]
    exact ⟨more tr (by omega) u v,⟨n+3,by simp⟩,⟨n+3,by simp⟩⟩

theorem family : Stair := by
  intro odd k hk
  have h := (pattern k hk).1
  refine ⟨h,?_⟩
  intro c q es g
  obtain ⟨d,w⟩ := lift _ _ _ h c q es g
  cases odd
  · have r := History.reflect w
    obtain ⟨a,b⟩ := Pivot.attach _ _ _ (q+k+(k+2)-(q+k+1)) (2*k+2) r (by omega) (by omega)
    exact ⟨d+1,r,a,b,Pivot.spectrum _ _ _ b⟩
  · obtain ⟨a,b⟩ := Pivot.attach _ _ _ (q+k+1) (2*k+3) w (by omega) (by omega)
    exact ⟨d,w,a,b,Pivot.spectrum _ _ _ b⟩
end Cross
