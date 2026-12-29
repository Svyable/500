import Model

/-! A regular refutation which tests blocks before resolving selectors. -/
namespace Fair
open Finset
noncomputable section
variable {m k : ℕ}

private def negs (s : Finset (Fin m)) (f : Fin m → Fin k) : Clause (Var m k) :=
  s.image fun i => (x i (f i), false)
private def ys (s : Finset (Fin m)) : Clause (Var m k) :=
  (univ \ s).image fun i => (y i, true)
private def xs (i : Fin m) (s : Finset (Fin k)) : Clause (Var m k) :=
  (univ \ s).image fun j => (x i j, true)

private lemma compl_add {α : Type} [DecidableEq α] [Fintype α]
    {s : Finset α} {i : α} (hi : i ∉ s) :
    univ \ s = insert i (univ \ insert i s) := by
  ext z
  by_cases hz : z = i <;> simp [hz, hi]

private lemma root_half {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (u/2) ≤ 3/4 * Real.sqrt u := by
  have h := Real.sqrt_nonneg u
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt (show 0 ≤ u/2 by positivity)]

private lemma selector (s : Finset (Fin m)) :
    ∃ a : Fin m → ℝ, (∀ r, 0 ≤ a r) ∧ (∀ r ∉ s, a r = 0) ∧
      (∑ r, Real.sqrt (a r)) ≤ 3 ∧
      ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i ∈ s, y i ∉ A) →
        ∃ p, Derives (blocks m k) A (ys s ∪ negs s f) p ∧
          (∀ i j, p (edge i j) ≤ a i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, ?_⟩
    intro A f _
    refine ⟨point none, ?_, by simp [point,edge]⟩
    simpa [ys, negs, blocks] using (Derives.leaf (F := blocks m k) A none)
  | @insert i s hi ih =>
    obtain ⟨a, ha, hz, hb, ih⟩ := ih
    let b := fun r => (a r + point i r) / 2
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro r
      have := ha r
      unfold b point
      split <;> positivity
    · intro r hr
      simp only [mem_insert, not_or] at hr
      simp [b, point, hr.1, hz r hr.2]
    · calc
        _ ≤ ∑ r, (3/4 * Real.sqrt (a r) + 3/4 * point i r) := by
          apply sum_le_sum
          intro r _
          by_cases h : r = i
          · subst r
            simpa [b, point, hz i hi] using root_half (u := 1) (by norm_num)
          · simpa [b, point, h] using root_half (ha r)
        _ ≤ 3 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          simp only [point, sum_ite_eq', mem_univ, if_true]
          linarith
    · intro A f hf
      have hA : y i ∉ A := hf i (by simp)
      obtain ⟨p, dp, ep⟩ := ih (insert (y i) A) f (by
        intro r hr
        have hri : r ≠ i := by rintro rfl; contradiction
        simp [y, hri, show (Sum.inl r : Var m k) ∉ A from hf r (by simp [hr])])
      refine ⟨avg p (point (edge i (f i))), ?_, ?_⟩
      · let L : Clause (Var m k) := ys (insert i s) ∪ negs s f
        let R : Clause (Var m k) := {(x i (f i),false)}
        have eq : ys (insert i s) ∪ negs (insert i s) f = L ∪ R := by
          simp [L, R, negs, union_comm, union_left_comm, union_assoc]
        rw [eq]
        apply Derives.step hA
        · simp [supp,L,R,ys,negs,x,y]
        · have e : ys (k := k) s = insert (y i, true) (ys (insert i s)) := by
            unfold ys
            rw [compl_add hi, image_insert]
          rw [e, insert_union] at dp
          exact dp
        · exact Derives.leaf _ (edge i (f i))
      · intro r j
        have h : point (edge i (f i)) (edge r j) ≤ point i r := by
          by_cases h : r = i
          · subst r
            simp [point,edge]
            split <;> norm_num
          · simp [point,edge,h]
        exact div_le_div_of_nonneg_right (add_le_add (ep r j) h) (by norm_num)


private def free (s : Finset (Fin m)) (A : Finset (Var m k)) : Prop :=
  (∀ r, y r ∉ A) ∧ (∀ r ∈ s, ∀ j, x r j ∉ A)

private lemma free_add {s : Finset (Fin m)} {i : Fin m} {A : Finset (Var m k)}
    (hi : i ∉ s) (hf : free s A) (j : Fin k) : free s (insert (x i j) A) := by
  constructor
  · intro r
    simp [show y r ≠ x i j by simp [y,x], hf.1 r]
  · intro r hr t
    have ne : r ≠ i := by rintro rfl; contradiction
    simp [show x r t ≠ x i j by simp [x, ne], hf.2 r hr t]

/-- Query the remaining columns J of row i. A failed test immediately
enters a continuation proving B with one more negative literal. -/
private lemma test (a : Fin m → ℝ) (ha : ∀ r, 0 ≤ a r)
    (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) (B : Clause (Var m k))
    (clean : ∀ j, x i j ∉ supp B) (b : ℝ)
    (next : ∀ (A : Finset (Var m k)) (j : Fin k), free s A →
      ∃ p, Derives (blocks m k) A (insert (x i j,false) B) p ∧
        (∀ r t, p (edge r t) ≤ a r) ∧ (∀ r ∈ s, b ≤ p (big r)) ∧ 0 ≤ p (big i))
    (J : Finset (Fin k)) (A : Finset (Var m k)) (hf : free s A)
    (hj : ∀ j ∈ J, x i j ∉ A) :
    ∃ p, Derives (blocks m k) A (xs i J ∪ (if J = ∅ then ∅ else B)) p ∧
      (∀ r t, p (edge r t) ≤ a r) ∧
      (∀ r ∈ s, (1 - (1/2 : ℝ)^J.card)*b ≤ p (big r)) ∧
      (1/2 : ℝ)^J.card ≤ p (big i) := by
  induction J using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨point (big i), ?_, ?_, ?_, ?_⟩
    · simpa [xs, big, blocks] using Derives.leaf (F := blocks m k) A (big i)
    · intro r t
      simpa [point, edge, big] using ha r
    · intro r _
      simp [point, big]
    · simp [point]
  | @insert j J nj ih =>
    have hf' := free_add hi hf j
    obtain ⟨p, dp, ep, bp, ip⟩ := ih _ hf' (by
      intro t ht
      have nt : t ≠ j := by rintro rfl; contradiction
      simp [show x i t ≠ x i j by simp [x,nt], hj t (by simp [ht])])
    obtain ⟨q, dq, eq, bq, iq⟩ := next _ j hf'
    refine ⟨avg p q, ?_, ?_, ?_, ?_⟩
    · let L := xs i (insert j J) ∪ (if J = ∅ then ∅ else B)
      have e : xs i (insert j J) ∪ (if insert j J = ∅ then ∅ else B) = L ∪ B := by
        by_cases h : J = ∅ <;> simp [L, h, union_assoc]
      rw [e]
      have xl : xs i J = insert (x i j,true) (xs i (insert j J)) := by
        unfold xs
        rw [compl_add nj, image_insert]
      rw [xl, insert_union] at dp
      apply Derives.step (hj j (by simp)) _ dp dq
      change x i j ∉ supp (L ∪ B)
      rw [← e]
      simp only [insert_ne_empty, ↓reduceIte, supp, image_union, mem_union, not_or]
      exact ⟨by simp [xs,x], clean j⟩
    · intro r t
      unfold avg
      linarith [ep r t, eq r t]
    · intro r hr
      rw [card_insert_of_notMem nj, pow_succ]
      unfold avg
      linarith [bp r hr, bq r hr]
    · rw [card_insert_of_notMem nj, pow_succ]
      unfold avg
      linarith

private lemma nn {A : Finset (Var m k)} {L : Clause (Var m k)} {p : Idx m k → ℝ}
    (d : Derives (blocks m k) A L p) (c : Idx m k) : 0 ≤ p c := by
  induction d with
  | leaf => unfold point; split <;> norm_num
  | step _ _ _ _ ih1 ih2 => exact div_nonneg (add_nonneg ih1 ih2) (by norm_num)

private lemma run (hk : 0 < k) (a : Fin m → ℝ) (ha : ∀ r, 0 ≤ a r)
    (terminal : ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i, y i ∉ A) →
      ∃ p, Derives (blocks m k) A (negs univ f) p ∧ (∀ i j, p (edge i j) ≤ a i))
    (s : Finset (Fin m)) (A : Finset (Var m k)) (f : Fin m → Fin k) (hf : free s A) :
    ∃ p, Derives (blocks m k) A (negs (univ \ s) f) p ∧
      (∀ i j, p (edge i j) ≤ a i) ∧
      ∀ r ∈ s, (1 - (1/2 : ℝ)^k)^s.card * (1/2 : ℝ)^k ≤ p (big r) := by
  induction s using Finset.induction_on generalizing A f with
  | empty =>
    obtain ⟨p,dp,ep⟩ := terminal A f hf.1
    exact ⟨p, by simpa using dp, ep, by simp⟩
  | @insert i s hi ih =>
    let B := negs (univ \ insert i s) f
    let q := (1/2 : ℝ)^k
    have clean : ∀ j, x i j ∉ supp B := by
      intro j
      simp [B, supp, negs, x]
    have sub : free s A :=
      ⟨hf.1, fun r hr => hf.2 r (mem_insert_of_mem hr)⟩
    have next : ∀ (A' : Finset (Var m k)) (j : Fin k), free s A' →
        ∃ p, Derives (blocks m k) A' (insert (x i j,false) B) p ∧
          (∀ r t, p (edge r t) ≤ a r) ∧ (∀ r ∈ s, (1-q)^s.card*q ≤ p (big r)) ∧
          0 ≤ p (big i) := by
      intro A' j hf'
      let g := fun r => if r = i then j else f r
      obtain ⟨p, dp, ep, bp⟩ := ih A' g hf'
      refine ⟨p, ?_, ep, bp, nn dp _⟩
      have e : negs (univ \ insert i s) g = B := by
        apply Finset.image_congr
        intro r hr
        have hri : r ≠ i := by rintro rfl; simp at hr
        simp [g,hri]
      rw [compl_add hi] at dp
      unfold negs at dp e
      rw [image_insert, e, show g i = j by simp [g]] at dp
      exact dp
    obtain ⟨p,dp,ep,bp,ip⟩ := test a ha s i hi B clean ((1-q)^s.card*q)
      next univ A sub (fun j _ => hf.2 i (mem_insert_self ..) j)
    haveI : NeZero k := ⟨hk.ne'⟩
    simp only [univ_eq_empty_iff, not_isEmpty_of_nonempty, ↓reduceIte,
      xs, sdiff_self, image_empty, empty_union, card_univ, Fintype.card_fin] at dp bp ip
    refine ⟨p, dp, ep, ?_⟩
    intro r hr
    rw [card_insert_of_notMem hi]
    rcases mem_insert.mp hr with rfl | hr
    · have hq : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact le_trans (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (sub_nonneg.mpr hq) (sub_le_self 1 (by unfold q; positivity)))) ip
    · rw [pow_succ', mul_assoc]
      exact bp r hr


/-- The full tree with a lower bound on every block mass and a common
summable envelope for the binary clauses. -/
theorem scan (m k : ℕ) (hk : 0 < k) (hm : 2*m ≤ 2^k) :
    ∃ (p : Idx m k → ℝ) (a : Fin m → ℝ), Derives (blocks m k) ∅ ∅ p ∧
      (∑ i, Real.sqrt (a i)) ≤ 3 ∧ (∀ i j, p (edge i j) ≤ a i) ∧
      (∀ i, (1/2 : ℝ)^k / 2 ≤ p (big i)) := by
  obtain ⟨a,ha,_,h3,hend⟩ := selector (k := k) (univ : Finset (Fin m))
  have terminal : ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i, y i ∉ A) →
      ∃ p, Derives (blocks m k) A (negs univ f) p ∧ (∀ i j, p (edge i j) ≤ a i) := by
    intro A f h
    simpa [ys] using hend A f (fun i _ => h i)
  obtain ⟨p,dp,ep,bp⟩ := run hk a ha terminal univ ∅ (fun _ => ⟨0,hk⟩) (by simp [free])
  refine ⟨p,a,by simpa [negs] using dp,h3,ep,?_⟩
  intro i
  specialize bp i (mem_univ i)
  rw [card_univ, Fintype.card_fin] at bp
  let q := (1/2 : ℝ)^k
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmq : (m:ℝ)*q ≤ 1/2 := by
    have h : (2:ℝ)*m ≤ 2^k := by exact_mod_cast hm
    unfold q
    rw [div_pow,one_pow]
    field_simp
    linarith
  have bern (n : ℕ) : 1 - (n:ℝ)*q ≤ (1-q)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have t := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq1)
      linarith [show 0 ≤ (n:ℝ)*q^2 by positivity]
  have b : 1/2 ≤ (1-q)^m := by linarith [bern m]
  exact le_trans (show q/2 ≤ (1-q)^m*q by linarith [mul_le_mul_of_nonneg_right b hq]) bp

end
end Fair
