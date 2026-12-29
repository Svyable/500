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
          (∀ i j, p (edge i j) ≤ a i * point (f i) j) := by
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
          simp only [point, sum_ite_eq', mem_univ, ite_true]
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
          simp [L, R, negs, union_comm]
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
        have h : point (edge i (f i)) (edge r j) = point i r * point (f r) j := by
          by_cases h : r = i
          · subst r
            simp [point,edge]
          · simp [point,edge,h]
        unfold avg b
        rw [h]
        linarith only [ep r j]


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

private def caps (a : Fin m → ℝ) (i : Fin m) (G : Fin m → Fin k → ℝ)
    (u : Fin k → ℝ) (r : Fin m) (j : Fin k) : ℝ :=
  if r = i then a i * u j else G r j

private def Tests (m : ℕ) (J : Finset (Fin k)) (u : Fin k → ℝ) : Prop :=
  ∀ (a : Fin m → ℝ) (_ha : ∀ r, 0 ≤ a r) (G : Fin m → Fin k → ℝ)
    (_hG : ∀ r j, 0 ≤ G r j)
    (s : Finset (Fin m)) (i : Fin m) (_hi : i ∉ s) (B : Clause (Var m k))
    (_clean : ∀ j, x i j ∉ supp B) (b : ℝ)
    (_next : ∀ (A : Finset (Var m k)) (j : Fin k), free s A →
      ∃ p, Derives (blocks m k) A (insert (x i j,false) B) p ∧
        (∀ r t, p (edge r t) ≤ caps a i G (point j) r t) ∧
        (∀ r ∈ s, b ≤ p (big r)) ∧ 0 ≤ p (big i))
    (A : Finset (Var m k)) (_hf : free s A)
    (_hj : ∀ j ∈ J, x i j ∉ A),
    ∃ p, Derives (blocks m k) A (xs i J ∪ (if J = ∅ then ∅ else B)) p ∧
      (∀ r t, p (edge r t) ≤ caps a i G u r t) ∧
      (∀ r ∈ s, (1 - (1/2 : ℝ)^J.card)*b ≤ p (big r)) ∧
      (1/2 : ℝ)^J.card ≤ p (big i)

/-- A fixed order of the remaining tests supplies a common bound on the
first failure probabilities, regardless of the earlier outcomes. -/
private lemma test (m : ℕ) (J : Finset (Fin k)) :
    ∃ u : Fin k → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j ∉ J, u j = 0) ∧
      (∑ j, Real.sqrt (u j)) ≤ 3 ∧ Tests m J u := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, by simp, ?_⟩
    intro a ha G hG s i hi B clean b next A hf hj
    refine ⟨point (big i), ?_, ?_, ?_, ?_⟩
    · simpa [xs, big, blocks] using Derives.leaf (F := blocks m k) A (big i)
    · intro r t
      by_cases h : r = i
      · simp [point, edge, big, caps, h]
      · simpa [point, edge, big, caps, h] using hG r t
    · intro r _
      simp [point, big]
      split <;> norm_num
    · simp [point]
  | @insert j J nj ih =>
    obtain ⟨u, hu, hz, hb, ih⟩ := ih
    let v := fun r => (u r + point j r) / 2
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · intro r
      have := hu r
      unfold v point
      split <;> positivity
    · intro r hr
      simp only [mem_insert, not_or] at hr
      simp [v, point, hr.1, hz r hr.2]
    · calc
        _ ≤ ∑ r, (3/4 * Real.sqrt (u r) + 3/4 * point j r) := by
          apply sum_le_sum
          intro r _
          by_cases h : r = j
          · subst r
            simpa [v, point, hz j nj] using root_half (u := 1) (by norm_num)
          · simpa [v, point, h] using root_half (hu r)
        _ ≤ 3 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          simp only [point, sum_ite_eq', mem_univ, ite_true]
          linarith
    intro a ha G hG s i hi B clean b next A hf hj
    have hf' := free_add hi hf j
    obtain ⟨p, dp, ep, bp, ip⟩ := ih a ha G hG s i hi B clean b next _ hf' (by
      intro t ht
      have nt : t ≠ j := by rintro rfl; contradiction
      simp [show x i t ≠ x i j by simp [x,nt], hj t (by simp [ht])])
    obtain ⟨q, dq, eq, bq, iq⟩ := next _ j hf'
    refine ⟨avg p q, ?_, ?_, ?_, ?_⟩
    · let L := xs i (insert j J) ∪ (if J = ∅ then ∅ else B)
      have e : xs i (insert j J) ∪ (if insert j J = ∅ then ∅ else B) = L ∪ B := by
        by_cases h : J = ∅ <;> simp [L, h]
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
      have l := ep r t
      have rr := eq r t
      unfold avg v
      by_cases hr : r = i <;> simp only [caps,hr,↓reduceIte] at l rr ⊢ <;> linarith only [l,rr]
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

private def envelope (a : Fin m → ℝ) (u : Fin k → ℝ) (s : Finset (Fin m))
    (f : Fin m → Fin k) (r : Fin m) (t : Fin k) :=
  a r * (if r ∈ s then u t else point (f r) t)

private lemma run (u : Fin k → ℝ) (hu : ∀ j, 0 ≤ u j) (tests : Tests m univ u)
    (hk : 0 < k) (a : Fin m → ℝ) (ha : ∀ r, 0 ≤ a r)
    (terminal : ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i, y i ∉ A) →
      ∃ p, Derives (blocks m k) A (negs univ f) p ∧ (∀ i j, p (edge i j) ≤ a i * point (f i) j))
    (s : Finset (Fin m)) (A : Finset (Var m k)) (f : Fin m → Fin k) (hf : free s A) :
    ∃ p, Derives (blocks m k) A (negs (univ \ s) f) p ∧
      (∀ i j, p (edge i j) ≤ envelope a u s f i j) ∧
      ∀ r ∈ s, (1 - (1/2 : ℝ)^k)^s.card * (1/2 : ℝ)^k ≤ p (big r) := by
  induction s using Finset.induction_on generalizing A f with
  | empty =>
    obtain ⟨p,dp,ep⟩ := terminal A f hf.1
    exact ⟨p, by simpa using dp, by simpa [envelope] using ep, by simp⟩
  | @insert i s hi ih =>
    let B := negs (univ \ insert i s) f
    let q := (1/2 : ℝ)^k
    have clean : ∀ j, x i j ∉ supp B := by
      intro j
      simp [B, supp, negs, x]
    have sub : free s A :=
      ⟨hf.1, fun r hr => hf.2 r (mem_insert_of_mem hr)⟩
    let G := envelope a u s f
    have hg (r : Fin m) (t : Fin k) : 0 ≤ G r t := by
      unfold G envelope
      apply mul_nonneg (ha r)
      split
      · exact hu t
      · unfold point; split <;> norm_num
    have next : ∀ (A' : Finset (Var m k)) (j : Fin k), free s A' →
        ∃ p, Derives (blocks m k) A' (insert (x i j,false) B) p ∧
          (∀ r t, p (edge r t) ≤ caps a i G (point j) r t) ∧ (∀ r ∈ s, (1-q)^s.card*q ≤ p (big r)) ∧
          0 ≤ p (big i) := by
      intro A' j hf'
      let g := fun r => if r = i then j else f r
      obtain ⟨p, dp, ep, bp⟩ := ih A' g hf'
      have ep' (r : Fin m) (t : Fin k) : p (edge r t) ≤ caps a i G (point j) r t := by
        by_cases hr : r = i
        · subst r
          simpa [envelope,caps,g,hi] using ep i t
        · simpa [G,envelope,caps,g,hr] using ep r t
      refine ⟨p, ?_, ep', bp, nn dp _⟩
      have e : negs (univ \ insert i s) g = B := by
        apply Finset.image_congr
        intro r hr
        have hri : r ≠ i := by rintro rfl; simp at hr
        simp [g,hri]
      rw [compl_add hi] at dp
      unfold negs at dp e
      rw [image_insert, e, show g i = j by simp [g]] at dp
      exact dp
    obtain ⟨p,dp,ep,bp,ip⟩ := tests a ha G hg s i hi B clean ((1-q)^s.card*q)
      next A sub (fun j _ => hf.2 i (mem_insert_self ..) j)
    have un : (univ : Finset (Fin k)) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      ⟨⟨0,hk⟩, mem_univ _⟩
    simp [xs, un] at dp
    rw [card_univ, Fintype.card_fin] at bp ip
    refine ⟨p, dp, ?_, ?_⟩
    · intro r t
      by_cases hr : r = i
      · subst r
        simpa [envelope,caps] using ep i t
      · simpa [G,envelope,caps,hr] using ep r t
    intro r hr
    rw [card_insert_of_notMem hi]
    rcases mem_insert.mp hr with rfl | hr
    · have hq : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact le_trans (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (sub_nonneg.mpr hq) (sub_le_self 1 (by positivity)))) ip
    · rw [pow_succ', mul_assoc]
      exact bp r hr


/-- The full tree with a lower bound on every block mass and a common
summable envelope for the binary clauses. -/
theorem scan (m k : ℕ) (hk : 0 < k) (hm : 2*m ≤ 2^k) :
    ∃ (p : Idx m k → ℝ) (a : Fin m → ℝ) (u : Fin k → ℝ), Derives (blocks m k) ∅ ∅ p ∧
      (∀ i, 0 ≤ a i) ∧ (∑ i, Real.sqrt (a i)) ≤ 3 ∧ (∑ j, Real.sqrt (u j)) ≤ 3 ∧
      (∀ i j, p (edge i j) ≤ a i * u j) ∧
      (∀ i, (1/2 : ℝ)^k / 2 ≤ p (big i)) := by
  obtain ⟨a,ha,_,h3,hend⟩ := selector (k := k) (univ : Finset (Fin m))
  have terminal : ∀ (A : Finset (Var m k)) (f : Fin m → Fin k), (∀ i, y i ∉ A) →
      ∃ p, Derives (blocks m k) A (negs univ f) p ∧ (∀ i j, p (edge i j) ≤ a i * point (f i) j) := by
    intro A f h
    simpa [ys] using hend A f (fun i _ => h i)
  obtain ⟨u,hu,_,u3,tests⟩ := test m (univ : Finset (Fin k))
  obtain ⟨p,dp,ep,bp⟩ := run u hu tests hk a ha terminal univ ∅ (fun _ => ⟨0,hk⟩) (by simp [free])
  refine ⟨p,a,u,by simpa [negs] using dp,ha,h3,u3,by simpa [envelope] using ep,?_⟩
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
