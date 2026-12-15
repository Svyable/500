import Shield

namespace PrimePatterns.Selection
open Finset
open scoped Classical

def Repeats (H : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ z ≥ N, ∀ a ∈ H, P (z+a)

def Achievable (H : Finset ℕ) (p q : ℕ) (e : ℕ → ℕ) : Prop :=
  ∃ U : TestSeq, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧ TestsAll U ∧
    ∀ P, Near U P p q → Repeats H P

/-- All checks for a given W involve subsets of W alone. -/
def Witness (H : Finset ℕ) (p q : ℕ) : Prop :=
  ∃ W : Finset ℕ, Admissible W ∧
    ∀ B ⊆ W, ¬ Contains B H → p*W.card < q*(W \ B).card

theorem amplify_witness {H : Finset ℕ} {p q : ℕ} (hq : 0 < q)
    (hw : Witness H p q) (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    Achievable H p q e := by
  obtain ⟨W,ha,hW⟩ := hw
  let v := p*W.card/q+1
  have hv : p*W.card < q*v := Nat.lt_mul_div_succ _ hq
  have value (bad : ℕ → Prop) (hb : BlocksAll H bad) : v ≤ toll W bad := by
    let B := W \ W.filter bad
    have hno : ¬ Contains B H := by
      rintro ⟨z,hz⟩
      obtain ⟨a,ham,hbad⟩ := hb z
      obtain ⟨hm,hn⟩ := mem_sdiff.mp (hz a ham)
      exact hn (mem_filter.mpr ⟨hm,hbad⟩)
    have h := hW B sdiff_subset hno
    have he : W \ B = W.filter bad := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
    rw [he,Nat.mul_comm q] at h
    exact (Nat.div_lt_iff_lt_mul hq).mpr h
  let m := 2*p+1
  obtain ⟨U,hf,hg,hfoc⟩ := weighted_boost ha value m e growth
  refine ⟨U,hf,guarded_iff hf hg,?_⟩
  have hs : (m*W.card+2)*p ≤ q*(m*v) := by
    calc
      (m*W.card+2)*p = m*(p*W.card)+2*p := by rw [Nat.add_mul]; ac_rfl
      _ ≤ m*(p*W.card)+m := Nat.add_le_add_left (Nat.le_succ _) _
      _ = m*(p*W.card+1) := (Nat.mul_succ _ _).symm
      _ ≤ m*(q*v) := Nat.mul_le_mul_left _ hv
      _ = _ := Nat.mul_left_comm _ _ _
  intro P hn N
  obtain ⟨K,hK⟩ := hfoc N
  obtain ⟨k,hk,x,hx⟩ := hn K
  by_contra! hno
  have low : m*v*k ≤ (m*W.card+2)*toll (U k) (fun a => ¬ P (x+a)) := by
    apply hK k hk
    intro z hz
    simpa only [Nat.add_assoc] using hno (x+z) (by omega)
  apply (Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < m*W.card+2)).not_ge
  calc
    (m*W.card+2)*(p*k) = (m*W.card+2)*p*k := (Nat.mul_assoc _ _ _).symm
    _ ≤ q*(m*v)*k := Nat.mul_le_mul_right _ hs
    _ = q*(m*v*k) := Nat.mul_assoc _ _ _
    _ ≤ q*((m*W.card+2)*toll (U k) (fun a => ¬ P (x+a))) := Nat.mul_le_mul_left _ low
    _ = _ := Nat.mul_left_comm _ _ _

private theorem erase_isolated {A H : Finset ℕ} {y : ℕ}
    (hy : Isolated A (H.sup id) y) (h0 : 0 ∈ H) {d : ℕ} (hd : d ∈ H) (hp : 0 < d)
    {B : Finset ℕ} (hb : B ⊆ A.erase y) (hn : ¬ Contains B H) :
    ¬ Contains (insert y B) H := by
  rintro ⟨z,hz⟩
  have hs : insert y B ⊆ A := insert_subset hy.1 (hb.trans (erase_subset _ _))
  have hz0 : z ∈ A := by simpa using hs (hz 0 h0)
  have hzd := hs (hz d hd)
  have hle : d ≤ H.sup id := le_sup (f := id) hd
  apply hn
  refine ⟨z,?_⟩
  intro a ham
  rcases mem_insert.mp (hz a ham) with h | h
  · have hle' : a ≤ H.sup id := le_sup (f := id) ham
    have he := hy.2 z hz0 (by omega) (by omega)
    have he' := hy.2 (z+d) hzd (by omega) (by omega)
    omega
  exact h

private theorem avoid {H : Finset ℕ} {p q : ℕ}
    (h0 : 0 ∈ H) {d : ℕ} (hd : d ∈ H) (hdp : 0 < d)
    (hp : 0 < p) (hw : ¬ Witness H p q) (A : Finset ℕ) :
    ∃ C : Finset ℕ, ¬ Contains (A \ C) H ∧
      (Admissible A → (∃ y, Isolated A (H.sup id) y) → q*C.card < p*A.card) := by
  by_cases h : Admissible A ∧ ∃ y, Isolated A (H.sup id) y
  · obtain ⟨ha,y,hy⟩ := h
    have he : Admissible (A.erase y) := by
      intro l hl
      obtain ⟨a,hr,hm⟩ := ha l hl
      exact ⟨a,hr,fun b hb => hm b (mem_erase.mp hb).2⟩
    unfold Witness at hw
    push Not at hw
    obtain ⟨B,hb,hn,hcost⟩ := hw _ he
    refine ⟨A.erase y \ B,?_,?_⟩
    · intro hh
      obtain ⟨z,hz⟩ := hh
      apply erase_isolated hy h0 hd hdp hb hn
      refine ⟨z,?_⟩
      intro a ham
      obtain ⟨hm,hm'⟩ := mem_sdiff.mp (hz a ham)
      by_cases h : z+a = y
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert.mpr (Or.inr (by
        by_contra hu
        exact hm' (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,hm⟩,hu⟩)))
    · intro _ _
      exact hcost.trans_lt (Nat.mul_lt_mul_of_pos_left (card_erase_lt_of_mem hy.1) hp)
  refine ⟨A,?_,fun ha hy => False.elim (h ⟨ha,hy⟩)⟩
  rintro ⟨z,hz⟩
  exact (mem_sdiff.mp (hz 0 h0)).2 (mem_sdiff.mp (hz 0 h0)).1

theorem extract_witness {H : Finset ℕ} {p q : ℕ} {e : ℕ → ℕ}
    (h0 : 0 ∈ H) {d : ℕ} (hd : d ∈ H) (hdp : 0 < d)
    (hp : 0 < p) (h : Achievable H p q e) : Witness H p q := by
  obtain ⟨U,hf,hu,force⟩ := h
  by_contra hw
  choose C hc using avoid h0 hd hdp hp hw
  let B := fun i => U i \ C (U i)
  let w := H.sup id
  obtain ⟨J,hj0,hj,iso⟩ := isolation_block w
  obtain ⟨K,hK⟩ := eventually_contains hu hj0 hj
  obtain ⟨M,hM⟩ := hf
  have near : Near U (mosaic w B) p q := by
    intro L
    let k := L+K+M
    obtain ⟨hs,ha,_⟩ := hM k (by unfold k; omega)
    have cost := (hc (U k)).2 ha (iso _ ha (hK k (by unfold k; omega)))
    rw [hs] at cost
    refine ⟨k,by unfold k; omega,baseAt w B k,?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q (mosaic_cost w U C k)) cost
  obtain ⟨z,_,hit⟩ := force _ near 0
  have hz : mosaic w B z := by simpa using hit 0 h0
  obtain ⟨i,a,ham,he⟩ := hz
  apply (hc (U i)).1
  refine ⟨a,?_⟩
  intro b hb
  have hh := hit b hb
  rw [he] at hh
  exact localize (w := w) ham (Nat.lt_succ_of_le (le_sup (f := id) hb)) hh

theorem finite_iff {H : Finset ℕ} (h0 : 0 ∈ H) {d : ℕ} (hd : d ∈ H) (hdp : 0 < d)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    Achievable H p q e ↔ Witness H p q :=
  ⟨extract_witness h0 hd hdp hp,fun h => amplify_witness hq h e growth⟩

end PrimePatterns.Selection
