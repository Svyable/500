import Templates

namespace PrimePatterns.Selection
open Finset
open scoped Classical

private theorem packed_toll {J A : Finset ℕ} {w : ℕ} (hi : ∀ a ∈ J, 1 ≤ a ∧ a ≤ w)
    (N : ℕ) (T : Finset ℕ) (hs : packed N w T J ⊆ A) (bad : ℕ → Prop) :
    (∑ i ∈ T, toll J (fun a => bad (startAt N w i+a))) ≤ toll A bad := by
  let pred := fun u => bad (put N w u)
  have hle : toll (packed N w T J) bad ≤ toll A bad := card_le_card (filter_subset_filter _ hs)
  apply le_trans _ hle
  unfold toll packed
  rw [filter_image,card_image_of_injOn ((inj N T hi).mono (filter_subset pred _)),card_filter,
    sum_product]
  simp only [put,card_filter]
  exact le_rfl

def Fits (e : ℕ → ℕ) (k : ℕ) (A : Finset ℕ) : Prop :=
  A.card = k ∧ Admissible A ∧ ∀ a ∈ A,
    1 ≤ a ∧ a ≤ min (k*k) (k * k.log2^e k)

def Robust (n k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ r ≤ n, ∀ H ⊆ range r, Admissible H → ∀ bad : ℕ → Prop,
    (∀ z ≥ n, ∃ a ∈ H, bad (z+a)) → k ≤ 4 * 8^r * toll A bad

def Guard (c : ℕ) (U : ℕ → Finset ℕ) : Prop :=
  ∀ r N : ℕ, ∃ K, ∀ k ≥ K, ∀ H ⊆ range r, Admissible H →
    ∀ bad : ℕ → Prop, (∀ z ≥ N, ∃ a ∈ H, bad (z+a)) →
      k ≤ c * 8^r * toll (U k) bad

def Forces (H : Finset ℕ) (p q : ℕ) (U : ℕ → Finset ℕ) : Prop :=
  ∀ N : ℕ, ∃ K, ∀ k ≥ K, ∀ bad : ℕ → Prop,
    (∀ z ≥ N, ∃ a ∈ H, bad (z+a)) → p*k ≤ q * toll (U k) bad

private theorem seed {H W : Finset ℕ} {v : ℕ} (ha : Admissible W)
    (value : ∀ bad, BlocksAll H bad → v ≤ toll W bad) (m n : ℕ) :
    ∃ J : Finset ℕ, Positive J ∧ 0 < J.card ∧
      J.card ≤ (m*W.card+1)*(2*8^n) ∧
      (∀ r ≤ n, ∀ B ⊆ range r, Admissible B →
        ∀ bad, BlocksAll B bad → 8^(n-r) ≤ toll J bad) ∧
      ∀ bad, BlocksAll H bad → (m*v)*J.card ≤ (m*W.card+1)*toll J bad := by
  obtain ⟨A,hA,hpos,hc,hits⟩ := templates n
  obtain ⟨D,hD,hd,hrep⟩ := repeat_block ha (m*A.card)
  obtain ⟨J,u,hJ,he,hv⟩ := append_block hA hD.1
  have size : J.card = (m*W.card+1)*A.card := by
    rw [he,hd,Nat.succ_mul]
    ac_rfl
  refine ⟨J,hJ,by omega,?_,?_,?_⟩
  · rw [size]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hc)
  · intro r hr B hb hab bad hbad
    rw [hv]
    exact (hits r hr B hb hab bad hbad).trans (Nat.le_add_right _ _)
  intro bad hbad
  rw [size,Nat.mul_left_comm (m*v),hv]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.le_add_left _ _)
  have shifted : BlocksAll H (fun a => bad (u+a)) := by
    intro z
    simpa only [Nat.add_assoc] using hbad (u+z)
  rw [show m*v*A.card = m*A.card*v by ac_rfl]
  exact hrep H v value _ shifted

private theorem boost_stage {H W : Finset ℕ} {v : ℕ} (had : Admissible W)
    (value : ∀ bad, BlocksAll H bad → v ≤ toll W bad) (m : ℕ)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) (n : ℕ) :
    ∃ K, ∀ k ≥ K, ∃ A, Fits e k A ∧
      (∀ r ≤ n, ∀ B ⊆ range r, Admissible B → ∀ bad : ℕ → Prop,
        (∀ z ≥ n, ∃ a ∈ B, bad (z+a)) →
        k ≤ 4*(m*W.card+1) * 8^r * toll A bad) ∧
      ∀ bad : ℕ → Prop, (∀ z ≥ n, ∃ a ∈ H, bad (z+a)) →
        (m*v)*k ≤ (m*W.card+2)*toll A bad := by
  let b := m*W.card+1
  obtain ⟨J,hJ,hpos,hc,hits,priority⟩ := seed had value m n
  let w := J.sup id
  have hi : ∀ a ∈ J, 1 ≤ a ∧ a ≤ w := fun a h => ⟨hJ.2 a h,le_sup (f := id) h⟩
  obtain ⟨L,hL⟩ := growth (2*J.card+1)
  refine ⟨max (max 2 (b*J.card)) (max L (cutoff J n w)),?_⟩
  intro k hk
  have hk2 : 2 ≤ k := by omega
  have hkJ : b*J.card ≤ k := by omega
  have hk0 : cutoff J n w ≤ k := by omega
  have hp : 0 < k.log2 := (Nat.le_log2 (by omega : k ≠ 0)).mpr (by simpa using hk2 : 2^1 ≤ k)
  obtain ⟨A,T,hk',ha,ht,hb,hs,_⟩ := pack hJ.1 hpos hi k n
  have htpos : b ≤ T.card := by
    rw [ht]
    exact (Nat.le_div_iff_mul_le hpos).mpr hkJ
  have hlt := Nat.lt_mul_div_succ k hpos
  rw [← ht] at hlt
  refine ⟨A,⟨hk',ha,?_⟩,?_,?_⟩
  · intro a h
    obtain ⟨hl,hu⟩ := hb a h
    refine ⟨by omega,hu.trans (le_min (fits_square hJ.1 n w hk0) ?_)⟩
    exact (fits_log hJ.1 n w hk0).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (hL k (by omega))))
  · intro r hr B hsub hB bad hbad
    have hper (i : ℕ) (_ : i ∈ T) : 8^(n-r) ≤ toll J (fun a => bad (startAt n w i+a)) := by
      apply hits r hr B hsub hB
      intro z
      simpa only [Nat.add_assoc] using hbad (startAt n w i+z) (by unfold startAt; omega)
    have low := (sum_le_sum hper).trans (packed_toll hi n T hs bad)
    rw [sum_const,Nat.nsmul_eq_mul] at low
    have ht1 : 1 ≤ T.card := le_trans (show 1 ≤ b from Nat.succ_pos _) htpos
    calc
      k ≤ J.card * (T.card+1) := hlt.le
      _ ≤ (b*(2*8^n)) * (2*T.card) := Nat.mul_le_mul hc (by omega)
      _ = 4 * b * 8^r * (T.card * 8^(n-r)) := by
        rw [show 4 = 2*2 by decide]
        conv_lhs => rw [← Nat.pow_sub_mul_pow 8 hr]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ low
  intro bad hbad
  let f := fun i => toll J (fun a => bad (startAt n w i+a))
  have hper (i : ℕ) (_ : i ∈ T) : (m*v)*J.card ≤ b*f i := by
    apply priority
    intro z
    simpa only [Nat.add_assoc] using hbad (startAt n w i+z) (by unfold startAt; omega)
  have low := sum_le_sum hper
  rw [sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum] at low
  have hh := low.trans (Nat.mul_le_mul_left b (packed_toll hi n T hs bad))
  have extra : (m*v)*J.card ≤ toll A bad :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ htpos).trans hh) (Nat.succ_pos _)
  calc
    (m*v)*k ≤ (m*v)*(J.card*(T.card+1)) := Nat.mul_le_mul_left _ hlt.le
    _ = T.card*((m*v)*J.card) + (m*v)*J.card := by rw [Nat.mul_succ,Nat.mul_add]; ac_rfl
    _ ≤ b*toll A bad + toll A bad := Nat.add_le_add hh extra
    _ = _ := (Nat.succ_mul b _).symm

theorem weighted_boost {H W : Finset ℕ} {v : ℕ} (ha : Admissible W)
    (value : ∀ bad, BlocksAll H bad → v ≤ toll W bad) (m : ℕ)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      Guard (4*(m*W.card+1)) U ∧ Forces H (m*v) (m*W.card+2) U := by
  choose cut hcut using boost_stage ha value m e growth
  have build (k : ℕ) : ∃ A, ∀ i ≤ k, cut i ≤ k →
      Fits e k A ∧
      (∀ r ≤ i, ∀ B ⊆ range r, Admissible B → ∀ bad : ℕ → Prop,
        (∀ z ≥ i, ∃ a ∈ B, bad (z+a)) →
        k ≤ 4*(m*W.card+1) * 8^r * toll A bad) ∧
      ∀ bad : ℕ → Prop, (∀ z ≥ i, ∃ a ∈ H, bad (z+a)) →
        (m*v)*k ≤ (m*W.card+2)*toll A bad := by
    let S := (range (k+1)).filter fun i => cut i ≤ k
    by_cases hs : S.Nonempty
    · have h := (mem_filter.mp (S.max'_mem hs)).2
      obtain ⟨A,ha',hr,hp⟩ := hcut _ k h
      refine ⟨A,?_⟩
      intro i hi hci
      have hi' : i ≤ S.max' hs :=
        le_max' S i (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hci⟩)
      exact ⟨ha',fun r hr' B hb had bad hh =>
        hr r (hr'.trans hi') B hb had bad (fun z hz => hh z (hi'.trans hz)),
        fun bad hh => hp bad (fun z hz => hh z (hi'.trans hz))⟩
    · refine ⟨∅,fun i hi hci => False.elim (hs ⟨i,?_⟩)⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),hci⟩
  choose U hu using build
  refine ⟨U,⟨cut 0,fun k hk => (hu k 0 (Nat.zero_le _) hk).1⟩,?_,?_⟩
  · intro r N
    let i := max r N
    refine ⟨max i (cut i),?_⟩
    intro k hk B hsub had bad hb
    exact (hu k i ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)).2.1
      r (le_max_left _ _) B hsub had bad (fun z hz => hb z ((le_max_right _ _).trans hz))
  intro N
  exact ⟨max N (cut N),fun k hk =>
    (hu k N ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)).2.2⟩

theorem boost {H : Finset ℕ} (ha : Admissible H) (m : ℕ)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      Guard (4*(m*H.card+1)) U ∧ Forces H m (m*H.card+2) U := by
  have once (bad : ℕ → Prop) (h : BlocksAll H bad) : 1 ≤ toll H bad := by
    obtain ⟨a,ham,hf⟩ := h 0
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ham,by simpa using hf⟩⟩
  simpa only [Nat.mul_one] using weighted_boost ha once m e growth

/-- A property of the sets alone. Even after deleting fewer than a
fixed fraction of the offsets, any prescribed pattern of bounded span
must survive somewhere beyond an arbitrary cutoff. -/
def Universal (e : ℕ → ℕ) (U : ℕ → Finset ℕ) : Prop :=
  (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
  ∀ r N : ℕ, ∃ K, ∀ k ≥ K, ∀ H ⊆ range r, Admissible H →
    ∀ bad : ℕ → Prop, (∀ z ≥ N, ∃ a ∈ H, bad (z+a)) →
      k ≤ 4 * 8^r * toll (U k) bad

theorem universal_exists (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U, Universal e U := by
  obtain ⟨U,hf,hg,_⟩ := boost (pair_admissible (d := 2) (by decide)) 0 e growth
  exact ⟨U,hf,by simpa only [Guard,Nat.zero_mul,Nat.zero_add,Nat.mul_one] using hg⟩

/-- Every sufficiently large test survives arbitrary thinning by a
fraction less than 1/(4·8^r), simultaneously for all admissible H in [0,r). -/
theorem resilient {e : ℕ → ℕ} {U : ℕ → Finset ℕ} (hu : Universal e U) (r N : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ B : Finset ℕ, 4 * 8^r * ((U k) \ B).card < k →
      ∀ H ⊆ range r, Admissible H → ∃ z ≥ N, ∀ a ∈ H, z+a ∈ B := by
  obtain ⟨K,hK⟩ := hu.2 r N
  refine ⟨K,?_⟩
  intro k hk B hB H hsub ha
  by_contra! hno
  have ht : toll (U k) (fun a => a ∉ B) = ((U k) \ B).card := by
    unfold toll
    exact congrArg Finset.card (Finset.ext fun a => by simp)
  have hh := hK k hk H hsub ha (fun a => a ∉ B) hno
  rw [ht] at hh
  exact hB.not_ge hh

def Realizes (P : ℕ → Prop) : Prop :=
  ∀ H : Finset ℕ, Admissible H → ∀ N : ℕ, ∃ x ≥ N, ∀ a ∈ H, P (x+a)

def Along (U : ℕ → Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ d L : ℕ, ∃ k ≥ L, ∃ x : ℕ, d * toll (U k) (fun a => ¬ P (x+a)) < k

/-- The sequence precedes the choice of the target P. -/
theorem guarded_iff {e : ℕ → ℕ} {U : ℕ → Finset ℕ} {c : ℕ}
    (hf : ∃ K, ∀ k ≥ K, Fits e k (U k)) (hg : Guard c U)
    (P : ℕ → Prop) : Along U P ↔ Realizes P := by
  constructor
  · intro h H ha N
    by_contra! hno
    let r := H.sup id + 1
    have hs : H ⊆ range r := fun a ham =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) ham))
    obtain ⟨K,hK⟩ := hg r N
    obtain ⟨k,hk,x,hx⟩ := h (c * 8^r) K
    apply hx.not_ge
    refine hK k hk H hs ha _ ?_
    intro z hz
    simpa only [Nat.add_assoc] using hno (x+z) (by omega)
  · intro h d L
    obtain ⟨K,hK⟩ := hf
    let k := K+L+1
    obtain ⟨x,_,hh⟩ := h (U k) (hK k (by unfold k; omega)).2.1 0
    have zero (bad : ℕ → Prop) (hb : ∀ a ∈ U k, ¬ bad a) : toll (U k) bad = 0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun a ha =>
        hb a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    have hz := zero (fun a => ¬ P (x+a)) (fun a ha hno => hno (hh a ha))
    refine ⟨k,by unfold k; omega,x,?_⟩
    rw [hz,Nat.mul_zero]
    exact Nat.succ_pos _

theorem along_iff {e : ℕ → ℕ} {U : ℕ → Finset ℕ} (hu : Universal e U)
    (P : ℕ → Prop) : Along U P ↔ Realizes P := guarded_iff (c := 4) hu.1 hu.2 P

theorem single_sequence (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U, Universal e U ∧ ∀ P, Along U P ↔ Realizes P := by
  obtain ⟨U,hu⟩ := universal_exists e growth
  exact ⟨U,hu,along_iff hu⟩

theorem single_iff_tuples {e : ℕ → ℕ} {U : ℕ → Finset ℕ} (hu : Universal e U) :
    (∀ d L : ℕ, ∃ k ≥ L, ∃ x, d * (misses (U k) x).card < k) ↔ Tuples := by
  have ht (k x : ℕ) : toll (U k) (fun a => ¬ Nat.Prime (x+a)) = (misses (U k) x).card := by
    unfold toll misses
    exact congrArg Finset.card (Finset.ext fun a => by simp)
  simpa only [Along,ht,Realizes,Tuples,Hits] using along_iff hu Nat.Prime

/-- Even a subsequence of approximate hits gives arbitrarily distant
exact hits of every sufficiently large member of the original sequence. -/
theorem upgrade {e : ℕ → ℕ} {U : ℕ → Finset ℕ} (hu : Universal e U)
    {P : ℕ → Prop} (h : Along U P) :
    ∃ K, ∀ k ≥ K, ∀ N : ℕ, ∃ x ≥ N, ∀ a ∈ U k, P (x+a) := by
  obtain ⟨K,hK⟩ := hu.1
  exact ⟨K,fun k hk => (along_iff hu P).mp h (U k) (hK k hk).2.1⟩

theorem single_iff_exact {e : ℕ → ℕ} {U : ℕ → Finset ℕ} (hu : Universal e U) :
    (∀ d L : ℕ, ∃ k ≥ L, ∃ x, d * (misses (U k) x).card < k) ↔ ExactPatterns :=
  (single_iff_tuples hu).trans exact_iff_tuples.symm

end PrimePatterns.Selection
