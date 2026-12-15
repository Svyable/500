import Density

/-! A bounded-period test for dilation, including every four-point shape.
The states of the covering graph are binary words of length H.sup id.
The proof erases return segments directly on the infinite covering word. -/
namespace PrimePatterns.Periodic
open Finset PrimePatterns.Selection

def Covers (H : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ z : ℕ, ∃ a ∈ H, f (z+a) = 1

def Test (H : Finset ℕ) (p q : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 2^(H.sup id) → ∀ T ∈ (range m).powerset,
    (∀ z ∈ range m, ∃ a ∈ H, (z+a)%m ∈ T) → p*m < q*T.card

lemma repeat_state (w : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) :
    ∃ u m : ℕ, 0 < m ∧ u+m ≤ 2^w ∧ ∀ t < w, f (u+t) = f (u+m+t) := by
  let s := fun i => (range w).filter fun t => f (i+t) = 1
  let R := range (2^w+1)
  have sub : R.image s ⊆ (range w).powerset := fun _ h => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (filter_subset _ _)
  have small := card_le_card sub
  rw [card_powerset,card_range] at small
  have pair : ∃ i ∈ R, ∃ j ∈ R, i < j ∧ s i = s j := by
    by_contra! bad
    have hi : Set.InjOn s ↑R := by
      intro i hi j hj he
      rcases lt_trichotomy i j with e|e|e
      · exact (bad i hi j hj e he).elim
      · exact e
      · exact (bad j hj i hi e he.symm).elim
    rw [card_image_of_injOn hi,show R.card = 2^w+1 from card_range _] at small
    omega
  obtain ⟨i,_,j,hj,ij,eq⟩ := pair
  have bound := mem_range.mp hj
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro t ht
  rw [Nat.add_sub_of_le ij.le]
  have iff : t ∈ s i ↔ t ∈ s j := by rw [eq]
  simp only [s,mem_filter,mem_range,ht,true_and] at iff
  have := hf (i+t)
  have := hf (j+t)
  omega

lemma return_cost {H : Finset ℕ} {p q u m : ℕ} (test : Test H p q)
    {f : ℕ → ℕ} (cov : Covers H f) (hm : 0 < m) (bound : m ≤ 2^(H.sup id))
    (same : ∀ t < H.sup id, f (u+t) = f (u+m+t)) :
    p*m+1 ≤ q*(∑ t ∈ range m, f (u+t)) := by
  let T := (range m).filter fun t => f (u+t) = 1
  have wrap (x : ℕ) (hx : x < m + H.sup id) : f (u+x) = f (u+x%m) := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases e : x < m
      · rw [Nat.mod_eq_of_lt e]
      rw [Nat.mod_eq_sub_mod (by omega : m ≤ x)]
      have z := same (x-m) (by omega)
      rw [show u+m+(x-m) = u+x by omega] at z
      exact z.symm.trans (ih (x-m) (by omega) (by omega))
  have hit (z : ℕ) (hz : z ∈ range m) : ∃ a ∈ H, (z+a)%m ∈ T := by
    obtain ⟨a,ha,e⟩ := cov (u+z)
    have lim : a ≤ H.sup id := le_sup (f := id) ha
    rw [Nat.add_assoc,wrap _ (by have := mem_range.mp hz; omega)] at e
    exact ⟨a,ha,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),e⟩⟩
  have h := test m hm bound T (mem_powerset.mpr (filter_subset _ _)) hit
  apply Nat.le_trans h
  apply Nat.mul_le_mul_left
  unfold T
  rw [card_filter]
  apply sum_le_sum
  intro t _
  split <;> omega

lemma erase_return {H : Finset ℕ} {u m : ℕ} {f : ℕ → ℕ} (cov : Covers H f)
    (same : ∀ t < H.sup id, f (u+t) = f (u+m+t)) :
    Covers H (fun i => if i < u then f i else f (i+m)) := by
  intro z
  by_cases ez : z < u
  · obtain ⟨a,ha,e⟩ := cov z
    refine ⟨a,ha,?_⟩
    dsimp only
    split
    · exact e
    have lim : a ≤ H.sup id := le_sup (f := id) ha
    have t := same (z+a-u) (by omega)
    rw [show u+(z+a-u) = z+a by omega,show u+m+(z+a-u) = z+a+m by omega] at t
    exact t.symm.trans e
  obtain ⟨a,ha,e⟩ := cov (z+m)
  refine ⟨a,ha,?_⟩
  dsimp only
  rw [ite_eq_right (by omega : ¬z+a < u),Nat.add_right_comm]
  exact e

lemma erase_cost (f : ℕ → ℕ) (u m k : ℕ) :
    (∑ i ∈ range (u+m+k), f i) =
    (∑ i ∈ range (u+k), if i < u then f i else f (i+m)) +
    ∑ t ∈ range m, f (u+t) := by
  rw [sum_range_add,sum_range_add,sum_range_add]
  have h : (∑ i ∈ range u, if i < u then f i else f (i+m)) = ∑ i ∈ range u, f i :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have tail (i : ℕ) : (if u+i < u then f (u+i) else f (u+i+m)) = f (u+m+i) := by
    rw [ite_eq_right (by omega : ¬ u+i < u),Nat.add_right_comm]
  simp only [h,tail]
  exact Nat.add_right_comm _ _ _

/-- One unit of strict slack per removed cycle, even if it is shorter
than the state width. At most N initial sites remain uncharged. -/
theorem finite_loss {H : Finset ℕ} {p q N : ℕ} (test : Test H p q)
    (hN : N = 2^(H.sup id)) (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (cov : Covers H f) :
    N*(p*n)+n ≤ N*(q*(∑ i ∈ range n, f i)) + (N*(p*N)+N) := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases e : n ≤ N
    · have := Nat.mul_le_mul_left N (Nat.mul_le_mul_left p e)
      omega
    obtain ⟨u,m,hm,hu,same⟩ := repeat_state (H.sup id) f hf
    rw [← hN] at hu
    let g := fun i => if i < u then f i else f (i+m)
    let k := n-(u+m)
    have eq : n = u+m+k := by unfold k; omega
    have gg (i) : g i ≤ 1 := by unfold g; split <;> apply hf
    have a := ih (u+k) (by omega) g gg (erase_return cov same)
    have b := Nat.mul_le_mul_left N (return_cost test cov hm (by omega) same)
    rw [Nat.mul_add N, Nat.mul_one] at b
    rw [eq,erase_cost,show p*(u+m+k) = p*(u+k)+p*m by
      rw [Nat.add_right_comm u m k,Nat.mul_add p (u+k)], Nat.mul_add N,
      Nat.mul_add q,Nat.mul_add N (q*_)]
    unfold g at a
    omega

theorem witness {H : Finset ℕ} {p q : ℕ} (test : Test H p q) :
    let N := 2^(H.sup id)
    Costs H (range (N*(p*N)+N+1)) p q := by
  intro N
  let n := N*(p*N)+N+1
  intro B _ hn
  let f := fun i => if i ∈ B then 0 else 1
  have cov : Covers H f := by
    intro z
    by_contra! bad
    apply hn
    refine ⟨z,?_⟩
    intro a ha
    by_contra miss
    exact bad a ha (by simp [f,miss])
  have hh := finite_loss test (show N = 2^(H.sup id) from rfl) n f
    (by intro i; unfold f; split <;> decide) cov
  have eq : (range n \ B).card = ∑ i ∈ range n, f i := by
    have he : range n \ B = (range n).filter (fun i => i ∉ B) := by ext; simp
    rw [he,card_filter]
    simp [f]
  change p*(range n).card < q*(range n \ B).card
  rw [card_range,eq]
  by_contra! bad
  have := Nat.mul_le_mul_left N bad
  omega

lemma periodic_sum {m : ℕ} {T : Finset ℕ} (ht : T ⊆ range m) (k : ℕ) :
    (∑ i ∈ range (k*m), if i%m ∈ T then 1 else 0) = k*T.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.succ_mul k T.card]
    congr 1
    have he : (range m).filter (fun i => (k*m+i)%m ∈ T) = T := by
      ext i
      rw [mem_filter,Nat.add_comm (k*m),Nat.add_mul_mod_self_right]
      constructor
      · rintro ⟨hi,h⟩
        rwa [Nat.mod_eq_of_lt (mem_range.mp hi)] at h
      intro hi
      exact ⟨ht hi,by rwa [Nat.mod_eq_of_lt (mem_range.mp (ht hi))]⟩
    rw [← card_filter,he]

theorem necessary {H : Finset ℕ} {p q : ℕ}
    (eventual : ∃ K, ∀ n ≥ K, Costs H (range n) p q) : Test H p q := by
  obtain ⟨K,hK⟩ := eventual
  intro m hm _ T ht hit
  let k := K+1
  let W := range (k*m)
  let B := W.filter fun i => i%m ∉ T
  have no : ¬ Contains B H := by
    rintro ⟨z,hz⟩
    obtain ⟨a,ha,e⟩ := hit (z%m) (mem_range.mpr (Nat.mod_lt z hm))
    rw [Nat.mod_add_mod] at e
    exact (mem_filter.mp (hz a ha)).2 e
  have big : K ≤ k*m := by
    have := Nat.mul_le_mul_left k (show 1 ≤ m from hm)
    rw [Nat.mul_one] at this
    omega
  have qh := hK _ big B (filter_subset _ _) no
  have eq : (W \ B).card = k*T.card := by
    have he : W \ B = W.filter (fun i => i%m ∈ T) := by ext; simp [B]; grind
    rw [he,card_filter]
    exact periodic_sum (mem_powerset.mp ht) k
  change p*W.card < q*(W \ B).card at qh
  rw [eq,show W.card = k*m from card_range _,Nat.mul_left_comm p k,Nat.mul_left_comm q k] at qh
  exact Nat.lt_of_mul_lt_mul_left qh

/-- The same test covers every finite pattern with zero and a positive
offset. It depends only on H and the proposed tolerance. -/
theorem sharp {H : Finset ℕ} (h0 : 0 ∈ H) {a : ℕ} (ha : a ∈ H)
    (ha0 : 0 < a) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    (∃ d : ℕ, 0 < d ∧ Achievable (dilate d H) p q e) ↔ Test H p q := by
  constructor
  · intro h
    exact necessary ((interval_iff h0 ha ha0 hp hq e growth).mp h)
  intro h
  exact (dilation_iff h0 ha ha0 hp hq e growth).mpr ⟨_,witness h⟩

theorem four {a b c p q : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : 0 < p) (hq : 0 < q) (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    (∃ d : ℕ, 0 < d ∧ Achievable (dilate d {0,a,b,c}) p q e) ↔
      ∀ m : ℕ, 0 < m → m ≤ 2^c → ∀ T ∈ (range m).powerset,
        (∀ z ∈ range m, z ∈ T ∨ (z+a)%m ∈ T ∨ (z+b)%m ∈ T ∨ (z+c)%m ∈ T) →
          p*m < q*T.card := by
  have span : ({0,a,b,c} : Finset ℕ).sup id = c := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      change i ≤ c
      omega
    exact le_sup (f := id) (by simp : c ∈ ({0,a,b,c} : Finset ℕ))
  rw [sharp (by simp) (by simp : a ∈ ({0,a,b,c} : Finset ℕ)) ha hp hq e growth]
  unfold Test
  rw [span]
  have eq (m : ℕ) (T : Finset ℕ) (z : ℕ) (hz : z ∈ range m) :
      (∃ x ∈ ({0,a,b,c} : Finset ℕ), (z+x)%m ∈ T) ↔
      (z ∈ T ∨ (z+a)%m ∈ T ∨ (z+b)%m ∈ T ∨ (z+c)%m ∈ T) := by
    simp [Nat.mod_eq_of_lt (mem_range.mp hz)]
  constructor
  · intro h m hm hu T ht hit
    exact h m hm hu T ht (fun z hz => (eq m T z hz).mpr (hit z hz))
  intro h m hm hu T ht hit
  exact h m hm hu T ht (fun z hz => (eq m T z hz).mp (hit z hz))

end PrimePatterns.Periodic
