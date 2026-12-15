import Mixed
import Mathlib.Data.Nat.Prime.Infinite

/-! Realizing arbitrary finite compatibility patterns by least periods of integer tilings. -/
namespace Atlas426.Newman.Mixed

variable {α : Type*} {m : ℕ} {C : Set ℤ}

/-- One prime per allowed group. A missing prime leaves room for a marker. -/
private theorem encode (F : List (Set α)) :
    ∃ (m : ℕ) (u : α → ℕ), 3 ≤ m ∧ (∀ i, 3 ≤ u i ∧ u i ∣ m) ∧
      ∀ S : Set α, S.Nonempty →
        ((∃ d : ℕ, 0 < d ∧ d < m ∧ ∀ i ∈ S, u i ∣ d) ↔ ∃ G ∈ F, S ⊆ G) := by
  classical
  induction F with
  | nil =>
    refine ⟨3, fun _ => 3, le_rfl, fun _ => ⟨le_rfl,dvd_refl _⟩, ?_⟩
    rintro S ⟨i,hi⟩
    constructor
    · rintro ⟨d,hd,hl,h⟩
      exact ((not_lt_of_ge (Nat.le_of_dvd hd (h i hi))) hl).elim
    · simp
  | cons G F ih =>
    obtain ⟨n,v,hn,hv,ih⟩ := ih
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (n+1)
    have cp := pr.coprime_iff_not_dvd.mpr (show ¬ p ∣ n from
      fun h => by have := Nat.le_of_dvd (by omega : 0 < n) h; omega)
    have big : n < p*n := lt_mul_of_one_lt_left (by omega) pr.one_lt
    let u := fun i => if i ∈ G then v i else p*v i
    have old (i : α) : v i ∣ u i := by simp only [u]; split; exact dvd_refl _; exact dvd_mul_left _ _
    refine ⟨p*n,u,by omega,?_,?_⟩
    · intro i
      obtain ⟨h,d⟩ := hv i
      unfold u
      split
      · exact ⟨h,dvd_trans d (dvd_mul_left _ _)⟩
      · exact ⟨le_trans h (Nat.le_mul_of_pos_left _ pr.pos), Nat.mul_dvd_mul_left p d⟩
    intro S hS
    constructor
    · rintro ⟨d,hd,hl,h⟩
      by_cases g : S ⊆ G
      · exact ⟨G, List.mem_cons_self, g⟩
      obtain ⟨i,hi,ni⟩ := Set.not_subset.mp g
      have pd : p ∣ d := dvd_trans (by simp [u,ni] : p ∣ u i) (h i hi)
      obtain ⟨k,rfl⟩ := pd
      have kn := Nat.lt_of_mul_lt_mul_left hl
      have hk : 0 < k := Nat.pos_of_ne_zero (fun e => by simp [e] at hd)
      have vk (j : α) (hj : j ∈ S) : v j ∣ k :=
        (cp.symm.coprime_dvd_left (hv j).2).dvd_of_dvd_mul_left (dvd_trans (old j) (h j hj))
      obtain ⟨H,hH,s⟩ := (ih S hS).mp ⟨k,hk,kn,vk⟩
      exact ⟨H,List.mem_cons_of_mem _ hH,s⟩
    · rintro ⟨H,hH,s⟩
      rcases List.mem_cons.mp hH with rfl | hH
      · exact ⟨n,by omega,big,fun i hi => by simpa [u,s hi] using (hv i).2⟩
      obtain ⟨k,hk,kn,vk⟩ := (ih S hS).mpr ⟨H,hH,s⟩
      refine ⟨p*k,Nat.mul_pos pr.pos hk,Nat.mul_lt_mul_of_pos_left kn pr.pos,fun i hi => ?_⟩
      unfold u
      split
      · exact dvd_trans (vk i hi) (dvd_mul_left _ _)
      · exact Nat.mul_dvd_mul_left _ (vk i hi)

private theorem unshifted {a i : ℕ} (hi : i < m) (h : ¬ a ∣ i) :
    ((m : ℤ)+1)*i ∈ tile m a m :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by simp [point, Int.natCast_dvd_natCast,h]⟩

/-- A single shifted tile suffices in place of the external anchor. -/
private theorem step {a : ℕ} (hm : 3 ≤ m) (ha : 3 ≤ a) (da : a ∣ m)
    (ht : Tiles (tile m a m) C) (x : ℤ) (hx : x ∈ C) :
    ∃ j : ℕ, j < m ∧ x + m - point m 1 0 j ∈ C := by
  let r := (m : ℤ)+1
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := ht (x+m+r)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have il := Finset.mem_range.mp hi
  by_cases di : a ∣ i
  · have nd : ¬ a ∣ i+1 := fun d => by
      have := (Nat.dvd_add_right di).mp d
      have := Nat.le_of_dvd (by decide : 0 < 1) this
      omega
    have il' : i+1 < m := by
      by_contra h
      exact nd (by rwa [show i+1 = m by omega])
    have nd₂ : ¬ a ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    have eq : point m a m i = r*i + m := by simp [point,r,Int.natCast_dvd_natCast,di]
    rw [eq] at hy'
    have e := (ht (x+r*(↑(2 : ℕ)))).unique
      ⟨unshifted (by omega : 2 < m) nd₂, by simpa [r] using hx⟩
      ⟨unshifted il' nd, by
        change x+r*(↑(2 : ℕ))-r*↑(i+1) ∈ C
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Nat.cast_ofNat, mul_two]
        convert hy' using 1; omega⟩
    have ei := mul_left_cancel₀ (show (m : ℤ)+1 ≠ 0 by omega) e
    have := Nat.le_of_dvd (by omega : 0 < i) di
    omega
  · have ip : 0 < i := Nat.pos_of_ne_zero (fun e => di (by simp [e]))
    refine ⟨i-1, by omega, ?_⟩
    have eq : point m a m i = r*i := by simp [point,r,Int.natCast_dvd_natCast,di]
    rw [eq] at hy'
    simp only [point, ite_self, add_zero, Nat.cast_sub ip, Nat.cast_one, mul_sub, mul_one]
    unfold r at hy'
    convert hy' using 1; omega

private theorem necessity {S : Set α} (hm : 3 ≤ m)
    {u : α → ℕ} (hu : ∀ i, u i ∣ m)
    (ht : ∀ i ∈ S, Tiles (tile m (u i) m) C) (hp : Fundamental C (target m)) :
    ∃ d : ℕ, 0 < d ∧ d < m ∧ ∀ i ∈ S, u i ∣ d := by
  by_contra bad
  obtain ⟨a,ha,large⟩ : ∃ a ∈ S, 3 ≤ u a := by
    by_contra small
    refine bad ⟨2,by decide,by omega,fun i hi => ?_⟩
    have low := Nat.pos_of_dvd_of_pos (hu i) (by omega : 0 < m)
    have high : ¬ 3 ≤ u i := fun h => small ⟨i,hi,h⟩
    rcases (show u i = 1 ∨ u i = 2 by omega) with h | h <;> simp [h]
  have forward (x : ℤ) (hx : x ∈ C) : x+m ∈ C := by
    obtain ⟨j,jl,hj⟩ := step hm large (hu a) (ht a ha) x hx
    have dj (i : α) (hi : i ∈ S) : u i ∣ j :=
      by_contra fun nd => block (ht i hi) hx jl nd hj
    have j0 : j = 0 := by_contra fun hn => bad ⟨j,Nat.pos_of_ne_zero hn,jl,dj⟩
    simpa [point,j0] using hj
  have d := (hp.2 m).mp (by
    intro x
    refine ⟨fun hx => ?_,forward x⟩
    obtain ⟨z,⟨hz,hz'⟩,_⟩ := ht a ha x
    have h0 : (m : ℤ) ∈ tile m (u a) m :=
      Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp [point]⟩
    have e := (ht a ha (x+m+m)).unique
      ⟨hz,by rw [show x+(m : ℤ)+m-z = x-z+m+m by omega]; exact forward _ (forward _ hz')⟩
      ⟨h0,by simpa using hx⟩
    rw [e] at hz'
    simpa using forward _ hz')
  have pos : (0 : ℤ) < m := by omega
  exact (not_lt_of_ge (Int.le_of_dvd pos d)) (lt_mul_of_one_lt_right pos (by omega))

/-- Any finite list of allowed groups can be realized. All tiles simultaneously
tile with the same lattice. The prescribed least period realizes exactly the
downward closure of the list, on nonempty subfamilies. -/
theorem universality (F : List (Set α)) :
    ∃ (m : ℕ) (T : α → Finset ℤ), 3 ≤ m ∧
      (∀ i, (T i).card = m ∧ Tiles (T i) {x | (m : ℤ) ∣ x}) ∧
      ∀ S : Set α, S.Nonempty →
        ((∃ C, (∀ i ∈ S, Tiles (T i) C) ∧ Fundamental C (target m)) ↔
          ∃ G ∈ F, S ⊆ G) := by
  obtain ⟨m,u,hm,hu,h⟩ := encode F
  refine ⟨m,fun i => tile m (u i) m,hm,fun i =>
    ⟨size _ (dvd_refl _),lattice (by omega) _ (dvd_refl _)⟩,fun S hs => ?_⟩
  rw [← h S hs]
  constructor
  · rintro ⟨C,ht,hp⟩
    exact necessity hm (fun i => (hu i).2) ht hp
  · rintro ⟨d,hd,hl,hdiv⟩
    exact ⟨witness m d,fun i hi => tiles_mark (by omega)
      (Int.natCast_dvd_natCast.mpr (hdiv i hi)) (Int.natCast_dvd_natCast.mpr (hu i).2)
      (dvd_refl _),fundamental (by omega) (by omega)⟩

end Atlas426.Newman.Mixed

#print axioms Atlas426.Newman.Mixed.universality

namespace Atlas426.Newman.Mixed

/-- Obstructions of every positive size. Removing any index restores
compatibility at the same prescribed fundamental period. -/
theorem minimal_obstruction (n : ℕ) :
    ∃ (m : ℕ) (T : Fin (n+1) → Finset ℤ), 3 ≤ m ∧
      (∀ i, (T i).card = m ∧ Tiles (T i) {x | (m : ℤ) ∣ x}) ∧
      (∀ j, ∃ C, (∀ i, i ≠ j → Tiles (T i) C) ∧ Fundamental C (target m)) ∧
      ¬ ∃ C, (∀ i, Tiles (T i) C) ∧ Fundamental C (target m) := by
  let G := fun j : Fin (n+1) => {i | i ≠ j}
  obtain ⟨m,T,hm,ht,h⟩ := universality (List.ofFn G)
  refine ⟨m,T,hm,ht,?_,?_⟩
  · intro j
    by_cases hj : (G j).Nonempty
    · exact (h _ hj).mpr ⟨G j,List.mem_ofFn.mpr ⟨j,rfl⟩,Set.Subset.rfl⟩
    · exact ⟨witness m 1,fun i hi => (hj ⟨i,hi⟩).elim,
        fundamental (by decide) (by omega)⟩
  · rintro ⟨C,hC,hp⟩
    obtain ⟨A,hA,ha⟩ := (h Set.univ ⟨0,Set.mem_univ _⟩).mp ⟨C,fun i _ => hC i,hp⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
    exact (show j ≠ j from ha (Set.mem_univ j)) rfl

end Atlas426.Newman.Mixed

#print axioms Atlas426.Newman.Mixed.minimal_obstruction


namespace Atlas426.Newman.Mixed

variable {α : Type*} {m : ℕ}

/-- Compatibility for the shifted tiles at the prescribed least period. -/
def Compatible (m : ℕ) (u : α → ℕ) (S : Set α) : Prop :=
  ∃ C, (∀ i ∈ S, Tiles (tile m (u i) m) C) ∧ Fundamental C (target m)

/-- At fixed size, one group per prime suffices, even for infinitely many indices. -/
theorem prime_test (hm : 3 ≤ m) {u : α → ℕ} (hu : ∀ i, u i ∣ m)
    (S : Set α) :
    Compatible m u S ↔ ∃ p : ↥m.primeFactors,
      ∀ i ∈ S, (u i).factorization p.val < m.factorization p.val := by
  have mn : m ≠ 0 := by omega
  constructor
  · rintro ⟨C,ht,hp⟩
    obtain ⟨d,hd,hl,hdiv⟩ := necessity hm hu ht hp
    have h : ¬ m ∣ d := fun e => hl.not_ge (Nat.le_of_dvd hd e)
    rw [← Nat.factorization_prime_le_iff_dvd mn hd.ne'] at h
    obtain ⟨p,e⟩ := not_forall.mp h
    obtain ⟨pr,lt⟩ := not_imp.mp e
    have dvd : p ∣ m := by
      by_contra nd
      exact lt (by rw [Nat.factorization_eq_zero_of_not_dvd nd]; exact Nat.zero_le _)
    refine ⟨⟨p,Nat.mem_primeFactors.mpr ⟨pr,dvd,mn⟩⟩,fun i hi => ?_⟩
    have ui := Nat.pos_of_dvd_of_pos (hu i) (by omega : 0 < m)
    exact lt_of_le_of_lt ((Nat.factorization_le_iff_dvd (by omega : u i ≠ 0)
      hd.ne').mpr (hdiv i hi) p) (lt_of_not_ge lt)
  · rintro ⟨⟨p,hp⟩,h⟩
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have pos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < m) dvd) pr.pos
    have hl := Nat.div_lt_self (by omega : 0 < m) pr.one_lt
    have hd (i : α) (hi : i ∈ S) : u i ∣ m / p := by
      have di := hu i
      have ui := Nat.pos_of_dvd_of_pos di (by omega : 0 < m)
      have un : u i ≠ 0 := by omega
      apply (Nat.factorization_prime_le_iff_dvd un pos.ne').mp
      intro q _
      rw [Nat.factorization_div dvd, Finsupp.tsub_apply, pr.factorization]
      by_cases e : p = q
      · subst q
        rw [Finsupp.single_eq_same]
        exact Nat.le_sub_one_of_lt (h i hi)
      · rw [Finsupp.single_eq_of_ne (Ne.symm e), tsub_zero]
        exact (Nat.factorization_le_iff_dvd un mn).mpr di q
    exact ⟨witness m (m / p : ℕ),fun i hi => tiles_mark (by omega)
      (Int.natCast_dvd_natCast.mpr (hd i hi)) (Int.natCast_dvd_natCast.mpr (hu i))
      (dvd_refl _),fundamental (by omega) (by omega)⟩

/-- Every incompatible family contains an incompatible subfamily of size at
most the number of distinct prime factors of the common tile size. -/
theorem helly (hm : 3 ≤ m) {u : α → ℕ} (hu : ∀ i, u i ∣ m)
    {S : Set α} (bad : ¬ Compatible m u S) :
    ∃ s : Finset α, ↑s ⊆ S ∧ s.card ≤ m.primeFactors.card ∧ ¬ Compatible m u ↑s := by
  classical
  rw [prime_test hm hu] at bad
  have pick (p : ↥m.primeFactors) :
      ∃ i ∈ S, ¬ (u i).factorization p.val < m.factorization p.val := by
    by_contra h
    exact bad ⟨p,fun i hi => by_contra fun e => h ⟨i,hi,e⟩⟩
  choose f hf hblock using pick
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · intro i hi
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
    exact hf p
  · exact Finset.card_image_le.trans (by simp)
  · rw [prime_test hm hu]
    rintro ⟨p,h⟩
    exact hblock p (h _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩))

/-- Full prime-power labels attain the bound at every size m ≥ 3. -/
theorem helly_sharp (hm : 3 ≤ m) :
    ∃ u : ↥m.primeFactors → ℕ, (∀ i, u i ∣ m) ∧
      ∀ S : Set ↥m.primeFactors, Compatible m u S ↔ S ≠ Set.univ := by
  let u := fun p : ↥m.primeFactors => p.val ^ m.factorization p.val
  have hu : ∀ i, u i ∣ m := fun i => Nat.ordProj_dvd _ _
  refine ⟨u,hu,fun S => ?_⟩
  rw [prime_test hm hu]
  constructor
  · rintro ⟨p,h⟩ rfl
    have pr := (Nat.mem_primeFactors.mp p.property).1
    have e := h p (Set.mem_univ _)
    simp [u,pr.factorization_pow] at e
  · intro h
    obtain ⟨p,_,hp⟩ := Set.not_subset.mp (show ¬ Set.univ ⊆ S from
      fun e => h (Set.Subset.antisymm (Set.subset_univ _) e))
    refine ⟨p,fun i hi => ?_⟩
    have ne : p.val ≠ i.val := fun e => hp ((Subtype.ext e : p = i).symm ▸ hi)
    have pr := (Nat.mem_primeFactors.mp i.property).1
    obtain ⟨pp,pd,mn⟩ := Nat.mem_primeFactors.mp p.property
    unfold u
    rw [pr.factorization_pow,Finsupp.single_eq_of_ne ne]
    exact pp.factorization_pos_of_dvd mn pd

end Atlas426.Newman.Mixed

#print axioms Atlas426.Newman.Mixed.prime_test
#print axioms Atlas426.Newman.Mixed.helly
#print axioms Atlas426.Newman.Mixed.helly_sharp

namespace Atlas426.Newman.Mixed

variable {α β : Type*} {m : ℕ}

/-- Each distinct prime can carry an arbitrary group, independently. -/
theorem realize_groups (hm : 3 ≤ m) (G : ↥m.primeFactors → Set α) :
    ∃ u : α → ℕ, (∀ i, u i ∣ m) ∧
      ∀ S : Set α, Compatible m u S ↔ ∃ p, S ⊆ G p := by
  classical
  let keep := fun (i : α) (q : ℕ) => ∀ h : q ∈ m.primeFactors, i ∉ G ⟨q,h⟩
  let f := fun i => m.factorization.filter (keep i)
  have le (i : α) : f i ≤ m.factorization := by
    intro q
    simp only [f, Finsupp.filter_apply]
    split <;> simp
  refine ⟨fun i => (f i).prod (· ^ ·),fun i => Nat.prod_pow_dvd_of_le_factorization
    (le i),fun S => ?_⟩
  rw [prime_test hm (fun i => Nat.prod_pow_dvd_of_le_factorization (le i))]
  apply exists_congr
  intro p
  have eq (i : α) :
      ((f i).prod (· ^ ·)).factorization p.val < m.factorization p.val ↔ i ∈ G p := by
    obtain ⟨pp,d,nz⟩ := Nat.mem_primeFactors.mp p.property
    have pos := pp.factorization_pos_of_dvd nz d
    rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (le i)]
    simp only [f,Finsupp.filter_apply]
    by_cases h : i ∈ G p
    · rw [ite_eq_right (fun e => e p.property h)]
      exact iff_of_true pos h
    · rw [ite_eq_left (show keep i p.val from fun _ => h)]
      exact iff_of_false (lt_irrefl _) h
  exact ⟨fun h i hi => (eq i).mp (h i hi), fun h i hi => (eq i).mpr (h hi)⟩

/-- Exact capacity at a prescribed tile size, for a nonempty antichain of facets. -/
theorem facet_capacity [Fintype β] [Nonempty β] (hm : 3 ≤ m) (G : β → Set α)
    (antichain : ∀ i j, G i ⊆ G j → i = j) :
    (∃ u : α → ℕ, (∀ i, u i ∣ m) ∧
      ∀ S : Set α, Compatible m u S ↔ ∃ j, S ⊆ G j) ↔
        Fintype.card β ≤ m.primeFactors.card := by
  classical
  constructor
  · rintro ⟨u,hu,H⟩
    have pick (j : β) := (prime_test hm hu (G j)).mp
      ((H _).mpr ⟨j,Set.Subset.rfl⟩)
    choose p hp using pick
    have inj : Function.Injective p := by
      intro i j e
      have h : Compatible m u (G i ∪ G j) := by
        refine (prime_test hm hu _).mpr ⟨p i,fun a ha => ?_⟩
        rcases ha with ha | ha
        · exact hp i a ha
        · rw [e]
          exact hp j a ha
      obtain ⟨k,hk⟩ := (H _).mp h
      exact (antichain i k (fun _ ha => hk (Or.inl ha))).trans
        (antichain j k (fun _ ha => hk (Or.inr ha))).symm
    simpa using Fintype.card_le_of_injective p inj
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card β ≤ Fintype.card ↥m.primeFactors by simpa using h)
    let r := Function.invFun e
    have re : Function.LeftInverse r e := Function.leftInverse_invFun e.injective
    obtain ⟨u,hu,H⟩ := realize_groups hm (fun p => G (r p))
    refine ⟨u,hu,fun S => ?_⟩
    rw [H]
    exact ⟨fun ⟨p,hp⟩ => ⟨r p,hp⟩,fun ⟨j,hj⟩ => ⟨e j,by simpa only [re j] using hj⟩⟩

end Atlas426.Newman.Mixed

#print axioms Atlas426.Newman.Mixed.realize_groups
#print axioms Atlas426.Newman.Mixed.facet_capacity
