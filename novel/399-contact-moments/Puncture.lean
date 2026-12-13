module

public import Shell
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
From Svyable/500 ef473837a4ab4764dc92db09b60dbabd7dd4d569,
novel/399-projection-rank/{Projection,Rate}.lean.
The shared-moment expurgation, integer entropy test and distance reduction
are reproduced here so the combined theorem builds from a single tree.
-/
/-!
# Trifferent codes under puncturing

The pair polynomial is inspired by G. Mergen, Multilinear Support-Rank Bounds
and Fourier Linear Programming for Trifferent Codes (Dec 2026), Theorem 1.
Use all sub-supports in a single moment table, and one label per punctured
word to decode *every* label. No hypothesis on affine span or distance.
-/
namespace ProofAtlas500.Trifference
open Finset

abbrev Word (n : ℕ) := Fin n → Fin 3
variable {n : ℕ}

def Trifferent (C : Finset (Word n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
    ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i

def supp (x y : Word n) := univ.filter fun i => x i ≠ y i

def dropOn (S : Finset (Fin n)) (x : Word n) : Word n :=
  fun i => if i ∈ S then 0 else x i

theorem drop_eq (x y : Word n) (S : Finset (Fin n)) :
    dropOn S x = dropOn S y ↔ supp x y ⊆ S := by
  constructor
  · intro h i hi
    by_contra hi'
    exact (mem_filter.mp hi).2 (by simpa [dropOn, hi'] using congrFun h i)
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [dropOn, hi]
    · have he : x i = y i := by
        by_contra hn
        exact hi (h (mem_filter.mpr ⟨mem_univ i, hn⟩))
      simp [dropOn, hi, he]

abbrev K := ZMod 3
def val3 (x : Fin 3) : K := x.val

private theorem vanish : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    val3 c + (val3 a + val3 b) = 0 := by decide

private theorem live : ∀ a b : Fin 3, a ≠ b →
    val3 a + (val3 a + val3 b) ≠ 0 := by decide

variable {C : Finset (Word n)}

def moment (f : C → K) (T : Finset (Fin n)) : K :=
  ∑ z : C, f z * ∏ i ∈ T, val3 (z.val i)

private def test (f : C → K) (T : Finset (Fin n)) (a : Fin n → K) : K :=
  ∑ z : C, f z * ∏ i ∈ T, (val3 (z.val i) + a i)

private theorem expand (f : C → K) (T : Finset (Fin n)) (a : Fin n → K) :
    test f T a = ∑ U ∈ T.powerset, moment f U * ∏ i ∈ T \ U, a i := by
  unfold test moment
  have dist (z : C) := prod_add (fun i => val3 (z.val i)) a T
  simp_rw [dist, mul_sum]
  rw [sum_comm]
  simp_rw [sum_mul, mul_assoc]

private theorem recover (hC : Trifferent C) {S : Finset (Fin n)}
    (f g : C → K) (hm : ∀ U ⊆ S, moment f U = moment g U)
    (x y : C) (hs : supp x.val y.val ⊆ S) (hxy : x ≠ y) (hy : f y = g y) :
    f x = g x := by
  let T := supp x.val y.val
  let a := fun i => val3 (x.val i) + val3 (y.val i)
  let p := fun z : C => ∏ i ∈ T, (val3 (z.val i) + a i)
  have hx : p x ≠ 0 := by
    have nz : ∀ u v : K, u ≠ 0 → v ≠ 0 → u * v ≠ 0 := by decide
    have nonzero (U : Finset (Fin n)) (hu : U ⊆ T) :
        ∏ i ∈ U, (val3 (x.val i) + a i) ≠ 0 := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert i U hi ih =>
        rw [prod_insert hi]
        exact nz _ _ (live _ _ (mem_filter.mp (hu (mem_insert_self ..))).2)
          (ih ((subset_insert ..).trans hu))
    exact nonzero T (Subset.refl _)
  have hz : ∀ z : C, z ≠ x → z ≠ y → p z = 0 := by
    intro z hzx hzy
    obtain ⟨i, hab, hac, hbc⟩ := hC x x.property y y.property z z.property
      (fun h => hxy (Subtype.ext h)) (fun h => hzx (Subtype.ext h.symm))
      (fun h => hzy (Subtype.ext h.symm))
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ i, hab⟩) (vanish _ _ _ hab hac hbc)
  have ht : test f T a = test g T a := by
    rw [expand, expand]
    exact sum_congr rfl fun U hu => by rw [hm U ((mem_powerset.mp hu).trans hs)]
  have he : ∑ z : C, (f z * p z - g z * p z) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr ht
  rw [sum_eq_single x] at he
  · have cancel : ∀ u v w : K, w ≠ 0 → u * w = v * w → u = v := by decide
    exact cancel _ _ _ hx (sub_eq_zero.mp he)
  · intro z _ hzx
    by_cases hzy : z = y
    · simp [hzy, hy]
    · simp [hz z hzx hzy]
  · simp

/-- One seed label per anchored class and one moment per allowed monomial.
The other words only need a single anchor within the prescribed family. -/
theorem anchor_bound (hC : Trifferent C) {A : Type} [Fintype A] [DecidableEq A]
    (rep : A → C) (D : Finset (Finset (Fin n)))
    (cover : ∀ x : C, ∃ a, ∀ U ⊆ supp x.val (rep a).val, U ∈ D) :
    C.card ≤ Fintype.card A + D.card := by
  let enc : (C → K) → (A → K) × (↥D → K) :=
    fun f => (fun a => f (rep a), fun U => moment f U.val)
  have hinj : Function.Injective enc := by
    intro f g e
    funext x
    obtain ⟨a, ha⟩ := cover x
    have hm : ∀ U ⊆ supp x.val (rep a).val, moment f U = moment g U :=
      fun U hu => congrFun (congrArg Prod.snd e) ⟨U, ha U hu⟩
    have hy : f (rep a) = g (rep a) := congrFun (congrArg Prod.fst e) a
    by_cases h : x = rep a
    · rw [h, hy]
    · exact recover hC f g hm x (rep a) (Subset.refl _) h hy
  have b := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    ← pow_add, K] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp b

/-- A single table of squarefree moments controls all losses at once. -/
theorem projection (hC : Trifferent C) (S : Finset (Fin n)) :
    C.card ≤ (C.image (dropOn S)).card + 2 ^ S.card := by
  let D := C.image (dropOn S)
  have pre : ∀ d : D, ∃ y : C, dropOn S y.val = d.val := by
    intro d
    obtain ⟨y, hy, e⟩ := mem_image.mp d.property
    exact ⟨⟨y, hy⟩, e⟩
  choose rep hr using pre
  have b := anchor_bound hC rep S.powerset (by
    intro x
    let d : D := ⟨dropOn S x.val, mem_image_of_mem _ x.property⟩
    refine ⟨d, fun U hU => mem_powerset.mpr (hU.trans ?_)⟩
    exact (drop_eq ..).mp (hr d).symm)
  simpa only [Fintype.card_coe, card_powerset] using b

/-- Minimum distance strictly greater than r. -/
def Separated (B : Finset (Word n)) (r : ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → r < (supp x y).card

def ball (n r : ℕ) := (univ : Finset (Fin n)).powerset.filter fun U => U.card ≤ r

/-- Expurgation at the cost of a binary ball, regardless of code size. -/
theorem expurgate (hC : Trifferent C) (r : ℕ) :
    ∃ B ⊆ C, Trifferent B ∧ Separated B r ∧ C.card ≤ B.card + (ball n r).card := by
  classical
  let L := C.powerset.filter fun B => Separated B r
  have hp : L.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Separated]⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image L Finset.card hp
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hsub
  refine ⟨B, sub, fun x hx y hy z hz => hC x (sub hx) y (sub hy) z (sub hz), hsep, ?_⟩
  have near (x : C) : ∃ y ∈ B, (supp x.val y).card ≤ r := by
    by_contra! h
    have nx : x.val ∉ B := by
      intro hx
      have := h _ hx
      simp [supp] at this
    have hi : insert x.val B ∈ L := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset x.property sub), ?_⟩
      intro y hy z hz ne
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp hz with hz | hz
        · exact (ne hz.symm).elim
        · exact h z hz
      · rcases mem_insert.mp hz with rfl | hz
        · have eq : supp y x.val = supp x.val y := by
            ext i
            simp [supp, ne_comm]
          rw [eq]
          exact h y hy
        · exact hsep y hy z hz ne
    have := hmax _ hi
    rw [card_insert_of_notMem nx] at this
    omega
  have hb := anchor_bound hC (fun y : B => (⟨y.val,sub y.property⟩ : C)) (ball n r) (by
    intro x
    obtain ⟨y,hy,he⟩ := near x
    exact ⟨⟨y,hy⟩, fun U hu => mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), (card_le_card hu).trans he⟩⟩)
  simpa using hb

/-- Rational exponential upper bounds up to a constant factor, starting
at any sufficiently large length. The predicate selects the code class. -/
def Bound (P : ∀ n, Finset (Word n) → Prop) (a b : ℕ) : Prop :=
  ∃ K N : ℕ, ∀ n ≥ N, ∀ C : Finset (Word n), Trifferent C → P n C →
    C.card * b^n ≤ K * a^n

def free (_n : ℕ) (_C : Finset (Word _n)) := True

private theorem restrict {P : ∀ n, Finset (Word n) → Prop} {a b : ℕ} :
    Bound free a b → Bound P a b := by
  rintro ⟨c,N,h⟩
  exact ⟨c,N, fun n hn C hc _ => h n hn C hc trivial⟩

private theorem mono_weight {n p q i j : ℕ} (hp : p ≤ q) (hi : i ≤ j) (hj : j ≤ n) :
    p^j * q^(n-j) ≤ p^i * q^(n-i) := by
  have e : n-i = (j-i) + (n-j) := by omega
  rw [e, pow_add, ← mul_assoc]
  conv_lhs => lhs; rw [← Nat.add_sub_of_le hi, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

private theorem weighted (n r p q : ℕ) (hp : p ≤ q) (hr : r ≤ n) :
    (ball n r).card * (p^r * q^(n-r)) ≤ (p+q)^n := by
  let I : Finset (Fin n) := univ
  have size : I.card = n := by simp [I]
  have h := prod_add (fun _ => p) (fun _ => q) I
  simp only [prod_const, size] at h
  rw [h, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (show ball n r ⊆ I.powerset from filter_subset _ _))
  refine sum_le_sum fun U hu => ?_
  obtain ⟨hu, hU⟩ := mem_filter.mp hu
  rw [card_sdiff_of_subset (mem_powerset.mp hu), size]
  exact mono_weight hp hU hr

/-- Integer entropy test. The certificate only involves the chosen constants. -/
theorem entropy_test {p q a b : ℕ} (hp : p ≤ q) (hq : 0 < q)
    (cert : ((p+q)*b)^(p+q) ≤ a^(p+q) * (p^p*q^q)) (n : ℕ) :
    (ball n (p*n/(p+q))).card * b^n ≤ a^n := by
  let d := p+q
  let r := p*n/d
  have hd : 0 < d := by unfold d; omega
  have hr : r ≤ n := by
    exact Nat.div_le_of_le_mul (by unfold d; nlinarith)
  have he : r*d ≤ p*n := Nat.div_mul_le_self _ _
  have hq' : q*n = n*d-p*n := by unfold d; rw [mul_add, mul_comm n p, mul_comm n q]; omega
  have hw : (p^p*q^q)^n ≤ (p^r*q^(n-r))^d := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.sub_mul, hq']
    apply mono_weight hp he
    unfold d
    nlinarith
  have hpos : 0 < p^p*q^q := by
    apply Nat.mul_pos _ (Nat.pow_pos hq)
    by_cases h : p = 0
    · simp [h]
    · exact Nat.pow_pos (by omega)
  have hw' := (Nat.pow_pos hpos (n := n)).trans_le hw
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply Nat.le_of_mul_le_mul_right _ hw'
  change ((ball n r).card*b^n)^d * (p^r*q^(n-r))^d ≤ (a^n)^d * _
  rw [← mul_pow, mul_right_comm _ (b^n)]
  calc
    _ ≤ ((p+q)^n*b^n)^d := Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (weighted n r p q hp hr)) _
    _ = (((p+q)*b)^d)^n := by rw [← mul_pow, ← pow_mul, mul_comm n, pow_mul]
    _ ≤ (a^d * (p^p*q^q))^n := Nat.pow_le_pow_left cert _
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul a, mul_comm d n, pow_mul]
      exact Nat.mul_le_mul_left _ hw

def far (n : ℕ) (C : Finset (Word n)) := Separated C (7*n/50)

/-- For any target base at least 1.49925, it suffices to work at
relative distance strictly above 14 percent. -/
theorem far_iff {a b : ℕ} (hb : 5997*b ≤ 4000*a) :
    Bound free a b ↔ Bound far a b := by
  refine ⟨restrict, ?_⟩
  rintro ⟨c,N,h⟩
  refine ⟨c+1,N,?_⟩
  intro n hn C hc _
  obtain ⟨B,_,ht,hs,he⟩ := expurgate hc (7*n/50)
  have bv : (ball n (7*n/50)).card * 4000^n ≤ 5997^n :=
    entropy_test (p := 7) (q := 43) (by decide) (by decide) (by decide) n
  have hv : (ball n (7*n/50)).card * b^n ≤ a^n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 4000) (n := n))
    rw [← mul_assoc, mul_comm (4000^n), ← mul_pow 4000]
    apply (Nat.mul_le_mul_right _ bv).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hb n
  rw [add_mul, one_mul]
  exact (Nat.mul_le_mul_right _ he).trans (by rw [add_mul]; exact Nat.add_le_add (h n hn B ht hs) hv)

/-- A uniform exponential improvement on the Elias base. -/
def BeatsElias (P : ∀ n, Finset (Word n) → Prop) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ 2*a < 3*b ∧ Bound P a b

/-- Exact reduction of the strict exponential improvement problem. -/
theorem beats_iff : BeatsElias free ↔ BeatsElias far := by
  constructor
  · rintro ⟨a,b,hb,he,h⟩
    exact ⟨a,b,hb,he,restrict h⟩
  · rintro ⟨a,b,hb,he,h⟩
    by_cases ha : 5997*b ≤ 4000*a
    · exact ⟨a,b,hb,he,(far_iff ha).mpr h⟩
    refine ⟨5997,4000,by decide,by decide,(far_iff (by decide)).mpr ?_⟩
    obtain ⟨c,N,hc⟩ := h
    refine ⟨c,N,?_⟩
    intro n hn C ht hf
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
    rw [mul_right_comm, mul_assoc c, ← mul_pow]
    apply (Nat.mul_le_mul_right _ (hc n hn C ht hf)).trans
    rw [mul_assoc, ← mul_pow, mul_comm a, mul_comm 5997 b]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end ProofAtlas500.Trifference
