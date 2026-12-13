import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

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
private def val3 (x : Fin 3) : K := x.val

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

/-- Integer form of the binary entropy estimate. -/
theorem volume (n r b : ℕ) (hb : 0 < b) :
    (ball n r).card * b ^ (n-r) ≤ (1+b)^n := by
  let I : Finset (Fin n) := univ
  have size : I.card = n := by simp [I]
  have h := prod_add (fun _ => (1 : ℕ)) (fun _ => b) I
  simp only [prod_const, one_pow, one_mul, size] at h
  rw [h, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (show ball n r ⊆ I.powerset from filter_subset _ _))
  refine sum_le_sum fun U hu => Nat.pow_le_pow_right hb ?_
  obtain ⟨hu, hr⟩ := mem_filter.mp hu
  rw [card_sdiff_of_subset (mem_powerset.mp hu), size]
  omega

/-- Neighbours at *one exact support*, omitting loops. -/
def neighbours (C : Finset (Word n)) (S : Finset (Fin n)) (x : Word n) :=
  C.filter fun y => x ≠ y ∧ supp x y = S

private theorem ternary : ∀ a b c d : Fin 3,
    b ≠ c → b ≠ d → c ≠ d → (a ≠ b ↔ a ≠ c) → (a ≠ b ↔ a ≠ d) → False := by
  decide

/-- At every coordinate, all the neighbours use at most two symbols. -/
theorem degree (hC : Trifferent C) (S : Finset (Fin n)) (x : Word n) :
    (neighbours C S x).card ≤ 2 := by
  by_contra! h
  obtain ⟨b,hb,c,hc,d,hd,hbc,hbd,hcd⟩ := two_lt_card.mp h
  simp only [neighbours, mem_filter] at hb hc hd
  obtain ⟨i, u, v, w⟩ := hC b hb.1 c hc.1 d hd.1 hbc hbd hcd
  have eq (y : Word n) (hy : supp x y = S) : x i ≠ y i ↔ i ∈ S := by
    rw [← hy]
    simp [supp]
  exact ternary (x i) _ _ _ u v w ((eq b hb.2.2).trans (eq c hc.2.2).symm)
    ((eq b hb.2.2).trans (eq d hd.2.2).symm)

private theorem local_count (hC : Trifferent C) (S : Finset (Fin n))
    (d : Word n) (hd : d ∈ C.image (dropOn S)) :
    (∑ x ∈ C with dropOn S x = d, (neighbours C S x).card) + 3 ≤
    3 * (C.filter fun x => dropOn S x = d).card := by
  let F := C.filter fun x => dropOn S x = d
  have pos : 0 < F.card := by
    obtain ⟨x,hx,e⟩ := mem_image.mp hd
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,e⟩⟩
  have bd (x) (hx : x ∈ F) : (neighbours C S x).card ≤ min 2 (F.card - 1) := by
    refine le_min (degree hC S x) ?_
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    obtain ⟨hy',hxy,e⟩ := mem_filter.mp hy
    have eq := (drop_eq x y S).mpr (le_of_eq e)
    exact mem_erase.mpr ⟨Ne.symm hxy, mem_filter.mpr ⟨hy',eq.symm.trans (mem_filter.mp hx).2⟩⟩
  have b := sum_le_card_nsmul F _ _ bd
  rw [smul_eq_mul] at b
  apply le_trans (Nat.add_le_add_right b 3)
  change F.card * min 2 (F.card - 1) + 3 ≤ 3 * F.card
  by_cases h : F.card ≥ 3
  · rw [min_eq_left (by omega)]
    omega
  · interval_cases F.card <;> decide

/-- Ordered pairs with one prescribed support. The stronger form charges
three units for every distinct punctured word. -/
theorem charged (hC : Trifferent C) (S : Finset (Fin n)) :
    (∑ x ∈ C, (neighbours C S x).card) + 3 * (C.image (dropOn S)).card ≤
      3 * C.card := by
  have h := sum_le_sum (local_count hC S)
  have hm : ∀ i ∈ C, dropOn S i ∈ C.image (dropOn S) := fun _ hi => mem_image_of_mem _ hi
  rw [sum_add_distrib, sum_fiberwise_of_maps_to hm, sum_const, smul_eq_mul,
    mul_comm _ 3, ← mul_sum, sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem hm] at h
  exact h

theorem exact_support (hC : Trifferent C) (S : Finset (Fin n)) :
    (∑ x ∈ C, (neighbours C S x).card) ≤ 3 * 2 ^ S.card := by
  have := projection hC S
  have := charged hC S
  omega

/-- All ordered pairs of distinct words at Hamming distance w. -/
theorem distance (hC : Trifferent C) (w : ℕ) :
    (∑ x ∈ C, (C.filter fun y => x ≠ y ∧ (supp x y).card = w).card) ≤
      n.choose w * (3 * 2 ^ w) := by
  let D := powersetCard w (univ : Finset (Fin n))
  have split (x : Word n) :
      (C.filter fun y => x ≠ y ∧ (supp x y).card = w).card =
      ∑ S ∈ D, (neighbours C S x).card := by
    simp only [neighbours, ← filter_filter]
    rw [sum_card_fiberwise_eq_card_filter]
    simp [D, filter_filter]
  simp_rw [split]
  rw [sum_comm]
  have h : D.card = n.choose w := by simp [D]
  rw [← h, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro S hs
  have e : S.card = w := (mem_powersetCard.mp hs).2
  exact e ▸ exact_support hC S

#print axioms anchor_bound
#print axioms expurgate
#print axioms volume
#print axioms projection
#print axioms degree
#print axioms charged
#print axioms exact_support
#print axioms distance
end ProofAtlas500.Trifference
