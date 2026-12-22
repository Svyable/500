module
public import Core709
@[expose] public section
namespace Vertical
open Finset

/-- Count a first coordinate on all invariant fibers. A second coordinate
which determines the invariant together with the first pays for the sum. -/
theorem bill {α : Type} [DecidableEq α] (V : Finset α) (ν f g : α → ℤ)
    (key : ∀ x ∈ V, ∀ y ∈ V, f x = f y → g x = g y → ν x = ν y) :
    ∑ z ∈ V.image ν, ((V.filter fun x => ν x = z).image f).card ≤
      (V.image f).card * (V.image g).card := by
  let P := V.image (fun x => (ν x, f x, g x))
  have hi : Set.InjOn Prod.snd (P : Set (ℤ × ℤ × ℤ)) := by
    intro u hu v hv e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact Prod.ext (key x hx y hy (congrArg Prod.fst e) (congrArg Prod.snd e)) e
  have sub : ∀ w ∈ P, w.2 ∈ V.image f ×ˢ V.image g := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  refine le_trans (b := P.card) ?_ ((card_le_card_of_injOn Prod.snd sub hi).trans
    (card_product _ _).le)
  rw [card_eq_sum_card_fiberwise (s := P) (t := V.image ν) (f := Prod.fst) ?_]
  · apply sum_le_sum
    intro z _
    refine le_trans (b := ((P.filter fun w => w.1 = z).image
      (fun w => w.2.1)).card) (card_le_card ?_) card_image_le
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨ax,bx⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ ax,bx⟩,rfl⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem _ hx

theorem select {α : Type} [DecidableEq α] (V : Finset α) (ν : α → ℤ)
    (S : Finset ℤ) (f : ℤ → α → ℤ) (N : ℕ) (hv : V.Nonempty)
    (cost : ∀ i ∈ S, ∑ z ∈ V.image ν, ((V.filter fun x => ν x = z).image (f i)).card ≤ N^2) :
    ∃ z ∈ V.image ν, ∃ R : ℕ,
      (∀ i ∈ S, ((V.filter fun x => ν x = z).image (f i)).card ≤ R) ∧
      V.card * R ≤ (V.filter fun x => ν x = z).card * (S.card * N^2) := by
  let m := fun z => (V.filter fun x => ν x = z).card
  let r := fun z i => ((V.filter fun x => ν x = z).image (f i)).card
  have total : (∑ z ∈ V.image ν, ∑ i ∈ S, r z i) ≤ S.card * N^2 := by
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum cost : (∑ i ∈ S, ∑ z ∈ V.image ν, r z i) ≤ ∑ _i ∈ S, N^2)
  by_contra bad
  have strict : ∀ z ∈ V.image ν, m z * (S.card * N^2) < V.card * ∑ i ∈ S, r z i := by
    intro z hz
    exact lt_of_not_ge fun le => bad ⟨z,hz,_,fun i hi =>
      single_le_sum (f := r z) (fun _ _ => Nat.zero_le _) hi,le⟩
  have h := sum_lt_sum_of_nonempty (hv.image ν) strict
  rw [← sum_mul, ← mul_sum, show (∑ z ∈ V.image ν, m z) = V.card from
    (card_eq_sum_card_image ν V).symm] at h
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ total)) h

theorem arithmetic {p q n N v m R L : ℕ} (hp : p ≤ q) (hm : 0 < m)
    (cauchy : n^2 ≤ N*v) (cap : m ≤ N) (small : v*R ≤ m*(L*N^2))
    (inner : m^p ≤ R^q) :
    n^(2*q) ≤ L^q * N^(4*q-p) := by
  have a : v^q ≤ N^(q-p) * (L*N^2)^q := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hm p)
    calc
      m^p * v^q ≤ R^q * v^q := Nat.mul_le_mul_right _ inner
      _ = (v*R)^q := by rw [mul_comm,mul_pow]
      _ ≤ (m*(L*N^2))^q := Nat.pow_le_pow_left small q
      _ = m^p * (m^(q-p) * (L*N^2)^q) := by
        rw [mul_pow m, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hp]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap _))
  calc
    n^(2*q) = (n^2)^q := pow_mul _ _ _
    _ ≤ (N*v)^q := Nat.pow_le_pow_left cauchy _
    _ = N^q * v^q := mul_pow _ _ _
    _ ≤ N^q * (N^(q-p) * (L*N^2)^q) := Nat.mul_le_mul_left _ a
    _ = L^q * N^(4*q-p) := by
      rw [show 4*q-p = q + ((q-p) + 2*q) by omega, pow_add N, pow_add N (q-p),
        pow_mul N 2, mul_pow L]
      ring
end Vertical
