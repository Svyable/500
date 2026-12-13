module

public import Normal
public import Marginals

@[expose] public section

namespace PrimeRota
open Latin Finset Equiv
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p
local notation "I" => Option (ZMod p)

noncomputable def d (p : ℕ) [Fact p.Prime] : ℤ := (Nat.factorial (p-1) : ℤ)^2 * redSum p

lemma single_count (h : 2 < p) (a x : I) :
    mass (fun L : Latin I => L.row a a = x) = (p:ℤ)^2 * d p := by
  rw [show (p:ℤ)^2 * d p = (Nat.factorial p : ℤ)^2 * redSum p by
    have fac : Nat.factorial p = p * Nat.factorial (p-1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using Nat.factorial_succ (p-1)
    rw [fac,Nat.cast_mul,mul_pow,d,mul_assoc]]
  rw [← normalize h]
  apply mass_equiv (even_size h) (swap none a) (swap none a) (swap x none)
  intro L
  simp only [move,Perm.mul_apply,swap_apply_left]
  symm
  simpa only [swap_apply_left] using
    (show swap x none (L.row a a) = swap x none x ↔ L.row a a = x from (swap x none).injective.eq_iff)

lemma pair_same (h : 2 < p) (a b x : I) (ab : a ≠ b) :
    two a b x x = (p:ℤ) * d p := by
  let P := fun L : Latin I => L.row a a = x
  let f := fun k => mass (fun L => P L ∧ L.row b k = x)
  have eq := single_count h a x
  have q : f a = 0 := impossible _ (fun L e => col_distinct L a b x ab e.1 e.2)
  have e : ∀ k, k ≠ a → f k = f b := by
    apply slot (even_size h) P a b x
    intro k ka L
    simp [P,move,swap_apply_of_ne_of_ne ab ka.symm]
  have card : (Fintype.card I : ℤ) - 1 = p := by simp [ZMod.card]
  rw [locations P b x, total1 a b ab f e, card, q, zero_add] at eq
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  exact eq.trans (by ring)

lemma pair_diff (h : 2 < p) (a b x y : I) (ab : a ≠ b) (xy : x ≠ y) :
    two a b x y = ((p:ℤ)-1) * d p := by
  have eq := single_count h a x
  have e (k : I) (ne : k ≠ x) : two a b x k = two a b x y := by
    apply mass_equiv (even_size h) 1 1 (swap k y)
    intro L
    have q (t : I) : swap k y t = y ↔ t = k := by
      simpa only [swap_apply_left] using (show swap k y t = swap k y k ↔ t = k from (swap k y).injective.eq_iff)
    have z (t : I) : swap k y t = x ↔ t = x := by
      simpa only [swap_apply_of_ne_of_ne ne.symm xy] using
        (show swap k y t = swap k y x ↔ t = x from (swap k y).injective.eq_iff)
    simp [move,z,q]
  have card : (Fintype.card I : ℤ) - 1 = p := by simp [ZMod.card]
  rw [marginal _ (fun L => L.row b b)] at eq
  change ∑ y, two a b x y = _ at eq
  rw [total1 x y xy _ e, card, pair_same h a b x ab] at eq
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  calc
    _ = (p:ℤ)^2 * d p - (p:ℤ) * d p := by rw [← eq]; ring
    _ = _ := by ring

lemma three_same (h : 2 < p) (a b c x : I) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ((p:ℤ)-1) * three a b c x x x = (p:ℤ) * d p := by
  let P := fun L : Latin I => L.row a a = x ∧ L.row b b = x
  let f := fun k => mass (fun L => P L ∧ L.row c k = x)
  have e (k : I) (ka : k ≠ a) (kb : k ≠ b) : f k = f c := by
    apply mass_equiv (even_size h) 1 (swap c k) 1
    intro L
    simp [P,move,swap_apply_of_ne_of_ne ac ka.symm,swap_apply_of_ne_of_ne bc kb.symm]
  have za : f a = 0 := impossible _ (fun L q => col_distinct L a c x ac q.1.1 q.2)
  have zb : f b = 0 := impossible _ (fun L q => col_distinct L b c x bc q.1.2 q.2)
  have eq : mass P = (p:ℤ)*d p := pair_same h a b x ab
  have card : (Fintype.card I : ℤ) - 2 = p-1 := by simp [ZMod.card]; ring
  rw [locations P c x,total2 a b c ab f e,za,zb,zero_add,zero_add,card] at eq
  exact eq

lemma three_twice (h : 2 < p) (a b c x y : I) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (xy : x ≠ y) :
    ((p:ℤ)-1) * three a b c x x y = ((p:ℤ)-2) * d p := by
  have e (k : I) (ne : k ≠ x) : three a b c x x k = three a b c x x y := by
    apply mass_equiv (even_size h) 1 1 (swap k y)
    intro L
    have q (t : I) : swap k y t = y ↔ t = k := by
      simpa only [swap_apply_left] using (show swap k y t = swap k y k ↔ t = k from (swap k y).injective.eq_iff)
    have z (t : I) : swap k y t = x ↔ t = x := by
      simpa only [swap_apply_of_ne_of_ne ne.symm xy] using
        (show swap k y t = swap k y x ↔ t = x from (swap k y).injective.eq_iff)
    simp [move,z,q]
  have eq := pair_same h a b x ab
  unfold two at eq
  rw [marginal _ (fun L => L.row c c)] at eq
  change ∑ y, three a b c x x y = _ at eq
  have card : (Fintype.card I : ℤ) - 1 = p := by simp [ZMod.card]
  rw [total1 x y xy _ e,card] at eq
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  calc
    _ = ((p:ℤ)-1) * (three a b c x x x + p * three a b c x x y) -
        ((p:ℤ)-1) * three a b c x x x := by ring
    _ = _ := by rw [eq,three_same h a b c x ab ac bc]; ring

lemma three_diff (h : 2 < p) (a b c x y z : I) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ((p:ℤ)-1)^2 * three a b c x y z = (((p:ℤ)-1)^2-2*(p-2:ℤ)) * d p := by
  have e (k : I) (u : k ≠ x) (v : k ≠ y) : three a b c x y k = three a b c x y z := by
    apply mass_equiv (even_size h) 1 1 (swap k z)
    intro L
    have q (t : I) : swap k z t = z ↔ t = k := by
      simpa only [swap_apply_left] using (show swap k z t = swap k z k ↔ t = k from (swap k z).injective.eq_iff)
    have fix (m : I) (mk : m ≠ k) (mz : m ≠ z) (t : I) : swap k z t = m ↔ t = m := by
      simpa only [swap_apply_of_ne_of_ne mk mz] using
        (show swap k z t = swap k z m ↔ t = m from (swap k z).injective.eq_iff)
    simp [move,fix x u.symm xz,fix y v.symm yz,q]
  have eq := pair_diff h a b x y ab xy
  unfold two at eq
  rw [marginal _ (fun L => L.row c c)] at eq
  change ∑ z, three a b c x y z = _ at eq
  have card : (Fintype.card I : ℤ) - 2 = p-1 := by simp [ZMod.card]; ring
  rw [total2 x y z xy _ e,card,three_ac a b c x y x,three_bca a b c x y y] at eq
  calc
    _ = ((p:ℤ)-1) * (three a c b x x y + three b c a y y x + (p-1:ℤ)*three a b c x y z)
        - ((p:ℤ)-1) * three a c b x x y - ((p:ℤ)-1) * three b c a y y x := by ring
    _ = _ := by
      rw [eq,three_twice h a c b x y ac ab bc.symm xy,
        three_twice h b c a y x bc ab.symm ac.symm xy.symm]
      ring

end PrimeRota
