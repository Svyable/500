module
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
/-! # Erdős 709
The definitions window, HasDistinctMultiples, Works and the final theorem
one_third are the comparison target. This file includes a full proof.
It extracts the proof from Svyable/500 #342, omitting unused results. -/
@[expose] public section
namespace Vertical
open Finset
theorem card_sq_le_image_mul_fiberPairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (f : α → β) :
    G.card ^ 2 ≤ (G.image f).card * ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card := by
  classical
  set c : β → ℕ := fun v => (G.filter (fun x => f x = v)).card with hc
  have hsum : ∑ v ∈ G.image f, c v = G.card := by
    simpa [hc] using (Finset.card_eq_sum_card_image f G).symm
  have hV : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card
      = ∑ v ∈ G.image f, c v ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s :=
      (G ×ˢ G).filter (fun p => f p.1 = f p.2)) (t := G.image f)
      (f := fun p => f p.1) ?_]
    · apply Finset.sum_congr rfl
      intro v hv; have hfib : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).filter
            (fun p => f p.1 = v)
          = (G.filter (fun x => f x = v)) ×ˢ (G.filter (fun x => f x = v)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxv⟩
          exact ⟨⟨hx, hxv⟩, ⟨hy, by rw [← hxy, hxv]⟩⟩
        · rintro ⟨⟨hx, hxv⟩, ⟨hy, hyv⟩⟩
          exact ⟨⟨⟨hx, hy⟩, by rw [hxv, hyv]⟩, hxv⟩
      rw [hfib, Finset.card_product]
      show c v * c v = c v ^ 2
      ring
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f hp.1.1)
  have hCauchy : (∑ v ∈ G.image f, (c v : ℤ)) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, (c v : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hNat : (∑ v ∈ G.image f, c v) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, c v ^ 2 := by
    apply Int.ofNat_le.mp; simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]; exact hCauchy
  rw [hsum, ← hV] at hNat
  exact hNat
end Vertical
namespace Erdos709
open Finset
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)
def HasDistinctMultiples (A : Finset ℕ) (start length : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ, Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, choice a ∈ window start length ∧ a ∣ choice a
def Works (n k : ℕ) : Prop := ∀ (A : Finset ℕ) (M : ℕ),
    A.card = n → M ∈ A → (∀ a ∈ A, a ≤ M) → (∀ a ∈ A, 2 ≤ a) →
    ∀ start : ℕ, HasDistinctMultiples A start (k * M)
def neighborhood (S : Finset ℕ) (start length : ℕ) : Finset ℕ :=
  (window start length).filter (fun x => ∃ d ∈ S, d ∣ x)
section
def triples (D U : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (D ×ˢ U ×ˢ U).filter fun p => 2*p.2.1 ≡ p.2.2 [MOD p.1]
def energy (D U : Finset ℕ) : ℕ := ∑ x ∈ U, ∑ y ∈ U, (D.filter fun d => 2*x ≡ 2*y [MOD d]).card
private def pairs (U : Finset ℕ) (f g : ℕ → ℕ) :=
  (U ×ˢ U).filter fun w => f w.1 = g w.2
private theorem decompose (U : Finset ℕ) (f g : ℕ → ℕ) (Z : Finset ℕ)
    (h : ∀ x ∈ U, f x ∈ Z) :
    (pairs U f g).card = ∑ z ∈ Z,
      (U.filter fun x => f x = z).card * (U.filter fun y => g y = z).card := by
  rw [card_eq_sum_card_fiberwise (s := pairs U f g) (t := Z) (f := fun p => f p.1) ?_]
  · apply sum_congr rfl
    intro z _
    rw [← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [pairs,mem_filter,mem_product]; grind
  · intro p hp
    exact h _ (mem_product.mp (mem_filter.mp hp).1).1
private theorem cross (U : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x y, g x = g y → f x = f y) :
    (pairs U f g).card ≤ (pairs U f f).card := by
  let Z := U.image f ∪ U.image g
  have hf : ∀ x ∈ U, f x ∈ Z := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hg : ∀ x ∈ U, g x ∈ Z := fun x hx => mem_union_right _ (mem_image_of_mem _ hx)
  have small : (pairs U g g).card ≤ (pairs U f f).card := by
    apply card_le_card; intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h _ _ (mem_filter.mp hp).2⟩
  have cs : 2 * (pairs U f g).card ≤ (pairs U f f).card + (pairs U g g).card := by
    rw [decompose U f g Z hf,decompose U f f Z hf,decompose U g g Z hg,
      mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro z _
    have am (a b : ℕ) : 2 * (a*b) ≤ a*a + b*b := by
      rcases le_total a b with le | le
      · nlinarith [Nat.mul_le_mul_left (b-a) le, Nat.sub_add_cancel le]
      · nlinarith [Nat.mul_le_mul_left (a-b) le, Nat.sub_add_cancel le]
    exact am _ _
  omega
theorem triples_le (D U : Finset ℕ) : (triples D U).card ≤ energy D U := by
  have eq : (triples D U).card = ∑ d ∈ D,
      (pairs U (fun x => 2*x % d) (fun y => y % d)).card := by
    simp only [triples,card_filter,sum_product,pairs]
    rfl
  rw [eq]; refine (sum_le_sum (s := D) (fun d _ => cross U (fun x => 2*x % d)
    (fun x => x % d) (fun x y h => Nat.ModEq.mul_left 2 (show x ≡ y [MOD d] from h)))).trans ?_
  unfold energy; simp only [pairs, card_filter, sum_product]; rw [sum_comm]
  apply le_of_eq; apply sum_congr rfl; intro x _
  rw [sum_comm]
  rfl
end
section
def stepSize (p : ℕ × ℕ) := p.1 * p.2
def loadAt (P : Finset (ℕ × ℕ)) (z : ℕ) :=
  (P.filter fun p => stepSize p = z).card
end
section
def products (D : Finset ℕ) (k : ℕ) := (D ×ˢ Icc 1 k).image stepSize
end
section
def equalProducts (D : Finset ℕ) (K : ℕ) := let P := D ×ˢ Icc 1 K
  (P ×ˢ P).filter fun p => stepSize p.1 = stepSize p.2
def collisions (D : Finset ℕ) (K : ℕ) := (equalProducts D K).card
def offSet (D U : Finset ℕ) :=
  (U ×ˢ U ×ˢ D).filter fun p => p.1 ≠ p.2.1 ∧ 2*p.1 ≡ 2*p.2.1 [MOD p.2.2]
theorem split_energy (D U : Finset ℕ) :
    energy D U = U.card * D.card + (offSet D U).card := by
  unfold energy; have eq (x y : ℕ) :
      (D.filter fun d => 2*x ≡ 2*y [MOD d]).card =
        (if x = y then D.card else 0) +
        (D.filter fun d => x ≠ y ∧ 2*x ≡ 2*y [MOD d]).card := by
    by_cases e : x = y
    · subst y; simp [Nat.ModEq]
    · simp [e]
  simp_rw [eq, sum_add_distrib]; simp only [offSet,card_filter,sum_product]
  congr 1
  simp [sum_ite_eq]
end
section
theorem short_products (D : Finset ℕ) (k : ℕ) :
    (D.card*k)^2 ≤ (products D k).card * collisions D (12*k) := by
  have h := Vertical.card_sq_le_image_mul_fiberPairs (D ×ˢ Icc 1 k) stepSize
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at h
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_)); intro p hp
  simp only [equalProducts,mem_filter,mem_product,mem_Icc] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1,hp.1.1.2.1,by omega⟩,⟨hp.1.2.1,hp.1.2.2.1,by omega⟩⟩,hp.2⟩
end
section
theorem divisor_power (p : ℕ) (hp : 0 < p) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → n.divisors.card^p ≤ B*n := by
  refine ⟨(p^p)^(2^p),pow_pos (pow_pos hp _) _,?_⟩; intro n hn
  have small (e : ℕ) : (e+1)^p ≤ p^p * 2^e := by
    have h : e+1 ≤ p*(e/p+1) := by
      have := Nat.mod_add_div e p; have := Nat.mod_lt e hp; rw [mul_add,mul_one]
      omega
    calc
      _ ≤ (p*(2^(e/p)))^p := Nat.pow_le_pow_left
        (h.trans (Nat.mul_le_mul_left p (Nat.lt_two_pow_self (n := e/p)))) _
      _ = p^p * 2^(p*(e/p)) := by rw [mul_pow,← pow_mul,mul_comm (e/p)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le e p))
  have bound (q : ℕ) (hq : q ∈ n.primeFactors) (e : ℕ) :
      (e+1)^p ≤ (if q < 2^p then p^p else 1)*q^e := by
    split
    · exact (small e).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _))
    · rename_i h
      rw [one_mul]
      calc
        _ ≤ (2^e)^p := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) p
        _ = (2^p)^e := by rw [← pow_mul,mul_comm e, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) e
  rw [Nat.card_divisors hn.ne',← prod_pow]
  refine (Finset.prod_le_prod (fun q hq => bound q hq (n.factorization q))).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const]
  have eq : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  rw [eq]; apply Nat.mul_le_mul_right; apply Nat.pow_le_pow_right (pow_pos hp _)
  simpa only [card_range] using card_le_card
    (show (n.primeFactors.filter fun q => q < 2^p) ⊆ range (2^p) from
      fun q h => mem_range.mpr (mem_filter.mp h).2)
end
section
variable {α : Type} [DecidableEq α]
def walks (D : Finset ℕ) (S : Finset α) (f : α → ℕ) :=
  ((D ×ˢ S) ×ˢ (D ×ˢ S)).filter fun w => w.1.1*f w.1.2 = w.2.1*f w.2.2
private theorem double_walk {D : Finset ℕ} {S : Finset α} {f : α → ℕ}
    (pos : ∀ x ∈ S, 0 < f x) :
    (walks D S f).card^2 ≤ D.card *
      (walks D (S ×ˢ S) (fun x => f x.1 * f x.2)).card := by
  let W := walks D S f; let key := fun w : (ℕ × α) × (ℕ × α) => w.1.1
  have h := Vertical.card_sq_le_image_mul_fiberPairs W key
  have sub : W.image key ⊆ D := by
    intro d hd; obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    exact (mem_product.mp (mem_product.mp (mem_filter.mp hw).1).1).1
  refine h.trans (Nat.mul_le_mul (card_le_card sub) ?_)
  apply card_le_card_of_injOn (fun p =>
    ((p.1.2.1,p.1.2.2,p.2.1.2),(p.2.2.1,p.2.2.2,p.1.1.2)))
  · rintro ⟨⟨⟨m,x⟩,d,y⟩,⟨n,u⟩,e,v⟩ hp
    replace hp := mem_filter.mp hp
    simp only [mem_filter,mem_product,W,walks,key] at hp
    obtain ⟨⟨⟨⟨⟨a,b⟩,c,hx⟩,p⟩,⟨⟨⟨_,hu⟩,g,hv⟩,q⟩⟩,rfl⟩ := hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨c,mem_product.mpr ⟨hx,hu⟩⟩,mem_product.mpr ⟨g,mem_product.mpr ⟨hv,b⟩⟩⟩,?_⟩
    change d * (f y * f u) = e * (f v * f x)
    rw [← mul_assoc,← p,← mul_assoc e,← q]; ring
  · rintro ⟨⟨⟨m,x⟩,d,y⟩,⟨n,u⟩,e,v⟩ hp ⟨⟨⟨m',x'⟩,d',y'⟩,⟨n',u'⟩,e',v'⟩ hq eq
    simp only [mem_coe,mem_filter,mem_product,W,walks,key] at hp hq
    simp only [Prod.mk.injEq] at eq ⊢; obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ := eq
    have a := hp.1.1.2.trans hq.1.1.2.symm
    have b := hp.1.2.2.trans hq.1.2.2.symm
    exact ⟨⟨⟨Nat.eq_of_mul_eq_mul_right (pos _ hp.1.1.1.1.2) a,rfl⟩,rfl,rfl⟩,
      ⟨Nat.eq_of_mul_eq_mul_right (pos _ hp.1.2.1.1.2) b,rfl⟩,rfl,rfl⟩
private theorem terminal {D : Finset ℕ} {S : Finset α} {f : α → ℕ} {B : ℕ}
    (pd : ∀ d ∈ D, 0 < d) (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B) :
    (walks D S f).card ≤ D.card^2 * S.card * B := by
  let code := fun w : (ℕ × α) × (ℕ × α) => (w.1.1,w.2.1,w.1.2)
  have maps : ∀ w ∈ walks D S f, code w ∈ D ×ˢ D ×ˢ S := by
    rintro ⟨⟨d,x⟩,e,y⟩ h; simp only [walks,mem_filter,mem_product,code] at h ⊢
    exact ⟨h.1.1.1,h.1.2.1,h.1.1.2⟩
  refine (card_le_mul_card_image_of_maps_to maps B ?_).trans
    (by rw [card_product,card_product]; exact le_of_eq (by ring))
  rintro ⟨d,e,x⟩ he
  refine (card_le_card_of_injOn (fun w => w.2.2) ?_ ?_).trans (cap (d*f x/e))
  · rintro ⟨⟨a,u⟩,b,v⟩ h
    replace h := mem_filter.mp h
    simp only [walks,mem_filter,mem_product,code,Prod.mk.injEq] at h
    obtain ⟨⟨⟨_,hb,hv⟩,eq⟩,rfl,rfl,rfl⟩ := h
    exact mem_filter.mpr ⟨hv,by dsimp; rw [eq,Nat.mul_div_cancel_left _ (pd b hb)]⟩
  · rintro ⟨⟨a,u⟩,b,v⟩ h ⟨⟨a',u'⟩,b',v'⟩ h' eq
    have i := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    simp only [code,Prod.mk.injEq] at i ⊢; exact ⟨⟨i.1,i.2.2⟩,i.2.1,eq⟩
omit [DecidableEq α] in
private theorem fold_cap {S : Finset α} {f : α → ℕ} {B : ℕ}
    (pos : ∀ x ∈ S, 0 < f x) (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B)
    (z : ℕ) :
    ((S ×ˢ S).filter fun p => f p.1 * f p.2 = z).card ≤ B^2 * z.divisors.card := by
  let T := (S ×ˢ S).filter fun p => f p.1 * f p.2 = z
  have maps : ∀ p ∈ T, f p.1 ∈ z.divisors := by
    intro p hp; obtain ⟨a,e⟩ := mem_filter.mp hp
    obtain ⟨u,v⟩ := mem_product.mp a
    exact Nat.mem_divisors.mpr ⟨⟨_,e.symm⟩,e ▸ (Nat.mul_pos (pos _ u) (pos _ v)).ne'⟩
  apply card_le_mul_card_image_of_maps_to maps; intro d _
  rw [sq]; refine (card_le_card (t := (S.filter fun x => f x = d) ×ˢ
    (S.filter fun y => f y = z/d)) ?_).trans ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp; obtain ⟨c,e⟩ := mem_filter.mp a
    obtain ⟨u,v⟩ := mem_product.mp c
    exact mem_product.mpr ⟨mem_filter.mpr ⟨u,b⟩,mem_filter.mpr
      ⟨v,by rw [← b,← e,Nat.mul_div_cancel_left _ (pos _ u)]⟩⟩
  · rw [card_product]; exact Nat.mul_le_mul (cap _) (cap _)
private theorem power_walk (t : ℕ) {D : Finset ℕ} (pd : ∀ d ∈ D, 0 < d)
    {Δ : ℕ} {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ) (B L : ℕ)
    (h : ∀ x ∈ S, 0 < f x ∧ f x ≤ L)
    (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B)
    (div : ∀ z : ℕ, 0 < z → z ≤ L^(2^t) → z.divisors.card ≤ Δ) :
    (walks D S f).card^(2^t) ≤
      D.card^(2^t) * D.card * S.card^(2^t) * B^(2^t) * Δ^(2^t-1) := by
  induction t generalizing α B L with
  | zero =>
    simpa only [pow_zero,pow_one,Nat.sub_self,mul_one,sq] using terminal (D := D) (S := S) (f := f) pd cap
  | succ t ih =>
    let g := fun p : α × α => f p.1 * f p.2
    have pos : ∀ x ∈ S, 0 < f x := fun x hx => (h x hx).1
    have hg (x) (hx : x ∈ S ×ˢ S) : 0 < g x ∧ g x ≤ L^2 := by
      obtain ⟨a,b⟩ := mem_product.mp hx; rw [sq]
      exact ⟨Nat.mul_pos (pos _ a) (pos _ b),Nat.mul_le_mul (h _ a).2 (h _ b).2⟩
    have hc (z) : ((S ×ˢ S).filter fun p => g p = z).card ≤ B^2*Δ := by
      rcases ((S ×ˢ S).filter fun p => g p = z).eq_empty_or_nonempty with emp | ne
      · rw [emp,card_empty]; exact Nat.zero_le _
      obtain ⟨x,hx⟩ := ne; obtain ⟨a,rfl⟩ := mem_filter.mp hx
      apply (fold_cap pos cap _).trans; apply Nat.mul_le_mul_left
      apply div _ (hg x a).1
      exact (hg x a).2.trans (Nat.pow_le_pow_right ((pos _ (mem_product.mp a).1).trans_le
        (h _ (mem_product.mp a).1).2) (by rw [pow_succ]; have := Nat.two_pow_pos t; omega))
    have u := ih (S ×ˢ S) g (B^2*Δ) (L^2) hg hc (by
      rw [← pow_mul,← pow_succ']; exact div)
    rw [pow_succ' 2 t,pow_mul]
    refine (Nat.pow_le_pow_left (double_walk (D := D) pos) _).trans ?_
    rw [mul_pow]; refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [card_product,show 2*2^t-1 = 2^t+(2^t-1) by have := Nat.two_pow_pos t; omega,
      pow_add Δ,mul_pow (B^2),mul_pow S.card,pow_mul D.card,pow_mul S.card,pow_mul B]
    exact le_of_eq (by ring)
theorem collision_moment {D : Finset ℕ} {K Δ : ℕ} (t : ℕ)
    (pd : ∀ d ∈ D, 0 < d)
    (div : ∀ z : ℕ, 0 < z → z ≤ K^(2^t) → z.divisors.card ≤ Δ) :
    (collisions D K)^(2^t) ≤ D.card^(2^t) * D.card * K^(2^t) * Δ^(2^t-1) := by
  have u := power_walk t pd (Icc 1 K) id 1 K (fun x hx => mem_Icc.mp hx)
    (fun z => card_le_one.mpr fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) div
  rw [Nat.card_Icc, Nat.add_sub_cancel,one_pow,mul_one] at u; exact u
end
section
variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
def rel (A : Finset α) (B : Finset β) (f : α → γ) (g : β → γ) :=
  ((A ×ˢ B).filter fun p => f p.1 = g p.2).card
def norm2 (A : Finset α) (f : α → γ) := rel A A f f
theorem cross_sq (A : Finset α) (B : Finset β) (f : α → γ) (g : β → γ) :
    (rel A B f g)^2 ≤ norm2 A f * norm2 B g := by
  let Z := A.image f ∪ B.image g
  have aux {X Y : Type} [DecidableEq X] [DecidableEq Y]
      (S : Finset X) (T : Finset Y) (u : X → γ) (v : Y → γ) (h : ∀ x ∈ S, u x ∈ Z) :
      rel S T u v = ∑ z ∈ Z, (S.filter fun x => u x = z).card *
        (T.filter fun y => v y = z).card := by
    unfold rel
    rw [card_eq_sum_card_fiberwise (t := Z) (f := fun p => u p.1) ?_]
    · apply sum_congr rfl
      intro z _
      rw [← card_product]
      congr 1
      ext ⟨x,y⟩
      simp only [mem_filter,mem_product]; grind
    · intro p hp
      exact h _ (mem_product.mp (mem_filter.mp hp).1).1
  have a : ∀ x ∈ A, f x ∈ Z := fun x h => mem_union_left _ (mem_image_of_mem f h)
  have b : ∀ x ∈ B, g x ∈ Z := fun x h => mem_union_right _ (mem_image_of_mem g h)
  unfold norm2; rw [aux A B f g a,aux A A f f a,aux B B g g b]; simp_rw [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
abbrev Pt := ℕ × ℤ
def cloud (D : Finset ℕ) (L : ℕ) : Finset Pt := D ×ˢ Icc (-(L:ℤ)) (L:ℤ)
def val (p : Pt) := (p.1:ℤ)*p.2
def live (D : Finset ℕ) (L : ℕ) := (cloud D L).filter fun p => p.2 ≠ 0
def gap (p : Pt × Pt) := val p.1 - val p.2
variable {D : Finset ℕ} {L : ℕ}
theorem live_norm (D : Finset ℕ) (L : ℕ) :
    norm2 (live D L) val ≤ 4*collisions D L := by
  let code (p : Pt) := (p.1,p.2.natAbs); let sign (p : Pt) := decide (p.2 < 0)
  have good (p : Pt) (h : p ∈ live D L) : code p ∈ D ×ˢ Icc 1 L := by
    simp only [live,cloud,mem_filter,mem_product,mem_Icc] at h
    unfold code; exact mem_product.mpr ⟨h.1.1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have inj (p q : Pt) (a : sign p = sign q) (b : code p = code q) : p = q := by
    simp only [sign,decide_eq_decide] at a; simp only [code,Prod.mk.injEq] at b
    exact Prod.ext b.1 (by omega)
  refine (card_le_card_of_injOn (t := (univ : Finset Bool) ×ˢ univ ×ˢ equalProducts D L)
    (s := (live D L ×ˢ live D L).filter fun p => val p.1 = val p.2)
    (fun p => (sign p.1,sign p.2,code p.1,code p.2)) ?_ ?_).trans ?_
  · intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp; obtain ⟨a,b⟩ := mem_product.mp h
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_product.mpr ⟨good _ a,good _ b⟩,?_⟩⟩⟩
    simpa [val,stepSize,code,Int.natAbs_mul] using congrArg Int.natAbs e
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (inj _ _ e.1 e.2.2.1) (inj _ _ e.2.1 e.2.2.2)
  · simp only [card_product,card_univ,Fintype.card_bool,collisions]
    exact le_of_eq (by ring)
def slice (S : Finset Pt) (z : ℤ) := (S ×ˢ S).filter fun p => gap p = z
theorem slice_bound (D : Finset ℕ) (L : ℕ) (z : ℤ) :
    (slice (cloud D L) z).card ≤ 4*collisions D L + 2*D.card*(2*L+1) +
      (if z = 0 then D.card^2 else 0) := by
  let S := cloud D L; let T := slice S z
  let P (p : Pt × Pt) := p.1.2 ≠ 0 ∧ p.2.2 ≠ 0
  let Q (p : Pt × Pt) := p.1.2 = 0 ∧ p.2.2 = 0
  have first : (T.filter P).card ≤ 4*collisions D L := by
    let V := live D L; have c := cross_sq V V val (fun p => z+val p)
    have eq : norm2 V (fun p => z+val p) = norm2 V val := by simp [norm2,rel]
    rw [eq,← sq] at c
    refine (card_le_card ?_).trans (((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp c).trans (live_norm _ _))
    intro p hp; simp only [T,slice,P,mem_filter,mem_product] at hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hp.1.1.1,hp.2.1⟩,
      mem_filter.mpr ⟨hp.1.1.2,hp.2.2⟩⟩,sub_eq_iff_eq_add.mp (show val p.1 - val p.2 = z from hp.1.2)⟩
  let B := T.filter fun p => ¬ P p
  have both : (B.filter Q).card ≤ if z = 0 then D.card^2 else 0 := by
    split
    · rw [sq,← card_product]
      apply card_le_card_of_injOn (fun p => (p.1.1,p.2.1))
      · intro p hp
        simp only [mem_coe,B,T,slice,S,cloud,mem_product,mem_filter] at hp
        exact mem_product.mpr ⟨hp.1.1.1.1.1,hp.1.1.1.2.1⟩
      · intro p hp q hq e
        have a := (mem_filter.mp hp).2; have b := (mem_filter.mp hq).2
        simp only [Q] at a b; simp only [Prod.mk.injEq] at e
        exact Prod.ext (Prod.ext e.1 (a.1.trans b.1.symm))
          (Prod.ext e.2 (a.2.trans b.2.symm))
    · apply le_of_eq
      apply card_eq_zero.mpr
      ext p
      simp only [B,T,slice,Q,mem_filter,notMem_empty,iff_false]
      rintro ⟨⟨⟨_,e⟩,_⟩,a,b⟩; simp [gap,val,a,b] at e; grind
  have one : (B.filter fun p => ¬ Q p).card ≤ 2*D.card*(2*L+1) := by
    let code (p : Pt × Pt) := if p.1.2 = 0 then (true,p.1.1,p.2.2) else (false,p.2.1,p.1.2)
    refine (card_le_card_of_injOn (t := (univ : Finset Bool) ×ˢ D ×ˢ Icc (-(L:ℤ)) L)
      code ?_ ?_).trans ?_
    · intro p hp
      simp only [mem_coe,B,T,slice,S,cloud,mem_filter,mem_product] at hp
      unfold code
      split <;> simp only [mem_coe,mem_product,mem_univ,true_and] <;> tauto
    · rintro ⟨⟨a,i⟩,b,j⟩ hp ⟨⟨c,u⟩,d,v⟩ hq e
      simp only [mem_coe,B,T,slice,P,Q,mem_filter] at hp hq
      simp only [code] at e; simp only [gap,val] at hp hq
      split at e <;> split at e <;> simp at e
      · obtain ⟨rfl,rfl⟩ := e
        have nv : j ≠ 0 := by tauto
        have eq : (b:ℤ)*j = d*j := by have hi : i = 0 := (by assumption); have hu : u = 0 := (by assumption); rw [hi,mul_zero] at hp; rw [hu,mul_zero] at hq; omega
        have : b = d := by exact_mod_cast mul_right_cancel₀ nv eq
        grind
      · obtain ⟨rfl,rfl⟩ := e
        have hz : j = 0 ∧ v = 0 := by tauto
        have ni : i ≠ 0 := by assumption
        have eq : (a:ℤ)*i = c*i := by rw [hz.1,mul_zero,sub_zero] at hp; rw [hz.2,mul_zero,sub_zero] at hq; omega
        have : a = c := by exact_mod_cast mul_right_cancel₀ ni eq
        grind
    · rw [card_product,card_product,card_univ,Fintype.card_bool,Int.card_Icc,
        show ((L:ℤ)+1 - -L).toNat = 2*L+1 by omega,mul_assoc]
  have u := card_filter_add_card_filter_not (s := T) P
  have v := card_filter_add_card_filter_not (s := B) Q; change T.card ≤ _
  change _ + B.card = _ at u; omega
theorem cloud_fourth {k C : ℕ} (hk : 0 < k) (hc : 0 < C) (size : D.card ≤ k^3)
    (cost : collisions D (12*k) ≤ C*D.card*k) :
    let S := cloud D (12*k)
    norm2 (S ×ˢ S) gap ≤ 40000*C*D.card^3*k^3 := by
  intro S; let A := S ×ˢ S; let n := D.card; let B := 54*C*n*k
  have b (z : ℤ) : (slice S z).card ≤ B + (if z = 0 then n^2 else 0) := by
    refine (slice_bound _ _ _).trans (Nat.add_le_add_right ?_ _)
    have l : 2*(12*k)+1 ≤ 25*k := by omega
    have v : 2*n*(2*(12*k)+1) ≤ 2*n*(25*k)*C :=
      (Nat.mul_le_mul_left _ l).trans (Nat.le_mul_of_pos_right _ hc)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ cost) v).trans (by unfold B n; exact le_of_eq (by ring))
  have card : A.card ≤ (n*(25*k))^2 := by
    simp only [A,S,cloud,card_product,Int.card_Icc,← sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
  have a : norm2 A gap ≤ A.card*B + (slice S 0).card*n^2 := by
    calc
      _ = ∑ p ∈ A, (slice S (gap p)).card := by
        simp only [norm2,rel,card_filter,sum_product,slice,A]
        apply sum_congr rfl; intro p _; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro z _; split <;> split <;> grind
      _ ≤ ∑ p ∈ A, (B + if gap p = 0 then n^2 else 0) := sum_le_sum fun p _ => b _
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [slice,A]
  have zero : (slice S 0).card ≤ B+n^2 := by simpa using b 0
  have l : n^3*k ≤ n^3*k^3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have q : n^4 ≤ C*n^3*k^3 := by
    rw [pow_succ]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hc) size
  calc
    _ ≤ _ := a
    _ ≤ (n*(25*k))^2*B + (B+n^2)*n^2 := Nat.add_le_add
      (Nat.mul_le_mul_right _ card) (Nat.mul_le_mul_right _ zero)
    _ = 33750*C*n^3*k^3 + 54*C*(n^3*k) + n^4 := by unfold B; ring
    _ ≤ 33750*C*n^3*k^3 + 54*C*(n^3*k^3) + C*n^3*k^3 :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _) q
    _ ≤ _ := by unfold n; nlinarith [Nat.zero_le (C*D.card^3*k^3)]
end
section
abbrev Row := ℕ × ℕ
def mark (s : ℕ) (p : Row) := s + (p.1 - s % p.1) + p.2*p.1
def diff (p : ℕ × ℕ) := (p.1:ℤ) - p.2
def rows (D : Finset ℕ) (k : ℕ) := D ×ˢ range (3*k)
def deg (D : Finset ℕ) (k s x : ℕ) := ((rows D k).filter fun p => mark s p = x).card
def spread (s : ℕ) (p : Row × Row) := diff (mark s p.1,mark s p.2)
private def move (p q : Row) : Pt := (p.1,(p.2:ℤ)-q.2)
theorem center (D : Finset ℕ) (k s : ℕ) : let R := rows D k
    let S := cloud D (12*k)
    norm2 (R ×ˢ R) (spread s) ≤ norm2 (S ×ˢ S) gap := by
  classical
  intro R S
  let T := ((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun p => spread s p.1 = spread s p.2
  let key (p : (Row × Row) × Row × Row) := (p.1.1.1,p.1.2.1,p.2.1.1,p.2.2.1)
  have ex (z : ℕ × ℕ × ℕ × ℕ) : ∃ q, z ∈ T.image key → q ∈ T ∧ key q = z := by
    by_cases h : z ∈ T.image key
    · obtain ⟨q,a,b⟩ := mem_image.mp h
      exact ⟨q,fun _ => ⟨a,b⟩⟩
    · exact ⟨default,fun e => False.elim (h e)⟩
  choose base hb using ex
  let shift (p q : (Row × Row) × Row × Row) :=
    ((move p.1.1 q.1.1,move p.1.2 q.1.2),(move p.2.1 q.2.1,move p.2.2 q.2.2))
  have valid (p q : Row) (a : p ∈ R) (b : q ∈ R) : move p q ∈ S := by
    simp only [R,rows,mem_product,mem_range] at a b
    simp only [S,cloud,mem_product,mem_Icc,move]; exact ⟨a.1,by omega,by omega⟩
  have eq (p q : Row) (e : q.1 = p.1) :
      val (move p q) = (mark s p:ℤ) - mark s q := by
    simp only [val,move,mark,e,Nat.cast_add,Nat.cast_mul]; ring
  unfold norm2 rel
  apply card_le_card_of_injOn (fun p => shift p (base (key p)))
  · intro p hp
    let q := base (key p)
    obtain ⟨hq,e⟩ := hb _ (mem_image_of_mem key (show p ∈ T from hp))
    change q ∈ T at hq; change key q = key p at e
    simp only [key,Prod.mk.injEq] at e
    simp only [mem_coe,T,mem_filter,mem_product] at hp hq; change shift p q ∈ _
    simp only [mem_coe,shift,mem_filter,mem_product]
    refine ⟨⟨⟨valid _ _ hp.1.1.1 hq.1.1.1,valid _ _ hp.1.1.2 hq.1.1.2⟩,
      valid _ _ hp.1.2.1 hq.1.2.1,valid _ _ hp.1.2.2 hq.1.2.2⟩,?_⟩
    unfold gap; dsimp only
    rw [eq _ _ e.1,eq _ _ e.2.1,eq _ _ e.2.2.1,eq _ _ e.2.2.2]
    simp only [spread,diff] at hp hq; omega
  · intro p _ q _ h
    have same : key p = key q := by
      simp only [key,shift,move,Prod.mk.injEq] at h ⊢
      exact ⟨h.1.1.1,h.1.2.1,h.2.1.1,h.2.2.1⟩
    dsimp only at h; rw [same] at h
    simp only [shift,move,Prod.mk.injEq,sub_left_inj,Nat.cast_inj] at h
    exact Prod.ext (Prod.ext (Prod.ext h.1.1.1 h.1.1.2) (Prod.ext h.1.2.1 h.1.2.2))
      (Prod.ext (Prod.ext h.2.1.1 h.2.1.2) (Prod.ext h.2.2.1 h.2.2.2))
theorem lift_fourth {D U : Finset ℕ} {k s H : ℕ} (pop : ∀ x ∈ U, H ≤ deg D k s x) :
    norm2 (U ×ˢ U) diff * H^4 ≤ norm2 (rows D k ×ˢ rows D k) (spread s) := by
  let R := rows D k
  let T := ((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun p => spread s p.1 = spread s p.2
  let A := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun p => diff p.1 = diff p.2
  let f (p : (Row × Row) × Row × Row) := ((mark s p.1.1,mark s p.1.2),(mark s p.2.1,mark s p.2.2))
  let F (x : ℕ) := R.filter fun p => mark s p = x; change A.card * H^4 ≤ T.card
  refine le_trans ?_ (card_filter_le T (fun p => f p ∈ A))
  rw [card_eq_sum_card_fiberwise (s := T.filter fun p => f p ∈ A) (t := A)
    (f := f) (fun _ h => (mem_filter.mp h).2),← smul_eq_mul,← sum_const]
  apply sum_le_sum; rintro ⟨⟨x,y⟩,w,z⟩ h; have hh := h
  simp only [A,mem_filter,mem_product] at h
  refine le_trans (b := ((F x ×ˢ F y) ×ˢ (F w ×ˢ F z)).card) ?_ (card_le_card ?_)
  · rw [card_product,card_product,card_product,show H^4 = H*H*(H*H) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (pop _ h.1.1.1) (pop _ h.1.1.2))
      (Nat.mul_le_mul (pop _ h.1.2.1) (pop _ h.1.2.2))
  · intro p hp
    simp only [F,mem_product,mem_filter] at hp
    have he : f p = ((x,y),w,z) := by simp only [f,hp.1.1.2,hp.1.2.2,hp.2.1.2,hp.2.2.2]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hp.1.1.1,hp.1.2.1⟩,mem_product.mpr ⟨hp.2.1.1,hp.2.2.1⟩⟩,?_⟩,
      he.symm ▸ hh⟩,he⟩
    simpa only [spread,hp.1.1.2,hp.1.2.2,hp.2.1.2,hp.2.2.2] using h.2
end
section
variable {D U : Finset ℕ} {s k M C H : ℕ}
theorem off_fourth (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) :
    (offSet D U).card^2 ≤ norm2 (U ×ˢ U) diff * (4*collisions D (12*k)) := by
  let f (p : Row) := 2 * diff p
  have eq : norm2 (U ×ˢ U) f = norm2 (U ×ˢ U) diff := by
    simp [norm2,rel,f]
  have h := cross_sq (U ×ˢ U) (live D (12*k)) f val; rw [eq] at h
  refine le_trans (Nat.pow_le_pow_left ?_ 2) (h.trans (Nat.mul_le_mul_left _ (live_norm _ _)))
  unfold rel
  apply card_le_card_of_injOn (fun p => ((p.1,p.2.1),(p.2.2,f (p.1,p.2.1)/(p.2.2:ℤ))))
  · rintro ⟨x,y,d⟩ hp
    obtain ⟨a,ne,m⟩ := mem_filter.mp hp; obtain ⟨hx,b⟩ := mem_product.mp a
    obtain ⟨hy,hd⟩ := mem_product.mp b; have l := mem_Icc.mp (win hx)
    have r := mem_Icc.mp (win hy); change x ≠ y at ne
    change s+1 ≤ y ∧ y ≤ s+3*k*M at r; change s+1 ≤ x ∧ x ≤ s+3*k*M at l
    obtain ⟨bd,_⟩ := band d hd; have dv : (d:ℤ) ∣ f (x,y) := by
      have hh := Nat.modEq_iff_dvd.mp m.symm
      convert hh using 1
      simp [f,diff]; ring
    let q := f (x,y)/(d:ℤ)
    have e : (d:ℤ)*q = f (x,y) := Int.mul_ediv_cancel' dv
    have v : 2*(3*k*M) ≤ d*(12*k) := by
      calc
        _ ≤ 2*(3*k*(2*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bd.le)
        _ = _ := by ring
    have pd : (0:ℤ) < d := by omega
    have lo : -((12*k:ℕ):ℤ) ≤ q := by
      apply le_of_mul_le_mul_left _ pd; rw [e,mul_neg,← Nat.cast_mul]
      unfold f diff; dsimp only; omega
    have hi : q ≤ ((12*k:ℕ):ℤ) := by
      apply le_of_mul_le_mul_left _ pd; rw [e,← Nat.cast_mul]
      simp only [f,diff]; omega
    have nz : q ≠ 0 := by
      intro hq; rw [hq,mul_zero] at e; simp only [f,diff] at e; omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_filter.mpr
      ⟨mem_product.mpr ⟨hd,mem_Icc.mpr ⟨lo,hi⟩⟩,nz⟩⟩,e.symm⟩
  · rintro ⟨x,y,d⟩ _ ⟨a,b,c⟩ _ e
    simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1.1,e.1.2,e.2.1⟩
theorem aggregate (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) (small : U.card ≤ D.card)
    (hk : 0 < k) (hc : 0 < C) (scale : k ≤ 4*C*H)
    (size : D.card ≤ k^3) (cost : collisions D (12*k) ≤ C*D.card*k)
    (pop : ∀ x ∈ U, H ≤ deg D k s x) :
    energy D U ≤ 6401*C^3*D.card^2 := by
  let n := D.card
  have upper := (lift_fourth pop).trans ((center D k s).trans (cloud_fourth hk hc size cost))
  have h : (offSet D U).card ≤ 6400*C^3*n^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H^4 by have : 0 < H := Nat.pos_of_mul_pos_left (hk.trans_le scale); positivity)
    calc
      _ ≤ (norm2 (U ×ˢ U) diff * (4*collisions D (12*k))) * H^4 :=
        Nat.mul_le_mul_right _ (off_fourth band win)
      _ = (norm2 (U ×ˢ U) diff * H^4) * (4*collisions D (12*k)) := by ring
      _ ≤ (40000*C*n^3*k^3)*(4*(C*n*k)) := Nat.mul_le_mul upper (Nat.mul_le_mul_left _ cost)
      _ = 160000*C^2*n^4*k^4 := by ring
      _ ≤ 160000*C^2*n^4*(4*C*H)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
      _ = _ := by ring
  rw [split_energy]; have l : U.card*D.card ≤ C^3*n^2 := by
    rw [sq n]
    exact (Nat.mul_le_mul_right _ small).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact (Nat.add_le_add l h).trans (by unfold n; exact le_of_eq (by ring))
end
section
namespace Pruned
private abbrev Mark := (ℕ × ℕ) × ℕ
private def point (s : ℕ) (m : Mark) := s + (m.1.1 - s % m.1.1) + m.2 * m.1.1
private theorem hit {s k M d i : ℕ} (hd : 0 < d) (le : d ≤ M) (hi : i < k) (t : ℕ) :
    s < point s ((d,t),i) ∧ point s ((d,t),i) ≤ s+k*M ∧ d ∣ point s ((d,t),i) := by
  have rem := Nat.mod_lt s hd; have b := Nat.mul_le_mul hi le
  rw [Nat.succ_mul] at b; simp only [point]
  refine ⟨by omega,by omega,⟨s/d+1+i,?_⟩⟩
  · have := Nat.mod_add_div s d
    rw [mul_add,mul_add,mul_one,mul_comm d i]; omega
private def encode (s : ℕ) (p : Mark × Mark) : ℕ × ℕ × ℕ :=
  let u := point s p.1; let z := stepSize p.2.1
  (p.1.1.1, u+z, u+2*z)
private def endpt (s r : ℕ) (m : Mark) := point s m + r * stepSize m.1
private def good (P : Finset Row) (k s : ℕ) (U : Finset ℕ) :=
  (P ×ˢ range k).filter fun m => endpt s 1 m ∈ U ∧ endpt s 2 m ∈ U
private def paths (P : Finset Row) (k s : ℕ) (U : Finset ℕ) :=
  let G := good P k s U
  (G ×ˢ G).filter fun p => point s p.1 = point s p.2
variable {D U : Finset ℕ} {P : Finset Row} {M k s B : ℕ}
private theorem path_bound (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (sub : P ⊆ D ×ˢ Icc 1 k) (cap : ∀ z, loadAt P z ≤ B) :
    (paths P k s U).card ≤ (k*B) * (triples D U).card := by
  have info (p : Mark × Mark) (hp : p ∈ paths P k s U) :
      ((p.1.1 ∈ P ∧ p.1.2 < k) ∧ (p.2.1 ∈ P ∧ p.2.2 < k)) ∧
      point s p.1 = point s p.2 := by
    simp only [paths,good,mem_filter,mem_product,mem_range] at hp
    exact ⟨⟨hp.1.1.1,hp.1.2.1⟩,hp.2⟩
  have bounds (m : Mark) (hm : m.1 ∈ P ∧ m.2 < k) :
      m.1.1 ∈ D ∧ s < point s m ∧ point s m ≤ s+k*M ∧ m.1.1 ∣ point s m := by
    have a := (mem_product.mp (sub hm.1)).1
    exact ⟨a, hit (hd _ a).1 (hd _ a).2 hm.2 m.1.2⟩
  have maps : ∀ p ∈ paths P k s U, encode s p ∈ triples D U := by
    intro p hp; obtain ⟨⟨ha,_⟩,eq⟩ := info p hp
    obtain ⟨da,_,_,div⟩ := bounds p.1 ha
    have ends := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨da,mem_product.mpr
      ⟨by simpa only [encode,endpt,one_mul,eq] using ends.1,
       by simpa only [encode,endpt,eq] using ends.2⟩⟩,?_⟩
    simp only [encode]; rw [show 2*(point s p.1 + stepSize p.2.1) =
      point s p.1 + (point s p.1 + 2*stepSize p.2.1) by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr div).add_right _ |>.trans (by rw [zero_add])
  apply card_le_mul_card_image_of_maps_to maps; rintro ⟨d,x,w⟩ _
  let F := (paths P k s U).filter fun p => encode s p = (d,x,w)
  have facts (p : Mark × Mark) (hp : p ∈ F) :
      p.1.1.1 = d ∧ p.1.1.2 ∈ Icc 1 k ∧ p.2.1 ∈ P ∧ stepSize p.2.1 = w-x ∧
      point s p.1 = 2*x-w ∧ point s p.2 = 2*x-w := by
    obtain ⟨h,e⟩ := mem_filter.mp hp; obtain ⟨⟨ha,hb⟩,eq⟩ := info p h
    simp only [encode,Prod.mk.injEq] at e
    exact ⟨e.1,(mem_product.mp (sub ha.1)).2,hb.1,by omega,by omega,by omega⟩
  have unique (m n : Mark) (hm : m.1 ∈ P) (e : m.1 = n.1)
      (u : point s m = point s n) : m = n := by
    have pos := (hd _ (mem_product.mp (sub hm)).1).1; unfold point at u
    rw [← e] at u
    exact Prod.ext e (Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel u))
  let Q := P.filter fun p => stepSize p = w-x
  refine (card_le_card_of_injOn (s := F) (t := Icc 1 k ×ˢ Q)
    (fun p => (p.1.1.2,p.2.1)) ?_ ?_).trans ?_
  · intro p hp
    obtain ⟨_,t,h,z,_⟩ := facts p hp
    exact mem_product.mpr ⟨t,mem_filter.mpr ⟨h,z⟩⟩
  · intro p hp q hq eq
    obtain ⟨a,_,b,_,u,v⟩ := facts p hp; obtain ⟨a',_,_,_,u',v'⟩ := facts q hq
    exact Prod.ext (unique p.1 q.1 (info p (mem_filter.mp hp).1).1.1.1
      (Prod.ext (a.trans a'.symm) (congrArg Prod.fst eq)) (u.trans u'.symm))
      (unique p.2 q.2 b (congrArg Prod.snd eq) (v.trans v'.symm))
  · rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (cap _)
private theorem good_sq (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (sub : P ⊆ D ×ˢ Icc 1 k) (cap : ∀ z, loadAt P z ≤ 1) :
    (good P k s U).card^2 ≤ (neighborhood D s (3*k*M)).card * (k*energy D U) := by
  let G := good P k s U
  have h := Vertical.card_sq_le_image_mul_fiberPairs G (point s)
  have hu : (G.image (point s)).card ≤ (neighborhood D s (3*k*M)).card := by
    apply card_le_card; intro z hz; obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨a,i⟩ := mem_product.mp (mem_filter.mp hm).1
    have d := (mem_product.mp (sub a)).1
    obtain ⟨lo,hi,dv⟩ := hit (s := s) (hd _ d).1 (hd _ d).2 (mem_range.mp i) m.1.2
    have le : k*M ≤ 3*k*M := Nat.mul_le_mul_right _ (by omega)
    change s < point s m at lo; change point s m ≤ s+k*M at hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans (Nat.add_le_add_left le s)⟩,_,d,dv⟩
  have b := path_bound (U := U) (s := s) hd sub cap; rw [mul_one] at b
  exact h.trans (Nat.mul_le_mul hu (b.trans (Nat.mul_le_mul_left _ (triples_le _ _))))
def rich (D : Finset ℕ) (k s M H : ℕ) :=
  (neighborhood D s (3*k*M)).filter fun x => H < deg D k s x
private theorem lost {H r : ℕ} (hr : r ≤ 2)
    (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M) (sub : P ⊆ D ×ˢ Icc 1 k) :
    ((P ×ˢ range k).filter fun m => endpt s r m ∉ rich D k s M H).card ≤
      (neighborhood D s (3*k*M)).card * (k*H) := by
  let A := (P ×ˢ range k).filter fun m => endpt s r m ∉ rich D k s M H
  let row (m : Mark) := (m.1.1,m.2 + r*m.1.2)
  have info (m : Mark) (h : m ∈ A) : row m ∈ rows D k ∧ mark s (row m) = endpt s r m ∧
      endpt s r m ∈ neighborhood D s (3*k*M) ∧ m.1.2 ∈ Icc 1 k := by
    obtain ⟨a,i⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨d,t⟩ := mem_product.mp (sub a)
    have b := Nat.mul_le_mul hr (mem_Icc.mp t).2
    have hi : (row m).2 < 3*k := by have := mem_range.mp i; unfold row; dsimp; omega
    have e : mark s (row m) = endpt s r m := by
      simp only [mark,row,endpt,point,stepSize]; ring
    obtain ⟨lo,up,dv⟩ := hit (s := s) (hd _ d).1 (hd _ d).2 hi 1; rw [← e]
    exact ⟨mem_product.mpr ⟨d,mem_range.mpr hi⟩,rfl,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨lo,up⟩,_,d,dv⟩,t⟩
  let V := (neighborhood D s (3*k*M)).filter fun x => deg D k s x ≤ H
  have maps (m) (h : m ∈ A) : endpt s r m ∈ V := by
    have u := (info m h).2.2.1
    exact mem_filter.mpr ⟨u,le_of_not_gt fun g => (mem_filter.mp h).2 (mem_filter.mpr ⟨u,g⟩)⟩
  refine (card_le_mul_card_image_of_maps_to maps (k*H) ?_).trans ?_
  · intro x hx
    refine (card_le_card_of_injOn (t := Icc 1 k ×ˢ ((rows D k).filter fun p => mark s p = x))
      (fun m => (m.1.2,row m)) ?_ ?_).trans ?_
    · intro m hm
      obtain ⟨a,b⟩ := mem_filter.mp hm; obtain ⟨u,e,_,t⟩ := info m a
      exact mem_product.mpr ⟨t,mem_filter.mpr ⟨u,e.trans b⟩⟩
    · rintro ⟨⟨a,t⟩,i⟩ _ ⟨⟨b,u⟩,j⟩ _ e
      simp only [row,Prod.mk.injEq] at e ⊢; grind
    · rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (mem_filter.mp hx).2
  · rw [mul_comm]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
private theorem reps (D : Finset ℕ) (k : ℕ) :
    ∃ P ⊆ D ×ˢ Icc 1 k, P.card = (products D k).card ∧ ∀ z, loadAt P z ≤ 1 := by
  classical
  have h (z : ℕ) : ∃ p : ℕ × ℕ, z ∈ products D k →
      p ∈ D ×ˢ Icc 1 k ∧ stepSize p = z := by
    by_cases hz : z ∈ products D k
    · obtain ⟨p,hp,e⟩ := mem_image.mp hz
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    · exact ⟨(0,0),fun h => False.elim (hz h)⟩
  choose g hg using h
  refine ⟨(products D k).image g,?_,card_image_of_injOn ?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp; exact (hg z hz).1
  · intro x hx y hy e
    exact (hg x hx).2.symm.trans ((congrArg stepSize e).trans (hg y hy).2)
  · intro z
    apply card_le_one.mpr; intro p hp q hq; obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq; obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,rfl⟩ := mem_image.mp c
    exact congrArg g ((hg x hx).2.symm.trans ((b.trans d.symm).trans (hg y hy).2))
theorem survival {C : ℕ} (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M)
    (cost : collisions D (12*k) ≤ C*D.card*k)
    (small : (neighborhood D s (3*k*M)).card < D.card) (hk : 0 < k) :
    let U := rich D k s M (k/(4*C))
    (D.card*k^2)^2 ≤ (2*C)^2 * ((neighborhood D s (3*k*M)).card * (k*energy D U)) := by
  intro U; obtain ⟨P,sub,he,cap⟩ := reps D k; let n := D.card; let H := k/(4*C)
  let V := neighborhood D s (3*k*M); let G := good P k s U
  have low : n*k ≤ P.card*C := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n*k from Nat.mul_pos (by unfold n; omega) hk)
    calc
      _ = (D.card*k)^2 := by rw [sq]
      _ ≤ _ := short_products D k
      _ ≤ _ := Nat.mul_le_mul_left _ cost
      _ = _ := by rw [he]; unfold n; ring
  let L (r : ℕ) := (P ×ˢ range k).filter fun m => endpt s r m ∉ U
  have missing : P.card*k ≤ G.card + (V.card*(k*H) + V.card*(k*H)) := by
    have sub' : P ×ˢ range k ⊆ G ∪ (L 1 ∪ L 2) := by
      intro m hm; simp only [G,good,L,mem_union,mem_filter,hm,true_and]
      tauto
    rw [← card_range k,← card_product]
    refine (card_le_card sub').trans ((card_union_le _ _).trans ?_)
    rw [card_range]; exact Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (lost (by decide) hd sub) (lost (by decide) hd sub))) _
  have keep : n*k^2 ≤ 2*C*G.card := by
    have a : n*k^2 ≤ (G.card + (V.card*(k*H) + V.card*(k*H)))*C := by
      calc
        _ = n*k*k := by ring
        _ ≤ P.card*C*k := Nat.mul_le_mul_right _ low
        _ = P.card*k*C := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ missing
    have b : 4*C*H ≤ k := Nat.mul_div_le _ _
    have e : V.card*k*(4*C*H) ≤ n*k*k := Nat.mul_le_mul (Nat.mul_le_mul_right _ small.le) b
    nlinarith only [a,e]
  refine (Nat.pow_le_pow_left keep 2).trans ?_
  rw [mul_pow]; exact Nat.mul_le_mul_left _ (good_sq hd sub cap)
end Pruned
end
section
variable {A : Finset ℕ} {M C k s : ℕ}
private theorem hall (len : ℕ) (h : ∀ D ⊆ A, D.card ≤ (neighborhood D s len).card) :
    HasDistinctMultiples A s len := by
  classical
  let start := s
  set t : {a // a ∈ A} → Finset ℕ :=
    fun a => (window start len).filter (fun x => a.1 ∣ x) with htdef
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
      intro s
      set S : Finset ℕ := s.image Subtype.val with hSdef
      have hScard : S.card = s.card :=
        Finset.card_image_of_injOn (fun x _ y _ hxy => Subtype.ext hxy)
      have hSA : S ⊆ A := by
        intro d hd; simp only [hSdef, Finset.mem_image] at hd
        obtain ⟨⟨d, hdA⟩, _, rfl⟩ := hd; exact hdA
      have hbi : s.biUnion t = neighborhood S start len := by
        ext x
        simp only [htdef, neighborhood, Finset.mem_biUnion, Finset.mem_filter,
          hSdef, Finset.mem_image]
        constructor
        · rintro ⟨⟨d, hdA⟩, hds, hxw, hdx⟩
          exact ⟨hxw, d, ⟨⟨d, hdA⟩, hds, rfl⟩, hdx⟩
        · rintro ⟨hxw, d, ⟨⟨d', hdA⟩, hds, rfl⟩, hdx⟩
          exact ⟨⟨d', hdA⟩, hds, hxw, hdx⟩
      rw [hbi, ← hScard]; exact h S hSA)
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy; simp only [hx, hy, ↓reduceDIte] at hxy
    have := hf_inj hxy; exact congrArg Subtype.val this
  · intro a ha
    have hmem := hf_mem ⟨a, ha⟩; simp only [htdef, Finset.mem_filter] at hmem
    refine ⟨?_, ?_⟩ <;> simp only [ha, ↓reduceDIte]
    · exact hmem.1
    · exact hmem.2
theorem third_band (hk : 0 < k) (hc : 0 < C)
    (band : ∀ d ∈ A, M < 2*d ∧ d ≤ M)
    (size : 25604*C^5*A.card ≤ k^3)
    (cost : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (3*k*M) := by
  apply hall; intro D sub
  by_contra! small
  let n := D.card; let V := neighborhood D s (3*k*M); let H := k/(4*C)
  let U := Pruned.rich D k s M H; have hn : 0 < n := by unfold n; omega
  have b (d) (h : d ∈ D) := band d (sub h)
  have hd (d) (h : d ∈ D) : 0 < d ∧ d ≤ M := by have := b d h; omega
  have win : U ⊆ window s (3*k*M) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have sm : U.card ≤ n := (card_filter_le _ _).trans small.le
  have scale : k ≤ 4*C*(H+1) := by
    have := Nat.mod_add_div k (4*C)
    have := Nat.mod_lt k (by positivity : 0 < 4*C); rw [mul_add,mul_one]
    unfold H; omega
  have a : 25604*C^5*n ≤ k^3 :=
    (Nat.mul_le_mul_left _ (card_le_card sub)).trans size
  have bound : n ≤ k^3 := (Nat.le_mul_of_pos_left _ (by positivity)).trans a
  have e : energy D U ≤ 6401*C^3*n^2 :=
    aggregate b win sm hk hc scale bound (cost D sub) (fun _ h => (mem_filter.mp h).2)
  have false_lt : (n*k^2)^2 < (n*k^2)^2 := by
    calc
      _ ≤ (2*C)^2 * (V.card * (k*energy D U)) := Pruned.survival hd (cost D sub) small hk
      _ ≤ (2*C)^2 * (V.card * (k*(6401*C^3*n^2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e))
      _ < (2*C)^2 * (n * (k*(6401*C^3*n^2))) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right small (by positivity)) (by positivity)
      _ = 25604*C^5*n * (n^2*k) := by ring
      _ ≤ k^3 * (n^2*k) := Nat.mul_le_mul_right _ a
      _ = _ := by ring
  exact (lt_irrefl _) false_lt
private theorem join {A : Finset ℕ} {s a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (l : HasDistinctMultiples (A.filter P) s a)
    (r : HasDistinctMultiples (A.filter fun d => ¬ P d) (s+a) b) :
    HasDistinctMultiples A s (a+b) := by
  obtain ⟨f,hf,lf⟩ := l; obtain ⟨g,hg,rg⟩ := r
  simp only [window,mem_Icc,mem_filter] at lf rg
  refine ⟨fun x => if P x then f x else g x,?_,?_⟩
  · intro x hx y hy eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact hf (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
    · have := lf x ⟨hx,by assumption⟩
      have := rg y ⟨hy,by assumption⟩; omega
    · have := rg x ⟨hx,by assumption⟩
      have := lf y ⟨hy,by assumption⟩; omega
    · exact hg (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
  · intro x hx
    simp only [window,mem_Icc]
    split
    · obtain ⟨bounds,dv⟩ := lf x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩
    · obtain ⟨bounds,dv⟩ := rg x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩
theorem third_matching {A : Finset ℕ} {M C k : ℕ} (hk : 0 < k) (hc : 0 < C)
    (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M)
    (size : 25604*C^5*A.card ≤ k^3)
    (cost : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (6*k*M) := by
  induction M using Nat.strong_induction_on generalizing A s with
  | h M ih =>
    by_cases m : M = 0
    · refine ⟨id, fun _ _ _ _ h => h, ?_⟩
      intro d h; have := hd d h; omega
    let B := A.filter fun d => d ≤ M/2; let T := A.filter fun d => ¬ d ≤ M/2
    have lo : B ⊆ A := filter_subset _ _
    have hi : T ⊆ A := filter_subset _ _
    have inherit (F : Finset ℕ) (h : F ⊆ A) : 25604*C^5*F.card ≤ k^3 :=
      (Nat.mul_le_mul_left _ (card_le_card h)).trans size
    have l : HasDistinctMultiples B s (6*k*(M/2)) :=
      ih (M/2) (by omega) (fun d h => ⟨(hd d (lo h)).1, (mem_filter.mp h).2⟩)
        (inherit B lo) (fun _ h => cost _ (Subset.trans h lo)) s
    have r : HasDistinctMultiples T (s+6*k*(M/2)) (3*k*M) := by
      refine third_band hk hc ?_ (inherit T hi) ?_ _
      · intro d h
        have := (mem_filter.mp h).2; exact ⟨by omega, (hd d (hi h)).2⟩
      · intro D sub
        have u := Subset.trans sub hi; exact cost D u
    obtain ⟨f,inj,valid⟩ := join (A := A) (fun d => d ≤ M/2) l r
    refine ⟨f,inj,?_⟩; intro d h; obtain ⟨hw,dv⟩ := valid d h
    have le : 6*k*(M/2) ≤ 3*k*M := by
      rw [show 6*k*(M/2) = 3*k*(2*(M/2)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have e : 6*k*M = 2*(3*k*M) := by ring
    simp only [window,mem_Icc] at hw ⊢; exact ⟨by omega,dv⟩
end
section
private theorem bound_collisions {D : Finset ℕ} {K m Δ : ℕ} (t : ℕ)
    (pd : ∀ d ∈ D, 0 < d) (hd : D.card ≤ m^(3*2^t)) (hΔ : 0 < Δ)
    (div : ∀ z : ℕ, 0 < z → z ≤ (12*K)^(2^t) → z.divisors.card ≤ Δ) :
    collisions D (12*K) ≤ (12*m^3*Δ)*D.card*K := by
  let r := 2^t; apply (Nat.pow_le_pow_iff_left (Nat.two_pow_pos t).ne').mp
  refine (collision_moment t pd div).trans ?_
  calc
    _ ≤ D.card^r * m^(3*r) * (12*K)^r * Δ^r :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
        (Nat.pow_le_pow_right hΔ (Nat.sub_le _ _))
    _ = _ := by
      change _ = (12*m^3*Δ*D.card*K)^r; rw [pow_mul m]; simp only [mul_pow]
      ring
theorem third_scale (t : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ n m : ℕ, 0 < m → n ≤ m^(3*2^t) →
      Works n (L*m^(2^t+8)) := by
  let r := 2^t; let h := r+8; have hr : 0 < r := Nat.two_pow_pos t
  have hh : 2 ≤ h := by unfold h; omega
  have hp : 0 < h*r := Nat.mul_pos (by omega) hr
  obtain ⟨B,hb,div⟩ := divisor_power (h*r) hp; let J := 25604*(144*B)^5
  have hj : 0 < J := by unfold J; positivity
  refine ⟨6*J^2,by positivity,?_⟩; intro n m hm hn A M ha _ top lo s
  let K := J^2*m^h; let Δ := B*(12*J*m)
  have hk : 0 < K := by unfold K; positivity
  have hΔ : 0 < Δ := by unfold Δ; positivity
  have dv (z : ℕ) (hz : 0 < z) (le : z ≤ (12*K)^r) : z.divisors.card ≤ Δ := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    have aux : 12*K ≤ (12*J*m)^h := by
      unfold K; rw [← mul_assoc, mul_pow (12*J) m h, mul_pow 12 J h]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.le_self_pow (n := h) (by omega) 12) (Nat.pow_le_pow_right hj hh))
    calc
      _ ≤ B*z := div z hz
      _ ≤ B^(h*r)*((12*J*m)^h)^r := Nat.mul_le_mul
        (Nat.le_self_pow hp.ne' _) (le.trans (Nat.pow_le_pow_left aux r))
      _ = _ := by unfold Δ; rw [mul_pow B,pow_mul (12*J*m)]
  rw [mul_assoc 6]
  refine third_matching (k := K) (C := 12*m^3*Δ) hk (by positivity)
    (fun d a => ⟨by have := lo d a; omega,top d a⟩) ?_ ?_ s
  · have upper : A.card ≤ m^(3*r) := ha.le.trans hn
    have base : 25604*(144*B)^5 ≤ J := le_rfl
    calc
      _ ≤ 25604*(12*m^3*Δ)^5*m^(3*r) := Nat.mul_le_mul_left _ upper
      _ = 25604*(144*B)^5 * (J^5*(m^r)^3*m^20) := by
        unfold Δ; rw [mul_comm 3 r,pow_mul m r]; ring
      _ ≤ J * (J^5*(m^r)^3*m^20) := Nat.mul_le_mul_right _ base
      _ = J^6*(m^r)^3*m^20 := by ring
      _ ≤ J^6*(m^r)^3*m^24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by decide))
      _ = K^3 := by
        unfold K h; rw [pow_add]; ring
  · intro D sub
    have pd (d) (a : d ∈ D) : 0 < d := by have := lo d (sub a); omega
    exact bound_collisions t pd ((card_le_card sub).trans (ha.le.trans hn)) hΔ dv
private theorem longer {n a b : ℕ} (ab : a ≤ b) (ha : Works n a) : Works n b := by
  intro A M hA top bound lo s; obtain ⟨f,i,h⟩ := ha A M hA top bound lo s
  refine ⟨f,i,?_⟩; intro d hd; obtain ⟨v,dv⟩ := h d hd
  have le := Nat.mul_le_mul_right M ab; simp only [window,mem_Icc] at v ⊢
  exact ⟨by omega,dv⟩
theorem one_third (a b : ℕ) (hb : 0 < b) (cut : b < 3*a) :
    ∃ L : ℕ, 0 < L ∧ ∀ n k : ℕ, n^a ≤ k^b → Works n (L*k) := by
  let t := 8*b; let r := 2^t; let h := r+8; have hr : 0 < r := Nat.two_pow_pos t
  have hh : 0 < h := by unfold h; omega
  have slope : h*b ≤ 3*r*a := by
    have u : 8*b ≤ r := (Nat.lt_two_pow_self (n := t)).le; unfold h
    nlinarith only [u,Nat.mul_le_mul_left r (show b+1 ≤ 3*a from cut)]
  obtain ⟨L,hL,main⟩ := third_scale t; refine ⟨L*2^h,by positivity,?_⟩
  intro n k pow; rcases Nat.eq_zero_or_pos n with hn | hn
  · intro A M ha hm _ _ _
    have := card_pos.mpr (show A.Nonempty from ⟨M,hm⟩); omega
  have hk : 0 < k := by
    by_contra! e
    rw [show k = 0 by omega,zero_pow hb.ne'] at pow
    exact (Nat.not_le_of_gt (pow_pos hn a)) pow
  have v : ∃ m : ℕ, n ≤ m^(3*r) := ⟨n,Nat.le_self_pow (by positivity) n⟩
  let m := Nat.find v; have bound : n ≤ m^(3*r) := Nat.find_spec v
  have hm : 0 < m := by
    by_contra! e
    rw [show m = 0 by omega,zero_pow (by positivity : 3*r ≠ 0)] at bound
    omega
  have small : m^h ≤ 2^h*k := by
    by_cases one : m = 1
    · rw [one,one_pow]; exact Nat.mul_pos (by positivity) hk
    have prev : (m-1)^(3*r) < n :=
      lt_of_not_ge (Nat.find_min v (show m-1 < m by omega))
    have q : (m-1)^h ≤ k := by
      apply (Nat.pow_le_pow_iff_left hb.ne').mp; rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by omega : 0 < m-1) slope).trans
        (by rw [pow_mul]; exact (Nat.pow_le_pow_left prev.le a).trans pow)
    calc
      _ ≤ (2*(m-1))^h := Nat.pow_le_pow_left (by omega) h
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ q
  apply longer _ (main n m hm bound); rw [mul_assoc L]
  exact Nat.mul_le_mul_left L small
end
end Erdos709
