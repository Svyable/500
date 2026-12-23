module
public import Gcd709
public import Divisor709
@[expose] public section
namespace Erdos709
open Finset

variable {α : Type} [DecidableEq α]
def walks (D : Finset ℕ) (S : Finset α) (f : α → ℕ) :=
  ((D ×ˢ S) ×ˢ (D ×ˢ S)).filter fun w => w.1.1*f w.1.2 = w.2.1*f w.2.2

private theorem double_walk {D : Finset ℕ} {S : Finset α} {f : α → ℕ}
    (pos : ∀ x ∈ S, 0 < f x) :
    (walks D S f).card^2 ≤ D.card *
      (walks D (S ×ˢ S) (fun x => f x.1 * f x.2)).card := by
  let W := walks D S f
  let key := fun w : (ℕ × α) × (ℕ × α) => w.1.1
  have h := Vertical.card_sq_le_image_mul_fiberPairs W key
  have sub : W.image key ⊆ D := by
    intro d hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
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
    rw [← mul_assoc,← p,← mul_assoc e,← q]
    ring
  · rintro ⟨⟨⟨m,x⟩,d,y⟩,⟨n,u⟩,e,v⟩ hp ⟨⟨⟨m',x'⟩,d',y'⟩,⟨n',u'⟩,e',v'⟩ hq eq
    simp only [mem_coe,mem_filter,mem_product,W,walks,key] at hp hq
    simp only [Prod.mk.injEq] at eq ⊢
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ := eq
    have a := hp.1.1.2.trans hq.1.1.2.symm
    have b := hp.1.2.2.trans hq.1.2.2.symm
    exact ⟨⟨⟨Nat.eq_of_mul_eq_mul_right (pos _ hp.1.1.1.1.2) a,rfl⟩,rfl,rfl⟩,
      ⟨Nat.eq_of_mul_eq_mul_right (pos _ hp.1.2.1.1.2) b,rfl⟩,rfl,rfl⟩

private theorem terminal {D : Finset ℕ} {S : Finset α} {f : α → ℕ} {B : ℕ}
    (pd : ∀ d ∈ D, 0 < d) (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B) :
    (walks D S f).card ≤ D.card^2 * S.card * B := by
  let code := fun w : (ℕ × α) × (ℕ × α) => (w.1.1,w.2.1,w.1.2)
  have maps : ∀ w ∈ walks D S f, code w ∈ D ×ˢ D ×ˢ S := by
    rintro ⟨⟨d,x⟩,e,y⟩ h
    simp only [walks,mem_filter,mem_product,code] at h ⊢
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
    simp only [code,Prod.mk.injEq] at i ⊢
    exact ⟨⟨i.1,i.2.2⟩,i.2.1,eq⟩

omit [DecidableEq α] in
private theorem fold_cap {S : Finset α} {f : α → ℕ} {B : ℕ}
    (pos : ∀ x ∈ S, 0 < f x) (cap : ∀ z, (S.filter fun x => f x = z).card ≤ B)
    (z : ℕ) :
    ((S ×ˢ S).filter fun p => f p.1 * f p.2 = z).card ≤ B^2 * z.divisors.card := by
  let T := (S ×ˢ S).filter fun p => f p.1 * f p.2 = z
  have maps : ∀ p ∈ T, f p.1 ∈ z.divisors := by
    intro p hp
    obtain ⟨a,e⟩ := mem_filter.mp hp
    obtain ⟨u,v⟩ := mem_product.mp a
    exact Nat.mem_divisors.mpr ⟨⟨_,e.symm⟩,e ▸ (Nat.mul_pos (pos _ u) (pos _ v)).ne'⟩
  apply card_le_mul_card_image_of_maps_to maps
  intro d _
  rw [sq]
  refine (card_le_card (t := (S.filter fun x => f x = d) ×ˢ
    (S.filter fun y => f y = z/d)) ?_).trans ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,e⟩ := mem_filter.mp a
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
      obtain ⟨a,b⟩ := mem_product.mp hx
      rw [sq]
      exact ⟨Nat.mul_pos (pos _ a) (pos _ b),Nat.mul_le_mul (h _ a).2 (h _ b).2⟩
    have hc (z) : ((S ×ˢ S).filter fun p => g p = z).card ≤ B^2*Δ := by
      rcases ((S ×ˢ S).filter fun p => g p = z).eq_empty_or_nonempty with emp | ne
      · rw [emp,card_empty]; exact Nat.zero_le _
      obtain ⟨x,hx⟩ := ne
      obtain ⟨a,rfl⟩ := mem_filter.mp hx
      apply (fold_cap pos cap _).trans
      apply Nat.mul_le_mul_left
      apply div _ (hg x a).1
      exact (hg x a).2.trans (Nat.pow_le_pow_right ((pos _ (mem_product.mp a).1).trans_le
        (h _ (mem_product.mp a).1).2) (by rw [pow_succ]; have := Nat.two_pow_pos t; omega))
    have u := ih (S ×ˢ S) g (B^2*Δ) (L^2) hg hc (by
      rw [← pow_mul,← pow_succ']; exact div)
    rw [pow_succ' 2 t,pow_mul]
    refine (Nat.pow_le_pow_left (double_walk (D := D) pos) _).trans ?_
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [card_product,show 2*2^t-1 = 2^t+(2^t-1) by have := Nat.two_pow_pos t; omega,
      pow_add Δ,mul_pow (B^2),mul_pow S.card,pow_mul D.card,pow_mul S.card,pow_mul B]
    exact le_of_eq (by ring)

theorem collision_moment {D : Finset ℕ} {K Δ : ℕ} (t : ℕ)
    (pd : ∀ d ∈ D, 0 < d)
    (div : ∀ z : ℕ, 0 < z → z ≤ K^(2^t) → z.divisors.card ≤ Δ) :
    (collisions D K)^(2^t) ≤ D.card^(2^t) * D.card * K^(2^t) * Δ^(2^t-1) := by
  have u := power_walk t pd (Icc 1 K) id 1 K (fun x hx => mem_Icc.mp hx)
    (fun z => card_le_one.mpr fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) div
  rw [Nat.card_Icc, Nat.add_sub_cancel,one_pow,mul_one] at u
  exact u
end Erdos709
