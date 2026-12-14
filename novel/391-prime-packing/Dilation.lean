import Transfer

namespace PrimePatterns.Selection
open Finset

def Costs (H W : Finset ℕ) (p q : ℕ) : Prop :=
  ∀ B ⊆ W, ¬ Contains B H → p*W.card < q*(W \ B).card

def dilate (d : ℕ) (H : Finset ℕ) := H.image (d * ·)

/-- It suffices to preserve occurrences in the forward direction.
Extra occurrences in the image can only increase deletion cost. -/
theorem carry_on {H G W : Finset ℕ} {p q : ℕ} (hw : Costs H W p q)
    (f : ℕ → ℕ) (hi : Set.InjOn f ↑W)
    (hm : ∀ B ⊆ W, Contains B H → Contains (B.image f) G) :
    Costs G (W.image f) p q := by
  intro C hc hn
  let B := W.filter fun x => f x ∈ C
  have hb : B ⊆ W := filter_subset _ _
  have he : B.image f = C := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hc h)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  have hno : ¬ Contains B H := fun h => hn (he ▸ hm B hb h)
  have hsize : C.card = B.card := by rw [← he,card_image_of_injOn (hi.mono hb)]
  have h := hw B hb hno
  rw [card_sdiff_of_subset hb] at h
  rwa [card_sdiff_of_subset hc,card_image_of_injOn hi,hsize]

theorem carry {H G W : Finset ℕ} {p q : ℕ} (hw : Costs H W p q)
    (f : ℕ → ℕ) (hi : Set.InjOn f ↑W)
    (hm : ∀ B, Contains B H → Contains (B.image f) G) :
    Costs G (W.image f) p q := by
  exact carry_on hw f hi (fun B _ => hm B)

theorem make_admissible {H W : Finset ℕ} {p q : ℕ} (hw : Costs H W p q)
    {d : ℕ} (hd : 0 < d) (hdv : ∀ l ≤ W.card, Nat.Prime l → l ∣ d) :
    Witness (dilate d H) p q := by
  have hi : Function.Injective (d * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  refine ⟨W.image (d * ·),?_,carry hw _ hi.injOn ?_⟩
  · intro l hl
    by_cases h : l ≤ W.card
    · refine ⟨1,hl.one_lt,?_⟩
      intro a ham
      obtain ⟨u,_,rfl⟩ := mem_image.mp ham
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (hdv l h hl) u)]
      decide
    · apply large_prime
      rw [card_image_of_injective _ hi]
      omega
  rintro B ⟨z,hz⟩
  refine ⟨d*z,?_⟩
  intro a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨z+u,hz u hu,Nat.mul_add _ _ _⟩

/-- Spread the residue classes into separate strips, then compress
each strip by d. -/
theorem remove_scale_size {H W : Finset ℕ} {p q d : ℕ} (hd : 0 < d)
    (hw : Costs (dilate d H) W p q) : ∃ A, A.card = W.card ∧ Costs H A p q := by
  let R := W.sup id + 1
  let f := fun a : ℕ => a/d + R*(a%d)
  have bound (a : ℕ) (h : a ∈ W) : a/d < R :=
    Nat.lt_succ_of_le ((Nat.div_le_self a d).trans (le_sup (f := id) h))
  have hi : Set.InjOn f ↑W := by
    intro a ha b hb he
    have eq := congrArg (fun x => x%R) he
    change (a/d + R*(a%d))%R = (b/d + R*(b%d))%R at eq
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (bound a ha),Nat.mod_eq_of_lt (bound b hb)] at eq
    change a/d + R*(a%d) = b/d + R*(b%d) at he
    rw [eq] at he
    have er := Nat.eq_of_mul_eq_mul_left (show 0 < R from Nat.succ_pos _)
      (Nat.add_left_cancel he)
    calc
      a = a%d + d*(a/d) := (Nat.mod_add_div a d).symm
      _ = b%d + d*(b/d) := by rw [er,eq]
      _ = b := Nat.mod_add_div b d
  refine ⟨W.image f,card_image_of_injOn hi,carry hw f hi ?_⟩
  rintro B ⟨z,hz⟩
  refine ⟨f z,?_⟩
  intro a ha
  refine mem_image.mpr ⟨z+d*a,hz _ (mem_image.mpr ⟨a,ha,rfl⟩),?_⟩
  unfold f
  rw [Nat.add_mul_div_left _ _ hd,Nat.add_mul_mod_self_left]
  ac_rfl

theorem remove_scale {H W : Finset ℕ} {p q d : ℕ} (hd : 0 < d)
    (hw : Costs (dilate d H) W p q) : ∃ A, Costs H A p q := by
  obtain ⟨A,_,h⟩ := remove_scale_size hd hw
  exact ⟨A,h⟩

theorem dilation_iff {H : Finset ℕ} (h0 : 0 ∈ H) {a : ℕ} (ha : a ∈ H)
    (ha0 : 0 < a) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    (∃ d : ℕ, 0 < d ∧ Achievable (dilate d H) p q e) ↔ ∃ W, Costs H W p q := by
  constructor
  · rintro ⟨d,hd,h⟩
    have hz : 0 ∈ dilate d H := mem_image.mpr ⟨0,h0,Nat.mul_zero _⟩
    have hm : d*a ∈ dilate d H := mem_image.mpr ⟨a,ha,rfl⟩
    obtain ⟨W,_,hw⟩ := extract_witness hz hm (Nat.mul_pos hd ha0) hp h
    exact remove_scale (H := H) (W := W) hd hw
  rintro ⟨W,hw⟩
  have hd := Nat.factorial_pos W.card
  exact ⟨_,hd,amplify_witness hq
    (make_admissible hw hd (fun _ h hl => Nat.dvd_factorial hl.pos h)) e growth⟩

end PrimePatterns.Selection
