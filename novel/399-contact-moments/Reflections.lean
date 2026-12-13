module

public import Padding

@[expose] public section

/-! A lower-side test for the simultaneous matching strategy.  One
common graph of partners and one common family of masks. -/
set_option autoImplicit false
namespace Contact399.Linear
open Finset
open ProofAtlas500.Trifference (supp)
open scoped Classical
variable {n t : ℕ} {B H : Finset (W n)} {x y q : W n}

def link (B H : Finset (W n)) (x : W n) :=
  B.filter fun y => y ≠ x ∧ y-x ∈ H

noncomputable def lit (B H : Finset (W n)) (q : W n) :=
  B.filter fun x => ∃ y ∈ link B H x, q ∈ partners x y

theorem link_middle (band : Band (Middle n) H) (e : y ∈ link B H x) :
    y ≠ x ∧ Middle n (agreements x y).card := by
  obtain ⟨_,ne,m⟩ := mem_filter.mp e
  have d := band _ m (sub_ne_zero.mpr ne)
  rw [zeros_sub,show agreements y x = agreements x y by ext; simp [agreements,eq_comm]] at d
  exact ⟨ne,d⟩

theorem link_size (s : Space B) (h : Space H) (sub : H ⊆ B) (mx : x ∈ B) :
    (link B H x).card + 1 = H.card := by
  have eq : link B H x = (H.erase 0).image fun g => g+x := by
    ext y
    constructor
    · intro m
      obtain ⟨_,ne,u⟩ := mem_filter.mp m
      exact mem_image.mpr ⟨y-x,mem_erase.mpr ⟨sub_ne_zero.mpr ne,u⟩,sub_add_cancel _ _⟩
    intro m
    obtain ⟨g,mg,rfl⟩ := mem_image.mp m
    obtain ⟨ng,gh⟩ := mem_erase.mp mg
    exact mem_filter.mpr ⟨s.add (sub gh) mx,by simpa,by simpa using gh⟩
  rw [eq,card_image_of_injective _ (f := fun g => g+x) (fun _ _ e => add_right_cancel e),
    card_erase_add_one h.zero]

def kernelAt (H : Finset (W n)) (I : Finset (Fin n)) :=
  H.filter fun g => ∀ i ∈ I, g i = 0

theorem kernel_size (h : Space H) (I : Finset (Fin n)) :
    H.card ≤ 3^I.card * (kernelAt H I).card := by
  let f := fun g : W n => fun i : ↥I => g i.val
  have bd (p : ↥I → Fin 3) : (H.filter fun g => f g = p).card ≤ (kernelAt H I).card := by
    by_cases e : ∃ a ∈ H, f a = p
    · obtain ⟨a,ma,rfl⟩ := e
      apply card_le_card_of_injOn (fun g => g-a)
      · intro g mg
        obtain ⟨m,eq⟩ := mem_filter.mp mg
        exact mem_filter.mpr ⟨h.sub m ma,fun i mi => sub_eq_zero.mpr (congrFun eq ⟨i,mi⟩)⟩
      exact fun _ _ _ _ eq => sub_left_inj.mp eq
    have z : H.filter (fun g => f g = p) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun g mg => e ⟨g,mem_filter.mp mg⟩
    simp [z]
  have b := sum_le_sum (s := univ) fun p _ => bd p
  rw [sum_card_fiberwise_eq_card_filter] at b
  simpa [Fintype.card_fun] using b

/-- Every direction in the kernel supplies a matched endpoint.
The other endpoint is its reflection about the center c. -/
theorem reflection (s : Space B) (_h : Space H) (sub : H ⊆ B)
    {c : W n} (mc : c ∈ B) {I : Finset (Fin n)} (fixed : ∀ i ∉ I, q i = c i)
    {g : W n} (m : g ∈ (kernelAt H I).erase 0) :
    c+g ∈ lit B H q ∧ c-g ∈ link B H (c+g) ∧ q ∈ partners (c+g) (c-g) := by
  obtain ⟨ne,mg⟩ := mem_erase.mp m
  obtain ⟨gh,zero⟩ := mem_filter.mp mg
  have e : (c-g)-(c+g) = g := by
    funext i
    exact (show ∀ a b : Fin 3, (a-b)-(a+b) = b by decide) _ _
  have diff : c-g ≠ c+g := fun eq => ne (e.symm.trans (sub_eq_zero.mpr eq))
  have l : c-g ∈ link B H (c+g) := mem_filter.mpr ⟨s.sub mc (sub gh),diff,by rwa [e]⟩
  have p : q ∈ partners (c+g) (c-g) := by
    apply compatible.mpr
    intro i
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases k : i ∈ I
    · simp [zero i k]
    rw [fixed i k]
    exact (show ∀ a b : Fin 3, (a = a+b ↔ a = a-b) by decide) _ _
  exact ⟨mem_filter.mpr ⟨s.add mc (sub gh),_,l,p⟩,l,p⟩

theorem reflect_count (s : Space B) (h : Space H) (sub : H ⊆ B)
    {c : W n} (mc : c ∈ B) {I : Finset (Fin n)} (fixed : ∀ i ∉ I, q i = c i) :
    H.card ≤ 3^I.card * ((lit B H q).card + 1) := by
  have sz : ((kernelAt H I).erase 0).card ≤ (lit B H q).card :=
    card_le_card_of_injOn (fun g => c+g) (fun _ m => (reflection s h sub mc fixed m).1)
      (fun _ _ _ _ e => add_left_cancel e)
  have zero : (0 : W n) ∈ kernelAt H I := mem_filter.mpr ⟨h.zero,fun _ _ => rfl⟩
  apply (kernel_size h I).trans
  apply Nat.mul_le_mul_left
  rw [← card_erase_add_one zero]
  exact Nat.add_le_add_right sz _

def center (x y : W n) : W n := -(x+y)

theorem center_unique {u v : W n} (e : center x y = center u v) (a : x = u) : y = v := by
  subst u
  exact add_left_cancel (neg_injective e)

theorem center_pin (mx : x ∈ B) (s : Space B) (h : Space H) (sub : H ⊆ B)
    (l : y ∈ link B H x) {I : Finset (Fin n)} (inc : I ⊆ agreements x y)
    (z : W n) : ∃ q ∈ partners x y, Agree I q z ∧
      (∀ i ∉ I, q i = center x y i) ∧ H.card ≤ 3^I.card * ((lit B H q).card+1) := by
  let q : W n := fun i => if i ∈ I then z i else center x y i
  have same (i) (hi : i ∉ I) : q i = center x y i := ite_eq_right hi
  refine ⟨q,compatible.mpr ?_,fun i hi => ite_eq_left hi,same,
    reflect_count s h sub (s.neg (s.add mx (mem_filter.mp l).1)) same⟩
  intro i
  by_cases k : i ∈ I
  · rw [(mem_filter.mp (inc k)).2]
  rw [same i k]
  exact (show ∀ a b : Fin 3, (-(a+b) = a ↔ -(a+b) = b) by decide) _ _

/-- No pair, including a pair outside the distinguished subspace, can
recur at two different codeword masks of a linear trifferent code. -/
theorem unique_mask (s : Space B) (hc : Trifferent B) (mx : x ∈ B) (my : y ∈ B)
    (ne : x ≠ y) {r : W n} (mq : q ∈ B) (mr : r ∈ B)
    (eq : q ∈ partners x y) (er : r ∈ partners x y) : q = r := by
  have dis (i : Fin n) : (x-y) i = 0 ∨ (q-r) i = 0 := by
    simp only [Pi.sub_apply,sub_eq_zero]
    have := compatible.mp eq i
    have := compatible.mp er i
    omega
  by_contra qr
  have d : x-y ≠ q-r := by
    intro e
    apply sub_ne_zero.mpr ne
    funext i
    rcases dis i with a|b
    · exact a
    exact (congrFun e i).trans b
  obtain ⟨i,hit⟩ := hc 0 s.zero (x-y) (s.sub mx my) (q-r) (s.sub mq mr)
    (sub_ne_zero.mpr ne).symm (sub_ne_zero.mpr qr).symm d
  exact (dis i).elim hit.1.symm hit.2.1.symm

theorem is_matched (s : Space H) (mx : x ∈ lit B H q) :
    ∃ y ∈ lit B H q, y ∈ link B H x ∧ q ∈ partners x y := by
  obtain ⟨m,y,l,e⟩ := mem_filter.mp mx
  obtain ⟨my,ne,hs⟩ := mem_filter.mp l
  refine ⟨y,mem_filter.mpr ⟨my,x,mem_filter.mpr ⟨m,ne.symm,?_⟩,?_⟩,l,e⟩
  · simpa using s.neg hs
  · rwa [partner_symm]

end Contact399.Linear
