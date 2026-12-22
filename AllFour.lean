module
public import Realize
public import Compress

@[expose] public section


namespace Trifference.ThreeBlock.Profile
open Finset
set_option maxHeartbeats 1200000
variable {m n k : ℕ}

private theorem transport {W : Type} [Fintype W] (a : W → Fin m) (b : W → Fin n)
    (c : W → Hue) (size : Fintype.card W = k)
    (h : Separates univ a b c) (f : Faithful univ a b c) : Code m n k := by
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨a ∘ e,b ∘ e,c ∘ e,?_,?_⟩
  · intro x _ y _ z _ u v w
    exact h _ (mem_univ (e x)) _ (mem_univ (e y)) _ (mem_univ (e z))
      (mt (fun h => e.injective h) u) (mt (fun h => e.injective h) v) (mt (fun h => e.injective h) w)
  · intro x _ y _ u v w
    exact e.injective (f _ (mem_univ (e x)) _ (mem_univ (e y)) u v w)

private theorem empty_code (m n : ℕ) : Code m n 0 := by
  refine ⟨Fin.elim0,Fin.elim0,Fin.elim0,?_,?_⟩ <;> intro x <;> exact Fin.elim0 x

/-- Two central words and two monochromatic arms attain the entire
repeated-cell allowance. -/
theorem cross_code (hm : 0 < m) (hn : 0 < n) : Code m n (m+n) := by
  let r : Fin m := ⟨0,hm⟩
  let s : Fin n := ⟨0,hn⟩
  let a : Fin m ⊕ Fin n → Fin m := Sum.elim id (fun _ => r)
  let b : Fin m ⊕ Fin n → Fin n := Sum.elim (fun _ => s) id
  let c : Fin m ⊕ Fin n → Hue := Sum.elim (fun i => if i = r then 0 else 1)
    (fun j => if j = s then 2 else 3)
  apply transport a b c (by simp [Fintype.card_sum])
  · rintro (x|x) _ (y|y) _ (z|z) _ u v w
    all_goals simp [a,b,c,Apart] at *; grind
  · rintro (x|x) _ (y|y) _ u v w
    all_goals simp [a,b,c] at *; grind

private theorem attain_sup {α : Type} [Fintype α] [Nonempty α] (f : α → ℕ) :
    ∃ x, univ.sup f = f x := by
  obtain ⟨x,_,e⟩ := exists_mem_eq_sup univ univ_nonempty f
  exact ⟨x,e⟩

theorem attain_value (m n : ℕ) : Code m n (value m n) := by
  unfold value
  obtain ⟨x,e⟩ := attain_sup (score m n)
  rw [e]
  unfold score
  split
  · rename_i h; exact realize _ h
  · exact empty_code _ _

theorem rectangle (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsGreatest {k | Code m n k} (max (m+n) (value m n)) := by
  constructor
  · rcases le_total (m+n) (value m n) with h|h
    · rw [max_eq_right h]; exact attain_value m n
    · rw [max_eq_left h]; exact cross_code (by omega) (by omega)
  · rintro k ⟨a,b,c,h,f⟩
    by_cases simple : ∀ x y, a x = a y → b x = b y → x = y
    · exact (compress h f simple).trans (le_max_right _ _)
    push Not at simple
    obtain ⟨x,y,u,v,w⟩ := simple
    have cap := doubled_cell h f (by simpa using hm) (by simpa using hn)
      (mem_univ x) (mem_univ y) w u v
    simp only [card_univ,Fintype.card_fin] at cap
    exact cap.trans (le_max_left _ _)

private theorem swap_code (h : Code m n k) : Code n m k := by
  obtain ⟨a,b,c,hs,hf⟩ := h
  refine ⟨b,a,c,?_,fun i hi j hj u v w => hf i hi j hj v u w⟩
  intro i hi j hj l hl u v w
  exact (hs i hi j hj l hl u v w).elim (fun p => .inr (.inl p)) (Or.imp_right Or.inr)

private theorem line (hn : 2 ≤ n) : IsGreatest {k | Code 1 n k} (n+2) := by
  constructor
  · obtain ⟨s,h,sz⟩ := TwoBlock.exists_sharp_support (A := Fin n) (B := Hue)
      (by simpa using hn) (by decide)
    simp only [Fintype.card_fin,Hue] at sz
    apply transport (fun _ : ↥s => (0 : Fin 1)) (fun x => x.val.1) (fun x => x.val.2)
      (by rw [Fintype.card_coe,sz]; omega)
    · intro x _ y _ z _ u v w
      exact .inr (h _ x.property _ y.property _ z.property (mt Subtype.ext u)
        (mt Subtype.ext v) (mt Subtype.ext w))
    · intro x _ y _ _ u v
      exact Subtype.ext (Prod.ext u v)
  · rintro k ⟨a,b,c,h,f⟩
    let g := fun x => (b x,c x)
    have inj : Set.InjOn g ↑(univ : Finset (Fin k)) :=
      fun x hx y hy e => f x hx y hy (Subsingleton.elim _ _) (congrArg Prod.fst e)
        (congrArg Prod.snd e)
    have good : TwoBlock.DistinguishesInABlock (univ.image g) := by
      intro x hx y hy z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
      intro u v w
      exact (h i hi j hj l hl (mt (congrArg g) u) (mt (congrArg g) v)
        (mt (congrArg g) w)).resolve_left (fun p => p.1 (Subsingleton.elim _ _))
    have cap := TwoBlock.card_le_of_distinguishes _ good (by simpa using hn) (by decide)
    rw [card_image_of_injOn inj,card_univ] at cap
    simp only [Hue,Fintype.card_fin] at cap
    omega

/-- Exact four-color maximum, also for empty and singleton alphabets. -/
theorem exact_four_all (m n : ℕ) : IsGreatest {k | Code m n k} (answer m n) := by
  unfold answer
  split
  · rename_i h
    refine ⟨empty_code _ _,?_⟩
    rintro k ⟨a,b,_,_,_⟩
    by_contra bad
    have i : Fin k := ⟨0,by omega⟩
    have := (a i).isLt
    have := (b i).isLt
    omega
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    constructor
    · refine ⟨fun _ => 0,fun _ => 0,id,?_,?_⟩
      · exact fun _ _ _ _ _ _ u v w => .inr (.inr ⟨u,v,w⟩)
      · exact fun _ _ _ _ _ _ w => w
    · rintro k ⟨a,b,c,_,f⟩
      have inj : Function.Injective c := fun x y e => f x (mem_univ _) y (mem_univ _)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _) e
      simpa [Hue] using Fintype.card_le_of_injective _ inj
  split
  · rename_i h
    rcases h with rfl|rfl
    · rw [show 1+n+1 = n+2 by omega]; exact line (by omega)
    · rw [show m+1+1 = m+2 by omega]
      have t := line (n := m) (by omega)
      exact ⟨swap_code t.1,fun _ h => t.2 (swap_code h)⟩
  exact rectangle (by omega) (by omega)

#print axioms exact_four_all
#print axioms realize
#print axioms compress
end Trifference.ThreeBlock.Profile
