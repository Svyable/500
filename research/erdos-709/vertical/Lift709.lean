module
public import Fiber709
@[expose] public section
namespace Vertical
open Finset

def Pattern (S T : Finset ℤ) (A B C d : ℤ) : Prop :=
  B ≠ 0 ∧ C ≠ 0 ∧ d ∈ T ∧ d+C ∈ T ∧
    ∀ t ∈ S, A+t ≠ 0 ∧ d+(A+t) ∈ T ∧
      ∃ u ∈ T, (A+t)*C = (A+t-B)*(u-d)

private theorem recover {i j B C P Q x y X Y : ℤ}
    (hi : i ≠ 0) (hc : i*C = (i-B)*j)
    (e : P+i*x = Q+i*X) (f : P+j*y = Q+j*Y) :
    P+B*x+C*y = Q+B*X+C*Y := by
  apply mul_left_cancel₀ hi
  calc
    _ = B*(P+i*x) + (i-B)*(P+j*y) := by
      rw [mul_add i, ← mul_assoc i C, hc]
      ring
    _ = B*(Q+i*X) + (i-B)*(Q+j*Y) := by rw [e,f]
    _ = _ := by rw [mul_add i (Q+B*X), ← mul_assoc i C, hc]; ring

/-- A dimension-free, constant-one vertical step on integer slices. -/
theorem liftSD {S T : Finset ℤ} {p q : ℕ} {A B C d : ℤ}
    (old : SD S p q) (hp : p ≤ q) (hq : 0 < q) (pat : Pattern S T A B C d) :
    SD T (2*q) (4*q-p) := by
  apply remove_constant (C := S.card^q)
  intro α _ G a b N hb hn
  obtain ⟨hB,hC,hd,hdC,hs⟩ := pat
  let P := atPos a b d
  let V := (G ×ˢ G).filter fun w => P w.1 = P w.2
  have cauchy : G.card^2 ≤ N * V.card :=
    (card_sq_le_image_mul_fiberPairs G P).trans (Nat.mul_le_mul_right _ (hn d hd))
  rcases V.eq_empty_or_nonempty with emp | hv
  · rw [emp,card_empty,mul_zero] at cauchy
    rw [pow_mul, Nat.eq_zero_of_le_zero cauchy, zero_pow hq.ne']
    exact Nat.zero_le _
  let ν := fun w : α × α => P w.1 + B*b w.1 + C*b w.2
  let f := fun t : ℤ => fun w : α × α => P w.1 + (A+t)*b w.1
  have mem (w : α × α) (h : w ∈ V) : (w.1 ∈ G ∧ w.2 ∈ G) ∧ P w.1 = P w.2 :=
    ⟨mem_product.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have right (u : ℤ) (hu : u ∈ T) :
      (V.image fun w => atPos a b u w.2).card ≤ N := by
    refine (card_le_card ?_).trans (hn u hu)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem w hw).1.2
  have cost (t : ℤ) (ht : t ∈ S) :
      ∑ z ∈ V.image ν, ((V.filter fun w => ν w = z).image (f t)).card ≤ N^2 := by
    obtain ⟨hi,hiT,u,hu,hu'⟩ := hs t ht
    have left : (V.image (f t)).card ≤ N := by
      refine (card_le_card ?_).trans (hn _ hiT)
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨w.1,(mem w hw).1.1,?_⟩
      dsimp [f,P,atPos]
      ring
    rw [sq]
    refine (bill V ν (f t) (fun w => atPos a b u w.2) ?_).trans
      (Nat.mul_le_mul left (right u hu))
    intro w hw v hv' e g
    apply recover hi hu' e
    rw [(mem w hw).2, (mem v hv').2]
    dsimp [P,atPos] at g ⊢
    linarith
  obtain ⟨z,hz,R,proj,small⟩ := select V ν S f N hv cost
  let F := V.filter fun w => ν w = z
  obtain ⟨w,hw,hwz⟩ := mem_image.mp hz
  have pos : 0 < F.card := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hwz⟩⟩
  have equal (x : α × α) (hx : x ∈ F) (y : α × α) (hy : y ∈ F) : ν x = ν y :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have info (x : α × α) (hx : x ∈ F) := mem x (mem_filter.mp hx).1
  have inj : Set.InjOn (fun x : α × α => b x.1) F := by
    intro x hx y hy he
    have e := equal x hx y hy
    have ex := hb (info x hx).1.1 (info y hy).1.1 he
    unfold ν at e
    rw [ex] at e
    exact Prod.ext ex (hb (info x hx).1.2 (info y hy).1.2
      (mul_left_cancel₀ hC (add_left_cancel e)))
  have cap : F.card ≤ N := by
    refine (card_le_card_of_injOn (fun x : α × α => atPos a b (d+C) x.2)
      (t := G.image (atPos a b (d+C))) ?_ ?_).trans (hn _ hdC)
    · exact fun x hx => mem_image_of_mem _ (info x hx).1.2
    · intro x hx y hy he
      have e := equal x hx y hy
      unfold ν at e
      rw [(info x hx).2,(info y hy).2] at e
      apply inj hx hy
      apply mul_left_cancel₀ hB
      change B*b x.1 = B*b y.1
      dsimp [P,atPos] at e he
      linarith
  refine arithmetic hp pos cauchy cap small (old F (fun x => P x.1 + A*b x.1)
    (fun x => b x.1) R inj ?_)
  intro t ht
  have eq : atPos (fun x : α × α => P x.1 + A*b x.1) (fun x => b x.1) t = f t := by
    funext x
    dsimp [f,atPos]
    ring
  rw [eq]
  exact proj t ht
end Vertical
