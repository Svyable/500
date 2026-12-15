
import SixGap
import ExactUpper

namespace SixGapResilience
open Finset

def exactValue (n : ℕ) : ℕ :=
  3*(n/9)+(if n%9<4 then 0 else if n%9<7 then 1 else 2)

private theorem normalized_translate (U : Finset ℕ) (had : Admissible U) :
    ∃ V : Finset ℕ, V.card=U.card ∧ SixGapExact.Normal V ∧
      ∀ g : ℕ, SixGapExact.E V g=(starts U g).card := by
  obtain ⟨a,ha,ha'⟩ := had 2 (by decide)
  obtain ⟨b,hb,hb'⟩ := had 3 (by decide)
  obtain ⟨c,hc,hc'⟩ := had 5 (by decide)
  obtain ⟨d,hd,hd'⟩ := had 7 (by decide)
  let t := 105*(2-a)+70*(3-b)+126*(5-c)+120*(7-d)+205
  let V := U.image (·+t)
  have inj : Set.InjOn (·+t) (↑U : Set ℕ) := by
    intro x hx y hy he
    change x+t=y+t at he
    omega
  refine ⟨V,card_image_of_injOn inj,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have h2 := ha' y hy
    have h3 := hb' y hy
    have h5 := hc' y hy
    have h7 := hd' y hy
    unfold SixGapExact.Good
    dsimp [t]
    exact ⟨by omega,by omega,by omega,by omega⟩
  · intro g
    unfold SixGapExact.E starts
    have fe : V.filter (fun x => x+g∈V) =
        (U.filter (fun x => x+g∈U)).image (·+t) := by
      ext x
      simp only [V,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,z,hz,he⟩
        have eq : z=y+g := by omega
        exact ⟨y,⟨hy,eq ▸ hz⟩,rfl⟩
      · rintro ⟨y,⟨hy,hg⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩,y+g,hg,by omega⟩
    rw [fe,card_image_of_injOn]
    exact fun x hx y hy he => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 he

theorem exact_upper (U : Finset ℕ) (ha : Admissible U) :
    ∃ g : Fin 6, ∃ D ⊆ U, D.card≤exactValue U.card ∧ Hits U (allGap g) D := by
  obtain ⟨V,hcard,hn,ec⟩ := normalized_translate U ha
  have hbase := (SixGapExact.global_rigid V hn).1
  have small : ∃ g : Fin 6, (starts U (allGap g)).card≤exactValue U.card := by
    by_contra! h
    have h2 := h 0
    have h4 := h 1
    have h8 := h 3
    have h10 := h 4
    change exactValue U.card < (starts U 2).card at h2
    change exactValue U.card < (starts U 4).card at h4
    change exactValue U.card < (starts U 8).card at h8
    change exactValue U.card < (starts U 10).card at h10
    rw [←ec,←hcard] at h2 h4 h8 h10
    have rcase : V.card%9=3 ∨ V.card%9=6 := by
      by_cases hr : V.card%9<4
      · simp [exactValue,hr] at h2 h4 h8
        omega
      · by_cases hr' : V.card%9<7
        · simp [exactValue,hr,hr'] at h2 h4 h8
          omega
        · simp [exactValue,hr,hr'] at h2 h4 h8
          omega
    have heq : V.card=3*(V.card/3) := by omega
    have hs2 : V.card/3≤SixGapExact.E V 2 := by
      unfold exactValue at h2
      split at h2 <;> try omega
      split at h2 <;> omega
    have hs4 : V.card/3≤SixGapExact.E V 4 := by
      unfold exactValue at h4
      split at h4 <;> try omega
      split at h4 <;> omega
    have hs8 : V.card/3≤SixGapExact.E V 8 := by
      unfold exactValue at h8
      split at h8 <;> try omega
      split at h8 <;> omega
    have hs10 : V.card/3≤SixGapExact.E V 10 := by
      unfold exactValue at h10
      split at h10 <;> try omega
      split at h10 <;> omega
    have hdiv := SixGapExact.saturation V hn (V.card/3) heq hs2 hs4 hs8 hs10
    omega
  obtain ⟨g,hg⟩ := small
  exact ⟨g,starts U (allGap g),filter_subset _ _,hg,
    fun x hx hy => Or.inl (mem_filter.mpr ⟨hx,hy⟩)⟩

/-- Exact simultaneous deletion resilience at every finite cardinality. -/
theorem exact_six (n : ℕ) :
    (∀ U : Finset ℕ, U.card=n → Admissible U →
      ∃ g : Fin 6, ∃ D⊆U, D.card≤exactValue n ∧ Hits U (allGap g) D) ∧
    (∃ U : Finset ℕ, U.card=n ∧ Admissible U ∧
      ∀ g : Fin 6, ∀ D⊆U, Hits U (allGap g) D → exactValue n≤D.card) := by
  refine ⟨?_,mixed_attained n⟩
  intro U hu ha
  obtain ⟨g,D,hs,hc,hh⟩ := exact_upper U ha
  exact ⟨g,D,hs,by simpa [hu] using hc,hh⟩

#print axioms exact_upper
#print axioms exact_six
end SixGapResilience
