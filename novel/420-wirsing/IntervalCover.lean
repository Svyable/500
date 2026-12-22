module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace WirsingCubic

/-- Labels must already distinguish normalized witnesses. Touching endpoints count. -/
theorem interval_cover_dichotomy {ι : Type*} (S : Finset ι) (l r : ι → ℝ)
    {u v : ℝ} (uv : u ≤ v)
    (cover : ∀ x ∈ Set.Icc u v, ∃ p ∈ S, x ∈ Set.Icc (l p) (r p)) :
    (∃ p ∈ S, l p ≤ u ∧ v ≤ r p) ∨
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ x ∈ Set.Icc u v,
      x ∈ Set.Icc (l p) (r p) ∧ x ∈ Set.Icc (l q) (r q) := by
  obtain ⟨p,hp,lp,rp⟩ := cover u ⟨le_rfl, uv⟩
  by_cases h : v ≤ r p
  · exact .inl ⟨p,hp,lp,h⟩
  have rv := lt_of_not_ge h
  obtain ⟨t,ht,ltv,rt⟩ := cover v ⟨uv,le_rfl⟩
  let A := S.filter (fun q => r p < r q)
  have ta : t ∈ A := Finset.mem_filter.mpr ⟨ht,rv.trans_le rt⟩
  obtain ⟨q,hq,m⟩ := A.exists_min_image l ⟨t,ta⟩
  obtain ⟨qs,rq⟩ := Finset.mem_filter.mp hq
  have lq : l q ≤ r p := by
    by_contra! gap
    have lv := (m t ta).trans ltv
    obtain ⟨z,hz,lz,rz⟩ := cover ((r p + l q)/2) ⟨by linarith,by linarith⟩
    have za : z ∈ A := Finset.mem_filter.mpr ⟨hz,by linarith⟩
    linarith [m z za]
  exact .inr ⟨p,hp,q,qs,fun e => (ne_of_lt rq) (congrArg r e),r p,
    ⟨rp,rv.le⟩,⟨lp.trans rp,le_rfl⟩,lq,rq.le⟩

end WirsingCubic
