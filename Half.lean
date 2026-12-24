module
public import Power
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w X Y : Idx k → ℤ} {S B T U : ℤ}

def Refines (Y w : Idx k → ℤ) (S B U T : ℤ) : Prop :=
  ∀ y, Good Y w S B U y → gap S Y w y ≤ 2*(k:ℤ)^2 → Good Y w S B T y

theorem half_rows (hk : 0 < k) (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (hU : k*B ≤ S ∧ S ≤ k*B+U) (h6 : 6*U < B) (hp : 0 < U)
    (hm : B ≤ 2*8*U) (refineLine : Refines Y w S B U T) :
    ∃ u ⊆ core k B T, ∃ v ⊆ board S, (∀ y ∈ v, Good Y w S B T y) ∧
      (k*(B-4*T)-(u.card:ℤ))*B ≤ 16*holes w S + 2048*k*energy w B ∧
      2*tax k B T u.card ≤ (∑ y ∈ u, gap S Y w y) + ∑ y ∈ v, gap S Y w y := by
  classical
  let u := (core k B T).filter (Good Y w S B U)
  let v := u.filter (Good Y w S B T)
  have sub : u ⊆ core k B T := filter_subset _ _
  have sv : v ⊆ u := filter_subset _ _
  have good : ∀ y ∈ v, Good Y w S B T y := fun _ h => (mem_filter.mp h).2
  obtain ⟨hc,he⟩ := core_size hS ht ht0.le
  refine ⟨u,sub,v,sv.trans (sub.trans hc),good,?_,?_⟩
  · have h := budget hk L hs sz hU h6 hp hm (core k B T \ u)
      (sdiff_subset.trans hc) (by
        intro y hy hg
        exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hg⟩))
    have hh := mul_le_mul_of_nonneg_left hm
      (Int.natCast_nonneg (core k B T \ u).card)
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),he] at h hh
    linarith only [h,hh]
  · have h := bin_count hk _ v (gap_nonneg L hs) (by omega : 0 < B+T)
      (fun _ hy _ hz => gap_step hk L M hs hS ht ht0.le (good _ hy) (good _ hz))
    have p (y) (hy : y ∈ u \ v) : 2*(k:ℤ)^2 ≤ gap S Y w y := by
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      exact le_of_not_gt fun lt => b (mem_filter.mpr ⟨a,refineLine y (mem_filter.mp a).2 lt.le⟩)
    have q := sum_le_sum p
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sv,Nat.cast_sub (card_le_card sv)] at q
    unfold tax
    linarith only [h,q,sum_sdiff sv (f := gap S Y w)]

theorem half_loss (hk : 0 < k) (L : Sweep X Y w S) (M : Sweep Y X w S) (hs : 0 ≤ S)
    (sz : ∀ i, B ≤ 2*w i ∧ w i ≤ 2*B)
    (hS : k*B ≤ S ∧ S ≤ k*B+T) (ht : 6*T < B) (ht0 : 0 < T)
    (hU : k*B ≤ S ∧ S ≤ k*B+U) (h6 : 6*U < B) (hp : 0 < U)
    (hm : B ≤ 2*8*U) (a : Refines Y w S B U T) (b : Refines X w S B U T) :
    B*k*k*((k:ℤ)-1)*B ≤ (B+32*(k:ℤ)^2)*holes w S +
      4096*(k:ℤ)^3*energy w B + 10*(k:ℤ)^3*T*B := by
  obtain ⟨u,hu,v,hv,gv,bu,tu⟩ := half_rows hk L M hs sz hS ht ht0 hU h6 hp hm a
  obtain ⟨r,hr,s,hs',gs,br,tr⟩ := half_rows hk M L hs sz hS ht ht0 hU h6 hp hm b
  have j := joint L M hs hS ht ht0.le u s hu hs' gs
  have j' := joint M L hs hS ht ht0.le r v hr hv gv
  have both : tax k B T u.card + tax k B T r.card ≤ holes w S := by
    linarith only [tu,tr,j,j']
  unfold tax at both
  have eq := congrArg (fun t : ℤ => t*((B+T)*k*B)) (twice hk)
  have hpos := mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega)
    (show 0 ≤ (k:ℤ)^2*T*B by
      have : 0 < B := by omega
      positivity)
  linarith only [mul_le_mul_of_nonneg_right both (show 0 ≤ B by omega),
    mul_le_mul_of_nonneg_left (add_le_add bu br) (sq_nonneg (k:ℤ)),eq,hpos]
#print axioms half_loss
end Piles.Slice
