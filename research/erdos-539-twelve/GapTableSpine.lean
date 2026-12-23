/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import DefectResilience
open Finset Erdos539Small Erdos539Eight Erdos539Nine
namespace Erdos539GapTable
noncomputable section
open Classical

/-- Unlike the minimal-gap case, the rank of a gap need not equal
the difference of the endpoint ranks. Keep the whole finite gap table. -/
def gapRank {ι : Type*} (F : Finset (V ι)) (i : ι)
    (a b : Fin (levels F i).card) : ℕ :=
  rankIn (gaps F i) (max (((levels F i).orderIsoOfFin rfl a).val -
    ((levels F i).orderIsoOfFin rfl b).val) 0)

lemma gapRank_mem {ι : Type*} (F : Finset (V ι)) (i : ι)
    (a b : Fin (levels F i).card) :
    max (((levels F i).orderIsoOfFin rfl a).val -
      ((levels F i).orderIsoOfFin rfl b).val) 0∈gaps F i :=
  mem_gap F i ((levels F i).orderIsoOfFin rfl a).property
    ((levels F i).orderIsoOfFin rfl b).property

theorem gapRank_lt {ι : Type*} (F : Finset (V ι)) (i : ι)
    (a b : Fin (levels F i).card) : gapRank F i a b<(gaps F i).card :=
  rankIn_bound (gapRank_mem F i a b)

theorem gapRank_zero_of_le {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) {a b : Fin (levels F i).card} (hab : a≤b) :
    gapRank F i a b=0 := by
  have h0 : (0:ℤ)∈gaps F i := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have hz := rankIn_zero _ h0 (fun t ht=>gap_nonnegative F i ht)
  have hle := (levels F i).orderIsoOfFin rfl |>.monotone hab
  unfold gapRank
  rw [max_eq_right (by change ((levels F i).orderIsoOfFin rfl a).val-
      ((levels F i).orderIsoOfFin rfl b).val≤0; exact sub_nonpos.mpr hle)]
  exact hz

theorem gapRank_strict_left {ι : Type*} (F : Finset (V ι)) (i : ι)
    {a b c : Fin (levels F i).card} (hba : b≤a) (hac : a<c) :
    gapRank F i a b<gapRank F i c b := by
  let o := (levels F i).orderIsoOfFin rfl
  have h1 : (o b).val≤(o a).val := o.monotone hba
  have h2 : (o a).val<(o c).val := o.strictMono hac
  exact (rankIn_lt (gapRank_mem F i a b) (gapRank_mem F i c b)).mpr (by
    change max ((o a).val-(o b).val) 0<max ((o c).val-(o b).val) 0
    omega)

theorem gapRank_strict_right {ι : Type*} (F : Finset (V ι)) (i : ι)
    {a b c : Fin (levels F i).card} (hba : b≤a) (hcb : c<b) :
    gapRank F i a b<gapRank F i a c := by
  let o := (levels F i).orderIsoOfFin rfl
  have h1 : (o b).val≤(o a).val := o.monotone hba
  have h2 : (o c).val<(o b).val := o.strictMono hcb
  exact (rankIn_lt (gapRank_mem F i a b) (gapRank_mem F i a c)).mpr (by
    change max ((o a).val-(o b).val) 0<max ((o a).val-(o c).val) 0
    omega)

/-- The interval nesting bound used by the finite relaxed gap-table catalog:
rank cannot grow more slowly than nested interval length, and the
remaining outer extensions must fit within the available gap ranks. -/
theorem gapRank_interval_bounds {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) {a b : Fin (levels F i).card} (hab : b≤a) :
    a.val-b.val≤gapRank F i a b ∧
      gapRank F i a b+((levels F i).card-1-a.val)+b.val <(gaps F i).card := by
  let r := (levels F i).card
  let z : Fin r := ⟨0,by have := a.isLt; omega⟩
  let t : Fin r := ⟨r-1,by have := a.isLt; omega⟩
  have h1 := mono_rank_distance (fun u=>gapRank F i u b) b a hab
    (fun u w hbu huw=>gapRank_strict_left F i hbu huw)
  rw [gapRank_zero_of_le F i hF (le_refl b)] at h1
  have h2 := anti_rank_distance (fun v=>gapRank F i a v) z b
    (by change 0≤b.val; omega)
    (fun v w hbw hlt=>gapRank_strict_right F i (hbw.trans hab) hlt)
  have h3 := mono_rank_distance (fun u=>gapRank F i u z) a t
    (by change a.val≤r-1; have := a.isLt; omega)
    (fun u w _ hlt=>gapRank_strict_left F i (by change 0≤u.val; omega) hlt)
  have h4 := gapRank_lt F i t z
  change gapRank F i a b+(b.val-0)≤gapRank F i a z at h2
  change gapRank F i a z+((r-1)-a.val)≤gapRank F i t z at h3
  exact ⟨by omega,by change gapRank F i a b+(r-1-a.val)+b.val<(gaps F i).card; omega⟩

theorem gapRank_surjective {ι : Type*} (F : Finset (V ι)) (i : ι)
    (g : Fin (gaps F i).card) :
    ∃ a b : Fin (levels F i).card,gapRank F i a b=g.val := by
  let L := levels F i
  let G := gaps F i
  let z := (G.orderIsoOfFin rfl) g
  obtain ⟨w,hw,hwz⟩ := mem_image.mp z.property
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  let a := (L.orderIsoOfFin rfl).symm ⟨x i,mem_image_of_mem _ hx⟩
  let b := (L.orderIsoOfFin rfl).symm ⟨y i,mem_image_of_mem _ hy⟩
  refine ⟨a,b,?_⟩
  have ha := (L.orderIsoOfFin rfl).apply_symm_apply ⟨x i,mem_image_of_mem _ hx⟩
  have hb := (L.orderIsoOfFin rfl).apply_symm_apply ⟨y i,mem_image_of_mem _ hy⟩
  change rankIn G (max ((L.orderIsoOfFin rfl a).val-(L.orderIsoOfFin rfl b).val) 0)=g.val
  rw [ha,hb]
  change max (x i-y i) 0=z.val at hwz
  rw [hwz]
  exact rankIn_at G g

#print axioms gapRank_interval_bounds
#print axioms gapRank_surjective
end
end Erdos539GapTable
