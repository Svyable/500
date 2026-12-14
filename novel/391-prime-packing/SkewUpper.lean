import SkewRun
import FixedWindow

namespace PrimePatterns.Selection.Skew
open Finset

/-- A missed residue at a prime not dividing the spacing breaks every
progression of that length, independently of its starting point. -/
theorem short_run {d l : ℕ} (hl : Nat.Prime l) (nd : ¬ l ∣ d)
    {W : Finset ℕ} (ha : Admissible W) (x : ℕ) (hx : x ∈ W) :
    ∃ r, 0 < r ∧ r < l ∧ x+d*r ∉ W ∧ ∀ i < r, x+d*i ∈ W := by
  obtain ⟨u,hu,miss⟩ := ha l hl
  let f := fun i => (x+d*i)%l
  have inj : Set.InjOn f ↑(range l) := by
    intro i hi j hj he
    have h : d*i ≡ d*j [MOD l] := Nat.ModEq.add_left_cancel' x he
    have hh : i%l = j%l := Nat.ModEq.cancel_left_of_coprime (hl.coprime_iff_not_dvd.mpr nd) h
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at hh
  have eq : (range l).image f = range l := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hl.pos)
    · rw [card_image_of_injOn inj]
  obtain ⟨i,hi,hf⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr hu : u ∈ (range l).image f)
  let S := (range l).filter fun j => x+d*j ∉ W
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,fun h => miss _ h hf⟩⟩
  obtain ⟨mem,gap⟩ := mem_filter.mp (S.min'_mem ne)
  have bound := mem_range.mp mem
  refine ⟨S.min' ne,?_,bound,gap,?_⟩
  · by_contra! he
    apply gap
    simpa [show S.min' ne = 0 by omega] using hx
  intro j hj
  by_contra hn
  exact hj.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))

/-- For any bounded-run host, remove at most (2k+1)/(5k+3) of its
points to destroy all copies. The argument allows many residue classes
modulo d and does not require admissibility. -/
theorem delete {d k : ℕ} (hd : 0 < d) (W : Finset ℕ)
    (holes : ∀ x ∈ W, ∃ i ≤ 5*k+6, x+d*i ∉ W) :
    ∃ D ⊆ W, ¬ Contains (W \ D) (skew d) ∧ (5*k+3)*D.card ≤ (2*k+1)*W.card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases ne : W.Nonempty
    case neg =>
      have he := not_nonempty_iff_eq_empty.mp ne
      subst W
      refine ⟨∅,Subset.refl _,?_,by simp⟩
      rintro ⟨z,hz⟩
      exact notMem_empty _ (mem_sdiff.mp (hz 0 (by simp [skew]))).1
    let x := W.min' ne
    have hx : x ∈ W := W.min'_mem ne
    let f := fun i => x+d*i
    have inj : Function.Injective f := fun _ _ h =>
      Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
    obtain ⟨j,hj,miss⟩ := holes x hx
    let T := (range (j+1)).filter (fun i => f i ∉ W)
    have nt : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),miss⟩⟩
    let r := T.min' nt
    have gap : f r ∉ W := (mem_filter.mp (T.min'_mem nt)).2
    have small : r ≤ j := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (T.min'_mem nt)).1)
    have pos : 0 < r := by
      by_contra! h
      apply gap
      simpa [f,show r = 0 by omega] using hx
    have full (i) (hi : i < r) : f i ∈ W := by
      by_contra hn
      exact hi.not_ge (T.min'_le _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩))
    obtain ⟨A,C,h0,ha,hc,hkept,priceA,hcover⟩ :=
      run_plan pos (small.trans hj) (fun i => f i ∈ W) full gap
    have hsub : A.image f ⊆ W := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ha i hi
    have csub : C.image f ⊆ A.image f := image_subset_image hc
    have hxA : x ∈ A.image f := mem_image.mpr ⟨0,h0,by simp [f]⟩
    let V := W \ A.image f
    have proper : V ⊂ W := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 hxA⟩
    have next (y) (hy : y ∈ V) : ∃ i ≤ 5*k+6, y+d*i ∉ V := by
      obtain ⟨i,hi,hn⟩ := holes y (mem_sdiff.mp hy).1
      exact ⟨i,hi,fun h => hn (mem_sdiff.mp h).1⟩
    obtain ⟨D,hD,avoid,priceV⟩ := ih V proper next
    refine ⟨D ∪ C.image f,union_subset (hD.trans sdiff_subset) (csub.trans hsub),?_,?_⟩
    · rintro ⟨z,hz⟩
      have hw (a) (ham : a ∈ skew d) := (mem_sdiff.mp (hz a ham)).1
      have safe (a) (ham : a ∈ skew d) := (mem_sdiff.mp (hz a ham)).2
      have hzero : 0 ∈ skew d := by simp [skew]
      have hmid : d ∈ skew d := by simp [skew]
      have hend : 3*d ∈ skew d := by simp [skew]
      have lo : x ≤ z := W.min'_le _ (by simpa using hw 0 hzero)
      apply avoid
      refine ⟨z,?_⟩
      intro a ham
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw a ham,?_⟩,fun h =>
        safe a ham (mem_union.mpr (.inl h))⟩
      intro h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have lt := hkept i hi (fun hc' => safe a ham
        (mem_union.mpr (.inr (mem_image.mpr ⟨i,hc',eq⟩))))
      have factor : ∃ t, a = d*t := by
        simp only [skew,mem_insert,mem_singleton] at ham
        rcases ham with rfl|rfl|rfl
        · exact ⟨0,by simp⟩
        · exact ⟨1,by simp⟩
        exact ⟨3,Nat.mul_comm _ _⟩
      obtain ⟨t,ht⟩ := factor
      change x+d*i = z+a at eq
      have ti : t ≤ i := by
        by_contra! he
        have := Nat.mul_lt_mul_of_pos_left he hd
        omega
      let b := i-t
      have base : f b = z := by
        have hmul : d*b+d*t = d*i := by unfold b; rw [← Nat.mul_add,Nat.sub_add_cancel ti]
        unfold f
        omega
      have mid : f (b+1) = z+d := by rw [← base]; unfold f; rw [Nat.mul_succ,Nat.add_assoc]
      have last : f (b+3) = z+3*d := by
        rw [← base]
        unfold f
        rw [Nat.mul_add,Nat.mul_comm d 3,Nat.add_assoc]
      rcases hcover b (by unfold b; omega) (mid.symm ▸ hw d hmid) (last.symm ▸ hw _ hend)
        with h|h|h
      · exact safe 0 hzero (mem_union.mpr (.inr (mem_image.mpr ⟨_,h,by simpa using base⟩)))
      · exact safe d hmid (mem_union.mpr (.inr (mem_image.mpr ⟨_,h,mid⟩)))
      exact safe _ hend (mem_union.mpr (.inr (mem_image.mpr ⟨_,h,last⟩)))
    have cnt : V.card + A.card = W.card := by
      unfold V
      rw [card_sdiff_of_subset hsub,← card_image_of_injective A inj]
      exact Nat.sub_add_cancel (card_le_card hsub)
    apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
    rw [card_image_of_injective _ inj,Nat.mul_add,← cnt,Nat.mul_add (2*k+1)]
    exact Nat.add_le_add priceV priceA

end PrimePatterns.Selection.Skew
