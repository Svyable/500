import Density

/-!
A bounded decision problem for a prescribed pattern. Synchronize the
residues missed by an admissible set with a finite covering of an
interval. No copy can cross the resulting empty interval.
-/
namespace PrimePatterns.Selection
open Finset

/-- Every cut through H encounters an offset within w sites on its right.
For example, w can be the largest gap between consecutive offsets. -/
def Steps (H : Finset ℕ) (w : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → (∃ a ∈ H, t ≤ a) → ∃ a ∈ H, t ≤ a ∧ a < t+w

theorem span_steps (H : Finset ℕ) : Steps H (H.sup id) := by
  rintro t ht ⟨a,ha,hle⟩
  have : a ≤ H.sup id := le_sup (f := id) ha
  exact ⟨a,ha,hle,by omega⟩

/-- A finite covering by one residue at each of several primes dividing M. -/
def Wheel (w M : ℕ) : Prop :=
  0 < M ∧ ∃ (T : Finset ℕ) (r : ℕ → ℕ),
    (∀ l ∈ T, l.Prime ∧ l ∣ M) ∧ ∀ i < w, ∃ l ∈ T, i % l = r l % l

theorem wheel_exists (w : ℕ) : ∃ M, Wheel w M := by
  have ae : Admissible ∅ := by
    intro l hl
    exact ⟨0,hl.pos,by simp⟩
  obtain ⟨T,r,hv,hr⟩ := assign_primes (T := range w) ae (by simp)
  refine ⟨_,Nat.factorial_pos (T.sup id),T,r,?_,?_⟩
  · intro l hl
    have hp := (hv.2 l hl).1
    exact ⟨hp,Nat.dvd_factorial hp.pos (le_sup (f := id) hl)⟩
  intro i hi
  obtain ⟨l,hl,he⟩ := hr i (mem_range.mpr hi)
  exact ⟨l,hl,by rw [he]⟩

theorem Wheel.gap {w M : ℕ} (wheel : Wheel w M) {W : Finset ℕ}
    (ha : Admissible W) (x : ℕ) :
    ∃ y, x ≤ y ∧ y < x+M ∧ ∀ i < w, y+i ∉ W := by
  obtain ⟨hm,T,r,hp,hcover⟩ := wheel
  have select (l : ℕ) : ∃ s, l.Prime → Avoids W l s := by
    by_cases h : l.Prime
    · obtain ⟨s,hs⟩ := ha l h
      exact ⟨s,fun _ => hs⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose s hs using select
  let a := fun l => (s l+l-(x+r l)%l)%l
  let z := Nat.chineseRemainderOfFinset a id T (fun l h => (hp l h).1.ne_zero)
    (fun l h u hu hne => (Nat.coprime_primes (hp l h).1 (hp u hu).1).mpr hne)
  refine ⟨x+z.val%M,Nat.le_add_right _ _,by have := Nat.mod_lt z.val hm; omega,?_⟩
  intro i hi hin
  obtain ⟨l,hl,he⟩ := hcover i hi
  have hpos := (hp l hl).1.pos
  obtain ⟨hsmall,miss⟩ := hs l (hp l hl).1
  have hz : z.val % l = a l % l := z.property l hl
  apply miss _ hin
  rw [Nat.add_right_comm,← Nat.mod_add_mod,← Nat.add_mod_mod x i,he,
    Nat.add_mod_mod,Nat.add_mod _ (z.val%M),Nat.mod_mod_of_dvd _ (hp l hl).2,hz]
  unfold a
  have := Nat.mod_lt (x+r l) hpos
  rw [Nat.add_mod_mod,Nat.add_mod_mod,Nat.mod_mod,
    show (x+r l)%l+(s l+l-(x+r l)%l) = s l+l by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt hsmall]

theorem adm_subset {A W : Finset ℕ} (ha : Admissible W) (sub : A ⊆ W) :
    Admissible A := by
  intro l hl
  obtain ⟨r,hr,hm⟩ := ha l hl
  exact ⟨r,hr,fun x hx => hm x (sub hx)⟩

theorem costs_split {H W : Finset ℕ} {w y p q : ℕ}
    (step : Steps H w) (gap : ∀ i < w, y+i ∉ W)
    (hc : Costs H W p q) :
    Costs H (W.filter (· < y)) p q ∨ Costs H (W.filter (fun i => ¬ i < y)) p q := by
  let A := W.filter (· < y)
  let D := W.filter (fun i => ¬ i < y)
  have sa : A ⊆ W := filter_subset _ _
  have sd : D ⊆ W := filter_subset _ _
  have dis : Disjoint A D := disjoint_left.mpr fun _ h g =>
    (mem_filter.mp g).2 (mem_filter.mp h).2
  change Costs H A p q ∨ Costs H D p q
  by_contra! h
  obtain ⟨hA,hD⟩ := h
  unfold Costs at hA hD
  push Not at hA hD
  obtain ⟨B,hb,nb,cb⟩ := hA
  obtain ⟨C,hc',nc,cc⟩ := hD
  have sub : B ∪ C ⊆ W := union_subset (hb.trans sa) (hc'.trans sd)
  have none : ¬ Contains (B ∪ C) H := by
    rintro ⟨z,hz⟩
    by_cases hzy : z < y
    · apply nb
      refine ⟨z,?_⟩
      intro a ha
      rcases mem_union.mp (hz a ha) with h|h
      · exact h
      have hi : y ≤ z+a := Nat.le_of_not_gt (mem_filter.mp (hc' h)).2
      obtain ⟨u,hu,lo,up⟩ := step (y-z) (by omega) ⟨a,ha,by omega⟩
      exact (gap (z+u-y) (by omega) (by rw [show y+(z+u-y) = z+u by omega]; exact sub (hz u hu))).elim
    · apply nc
      refine ⟨z,?_⟩
      intro a ha
      rcases mem_union.mp (hz a ha) with h|h
      · have : z+a < y := (mem_filter.mp (hb h)).2
        omega
      exact h
  have cost := hc _ sub none
  have cnt : A.card+D.card = W.card := card_filter_add_card_filter_not _
  have lb := card_le_card hb
  have lc := card_le_card hc'
  rw [card_sdiff_of_subset hb] at cb
  rw [card_sdiff_of_subset hc'] at cc
  rw [card_sdiff_of_subset sub,card_union_of_disjoint (dis.mono hb hc'),← cnt,
    show A.card+D.card-(B.card+C.card) = A.card-B.card+(D.card-C.card) by omega,
    Nat.mul_add,Nat.mul_add] at cost
  omega

theorem bound_witness {H : Finset ℕ} {w M p q : ℕ}
    (h0 : 0 ∈ H) (step : Steps H w) (wheel : Wheel w M) (hwpos : 0 < w) (hw : Witness H p q) :
    ∃ W ⊆ range M, Admissible W ∧ Costs H W p q := by
  obtain ⟨W,ha,hc⟩ := hw
  change Costs H W p q at hc
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    have nz : W.Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.mp hn
      have h := hc ∅ (empty_subset _) (by
        rintro ⟨z,hz⟩
        exact notMem_empty _ (hz 0 h0))
      simp [he] at h
    let x := W.min' nz
    have hx : x ∈ W := W.min'_mem nz
    have low (u) (hu : u ∈ W) : x ≤ u := W.min'_le _ hu
    obtain ⟨y,lo,up,gap⟩ := wheel.gap ha x
    by_cases high : ∀ u ∈ W, u < x+M
    · let f := fun u => u-x
      have hi : Set.InjOn f ↑W := by
        intro u hu v hv he
        have := low u hu
        have := low v hv
        unfold f at he
        omega
      refine ⟨W.image f,?_,?_,carry_on hc f hi ?_⟩
      · intro t ht
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (by have := high u hu; unfold f; omega)
      · intro l hl
        obtain ⟨r,hr,miss⟩ := ha l hl
        refine ⟨(r+l-x%l)%l,Nat.mod_lt _ hl.pos,?_⟩
        intro t ht he
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
        have hu' : x+f u = u := Nat.add_sub_of_le (low _ hu)
        apply miss u hu
        have := Nat.mod_lt x hl.pos
        rw [← hu',← Nat.add_mod_mod,he,Nat.add_mod_mod,← Nat.mod_add_mod,
          show x%l+(r+l-x%l) = r+l by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hr]
      rintro B hb ⟨z,hz⟩
      have lz := low _ (hb (hz 0 h0))
      exact ⟨z-x,fun a ham => mem_image.mpr ⟨_,hz a ham,by unfold f; omega⟩⟩
    push Not at high
    obtain ⟨u,hu,hle⟩ := high
    have xy : x < y := by
      by_contra! h
      exact gap 0 hwpos (by rw [Nat.add_zero,show y = x by omega]; exact hx)
    rcases costs_split step gap hc with h|h
    · exact ih _ ⟨filter_subset _ _,fun s => (show ¬ u < y by omega) (mem_filter.mp (s hu)).2⟩
        (adm_subset ha (filter_subset _ _)) h
    exact ih (W.filter (fun i => ¬ i < y)) ⟨filter_subset _ _,fun s => (mem_filter.mp (s hx)).2 xy⟩
      (adm_subset ha (filter_subset _ _)) h

end PrimePatterns.Selection
