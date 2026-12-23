module
public import Prune709
@[expose] public section
namespace Erdos709
open Finset
variable {A : Finset ℕ} {M C k s : ℕ}


private theorem hall (len : ℕ) (h : ∀ D ⊆ A, D.card ≤ (neighborhood D s len).card) :
    HasDistinctMultiples A s len := by
  classical
  let start := s
  -- Hall on the subtype of `A`
  set t : {a // a ∈ A} → Finset ℕ :=
    fun a => (window start len).filter (fun x => a.1 ∣ x) with htdef
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
      intro s
      set S : Finset ℕ := s.image Subtype.val with hSdef
      have hScard : S.card = s.card :=
        Finset.card_image_of_injOn (fun x _ y _ hxy => Subtype.ext hxy)
      have hSA : S ⊆ A := by
        intro d hd
        simp only [hSdef, Finset.mem_image] at hd
        obtain ⟨⟨d, hdA⟩, _, rfl⟩ := hd
        exact hdA
      have hbi : s.biUnion t = neighborhood S start len := by
        ext x
        simp only [htdef, neighborhood, Finset.mem_biUnion, Finset.mem_filter,
          hSdef, Finset.mem_image]
        constructor
        · rintro ⟨⟨d, hdA⟩, hds, hxw, hdx⟩
          exact ⟨hxw, d, ⟨⟨d, hdA⟩, hds, rfl⟩, hdx⟩
        · rintro ⟨hxw, d, ⟨⟨d', hdA⟩, hds, rfl⟩, hdx⟩
          exact ⟨⟨d', hdA⟩, hds, hxw, hdx⟩
      rw [hbi, ← hScard]
      exact h S hSA)
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [hx, hy, ↓reduceDIte] at hxy
    have := hf_inj hxy
    exact congrArg Subtype.val this
  · intro a ha
    have hmem := hf_mem ⟨a, ha⟩
    simp only [htdef, Finset.mem_filter] at hmem
    refine ⟨?_, ?_⟩ <;> simp only [ha, ↓reduceDIte]
    · exact hmem.1
    · exact hmem.2


theorem third_band (hk : 0 < k) (hc : 0 < C)
    (band : ∀ d ∈ A, M < 2*d ∧ d ≤ M)
    (size : 25604*C^5*A.card ≤ k^3)
    (cost : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (3*k*M) := by
  apply hall
  intro D sub
  by_contra! small
  let n := D.card
  let V := neighborhood D s (3*k*M)
  let H := k/(4*C)
  let U := Pruned.rich D k s M H
  have hn : 0 < n := by unfold n; omega
  have b (d) (h : d ∈ D) := band d (sub h)
  have hd (d) (h : d ∈ D) : 0 < d ∧ d ≤ M := by have := b d h; omega
  have win : U ⊆ window s (3*k*M) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have sm : U.card ≤ n := (card_filter_le _ _).trans small.le
  have scale : k ≤ 4*C*(H+1) := by
    have := Nat.mod_add_div k (4*C)
    have := Nat.mod_lt k (by positivity : 0 < 4*C)
    rw [mul_add,mul_one]
    unfold H
    omega
  have a : 25604*C^5*n ≤ k^3 :=
    (Nat.mul_le_mul_left _ (card_le_card sub)).trans size
  have bound : n ≤ k^3 := (Nat.le_mul_of_pos_left _ (by positivity)).trans a
  have e : energy D U ≤ 6401*C^3*n^2 :=
    aggregate b win sm hk hc scale bound (cost D sub) (fun _ h => (mem_filter.mp h).2)
  have false_lt : (n*k^2)^2 < (n*k^2)^2 := by
    calc
      _ ≤ (2*C)^2 * (V.card * (k*energy D U)) := Pruned.survival hd (cost D sub) small hk
      _ ≤ (2*C)^2 * (V.card * (k*(6401*C^3*n^2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e))
      _ < (2*C)^2 * (n * (k*(6401*C^3*n^2))) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right small (by positivity)) (by positivity)
      _ = 25604*C^5*n * (n^2*k) := by ring
      _ ≤ k^3 * (n^2*k) := Nat.mul_le_mul_right _ a
      _ = _ := by ring
  exact (lt_irrefl _) false_lt
private theorem join {A : Finset ℕ} {s a b : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (l : HasDistinctMultiples (A.filter P) s a)
    (r : HasDistinctMultiples (A.filter fun d => ¬ P d) (s+a) b) :
    HasDistinctMultiples A s (a+b) := by
  obtain ⟨f,hf,lf⟩ := l
  obtain ⟨g,hg,rg⟩ := r
  simp only [window,mem_Icc,mem_filter] at lf rg
  refine ⟨fun x => if P x then f x else g x,?_,?_⟩
  · intro x hx y hy eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact hf (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
    · have := lf x ⟨hx,by assumption⟩
      have := rg y ⟨hy,by assumption⟩
      omega
    · have := rg x ⟨hx,by assumption⟩
      have := lf y ⟨hy,by assumption⟩
      omega
    · exact hg (mem_filter.mpr ⟨hx,by assumption⟩) (mem_filter.mpr ⟨hy,by assumption⟩) eq
  · intro x hx
    simp only [window,mem_Icc]
    split
    · obtain ⟨bounds,dv⟩ := lf x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩
    · obtain ⟨bounds,dv⟩ := rg x ⟨hx,by assumption⟩
      exact ⟨by omega,dv⟩

/-- A bound on product collisions of all subsets suffices uniformly in
the maximum, including sets spread over arbitrarily many dyadic intervals. -/
theorem third_matching {A : Finset ℕ} {M C k : ℕ} (hk : 0 < k) (hc : 0 < C)
    (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M)
    (size : 25604*C^5*A.card ≤ k^3)
    (cost : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (6*k*M) := by
  induction M using Nat.strong_induction_on generalizing A s with
  | h M ih =>
    by_cases m : M = 0
    · refine ⟨id, fun _ _ _ _ h => h, ?_⟩
      intro d h
      have := hd d h
      omega
    let B := A.filter fun d => d ≤ M/2
    let T := A.filter fun d => ¬ d ≤ M/2
    have lo : B ⊆ A := filter_subset _ _
    have hi : T ⊆ A := filter_subset _ _
    have inherit (F : Finset ℕ) (h : F ⊆ A) : 25604*C^5*F.card ≤ k^3 :=
      (Nat.mul_le_mul_left _ (card_le_card h)).trans size
    have l : HasDistinctMultiples B s (6*k*(M/2)) :=
      ih (M/2) (by omega) (fun d h => ⟨(hd d (lo h)).1, (mem_filter.mp h).2⟩)
        (inherit B lo) (fun _ h => cost _ (Subset.trans h lo)) s
    have r : HasDistinctMultiples T (s+6*k*(M/2)) (3*k*M) := by
      refine third_band hk hc ?_ (inherit T hi) ?_ _
      · intro d h
        have := (mem_filter.mp h).2
        exact ⟨by omega, (hd d (hi h)).2⟩
      · intro D sub
        have u := Subset.trans sub hi
        exact cost D u
    obtain ⟨f,inj,valid⟩ := join (A := A) (fun d => d ≤ M/2) l r
    refine ⟨f,inj,?_⟩
    intro d h
    obtain ⟨hw,dv⟩ := valid d h
    have le : 6*k*(M/2) ≤ 3*k*M := by
      rw [show 6*k*(M/2) = 3*k*(2*(M/2)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have e : 6*k*M = 2*(3*k*M) := by ring
    simp only [window,mem_Icc] at hw ⊢
    exact ⟨by omega,dv⟩

#print axioms third_matching
end Erdos709
