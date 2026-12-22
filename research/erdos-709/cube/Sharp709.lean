module
public import Product709

/-! The pointwise divisor shortcut loses a full power of k even on one
dyadic band. The example also shows that Hall itself need not fail there. -/
@[expose] public section
namespace Erdos709
open Finset

theorem band_cap {D : Finset ℕ} {k M z : ℕ}
    (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (pos : 0 < z) (le : z ≤ k*M) :
    (D.filter fun d => d ∣ z).card ≤ k := by
  let F := D.filter fun d => d ∣ z
  by_cases ne : F.Nonempty
  · clear ne
    have hm : 0 < M := Nat.pos_of_mul_pos_left (pos.trans_le le)
    let r := z/M
    have eq (d : ℕ) (hd : d ∈ F) := Nat.div_mul_cancel (mem_filter.mp hd).2
    have hi (d : ℕ) (hd : d ∈ F) : 0 < z/d :=
      Nat.pos_of_mul_pos_right (by rw [eq d hd]; exact pos)
    let m := if z = r*M then r else r+1
    have lower (d : ℕ) (hd : d ∈ F) : m ≤ z/d := by
      have div := Nat.div_le_div_left (band d (mem_filter.mp hd).1).2
        (show 0 < d by have := band d (mem_filter.mp hd).1; omega) (a := z)
      change r ≤ z/d at div
      unfold m
      split
      · exact div
      · by_contra! h
        have e : z/d = r := by omega
        have lo : r*M ≤ z := Nat.div_mul_le_self _ _
        have up := Nat.mul_le_mul_left (z/d) (band d (mem_filter.mp hd).1).2
        rw [eq d hd,e] at up
        omega
    have top : m ≤ k := by
      have lo : r*M ≤ z := Nat.div_mul_le_self _ _
      have rr := Nat.le_of_mul_le_mul_right (lo.trans le) hm
      unfold m
      split
      · exact rr
      · by_contra! h
        have e : r = k := by omega
        rw [← e] at le
        omega
    have up : z ≤ m*M := by
      unfold m
      split
      · exact le_of_eq (by assumption)
      · exact (Nat.lt_mul_div_succ z hm).le.trans (by rw [mul_comm])
    refine (card_le_card_of_injOn (s := F) (t := Ico m (2*m)) (fun d => z/d)
      ?_ ?_).trans ?_
    · intro d hd
      have v := Nat.mul_lt_mul_of_pos_left (band d (mem_filter.mp hd).1).1 (hi d hd)
      rw [mul_left_comm (z/d) 2 d, eq d hd] at v
      have aux : z/d*M < 2*m*M := by rw [mul_assoc 2]; omega
      exact mem_Ico.mpr ⟨lower d hd,Nat.lt_of_mul_lt_mul_right aux⟩
    · intro x hx y hy e
      have u := (eq x hx).trans (eq y hy).symm
      change z/x = z/y at e
      rw [← e] at u
      exact Nat.eq_of_mul_eq_mul_left (hi x hx) u
    · rw [Nat.card_Ico]
      omega
  · change F.card ≤ k
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    omega

/-- The maximum is attained for *every* n ≥ k. Both endpoints z and 2z
are actual multiples in the three-block union, even though this instance
has a matching already in the first M positions. -/
theorem sharp_band (n k : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    ∃ (D : Finset ℕ) (M : ℕ), D.card = n ∧ M ∈ D ∧
      (∀ d ∈ D, 2 ≤ d ∧ M < 2*d ∧ d ≤ M) ∧
      (D.filter fun d => d ∣ k*M).card = k ∧
      k*M ∈ neighborhood D 0 (3*k*M) ∧ 2*(k*M) ∈ neighborhood D 0 (3*k*M) ∧
      HasDistinctMultiples D 0 M := by
  let M := (2*k).factorial * (2*n+2)
  have hm : 2*n+2 ≤ M := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have pos : 0 < k*M := Nat.mul_pos hk (by omega)
  let f := fun i => k*M/i
  let I := Ico k (2*k)
  have eq (i : ℕ) (hi : i ∈ I) : i * f i = k*M := by
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (Nat.dvd_factorial (hk.trans_le a) b.le) _) _)
  have fp (i : ℕ) (hi : i ∈ I) : 0 < f i :=
    Nat.pos_of_mul_pos_left ((eq i hi).symm ▸ pos)
  have ci : (I.image f).card = k := by
    rw [card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro x hx y hy e
      have h := (eq x hx).trans (eq y hy).symm
      rw [← e] at h
      exact Nat.eq_of_mul_eq_mul_right (fp x hx) h
  have sub : I.image f ⊆ Icc (M/2+1) M := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    have lo := Nat.mul_lt_mul_of_pos_right b (fp i hi)
    have up := Nat.mul_le_mul_right (f i) a
    rw [eq i hi, mul_comm 2 k, mul_assoc] at lo
    rw [eq i hi] at up
    have := Nat.lt_of_mul_lt_mul_left lo
    exact mem_Icc.mpr ⟨by omega,Nat.le_of_mul_le_mul_left up hk⟩
  obtain ⟨D,hs,hD,hc⟩ := exists_subsuperset_card_eq sub (n := n) (by omega)
    (by rw [Nat.card_Icc]; omega)
  have band (d : ℕ) (hd : d ∈ D) : 2 ≤ d ∧ M < 2*d ∧ d ≤ M := by
    have := mem_Icc.mp (hD hd)
    omega
  have top : M ∈ D := by
    have a : k ∈ I := mem_Ico.mpr ⟨le_rfl,by omega⟩
    have e : f k = M := Nat.eq_of_mul_eq_mul_left hk (eq k a)
    exact hs (mem_image.mpr ⟨k,a,e⟩)
  have u (r : ℕ) (lo : 0 < r) (up : r ≤ 3) : r*(k*M) ∈ neighborhood D 0 (3*k*M) := by
    have v := Nat.mul_le_mul_right (k*M) up
    rw [← mul_assoc 3] at v
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo pos,by omega⟩,
      M,top,dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
  refine ⟨D,M,hc,top,band,le_antisymm (band_cap (fun d h => (band d h).2) pos le_rfl)
    ?_, by simpa using u 1 (by decide) (by decide),u 2 (by decide) (by decide),?_⟩
  · rw [← ci]
    apply card_le_card
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨hs (mem_image_of_mem f hi),⟨i,by rw [ci,mul_comm (f i),eq i hi]⟩⟩
  · refine ⟨id,fun _ _ _ _ h => h,?_⟩
    intro d hd
    obtain ⟨lo,_,up⟩ := band d hd
    exact ⟨mem_Icc.mpr ⟨by change 0+1 ≤ d; omega, by simpa using up⟩,dvd_refl _⟩

#print axioms band_cap
#print axioms sharp_band
end Erdos709
