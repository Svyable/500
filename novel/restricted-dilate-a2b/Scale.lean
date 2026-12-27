import Bound

namespace RestrictedDilate

/-! ### Scaling by a nonzero integer -/

def scale (d : Int) (A : List Int) : List Int := A.map (· * d)

theorem mem_scale {d : Int} {A : List Int} {x : Int} :
    x ∈ scale d A ↔ ∃ y ∈ A, y * d = x := by
  simp [scale]

theorem scale_length (d : Int) (A : List Int) : (scale d A).length = A.length := by
  simp [scale]

theorem scale_sorted {d : Int} (hd : 0 < d) {A : List Int} (hs : IsSet A) :
    IsSet (scale d A) := by
  induction A with
  | nil => simp [scale, IsSet]
  | cons a as ih =>
    have hp : (a :: as).Pairwise (· < ·) := hs
    have htail : IsSet as := (List.pairwise_cons.mp hp).2
    change (scale d (a :: as)).Pairwise (· < ·)
    simp only [scale, List.map_cons, List.pairwise_cons]
    constructor
    · intro y hy
      rcases mem_scale.1 hy with ⟨z, hz, rfl⟩
      have : a < z := (List.pairwise_cons.mp hp).1 z hz
      exact Int.mul_lt_mul_of_pos_right this hd
    · exact ih htail

theorem raw_scale {d : Int} (hd : d ≠ 0) {A : List Int} {x : Int} :
    x ∈ rawSums (scale d A) ↔ ∃ y ∈ rawSums A, x = y * d := by
  constructor
  · intro hx
    rcases mem_rawSums.1 hx with ⟨a, ha, b, hb, hne, hx⟩
    rcases mem_scale.1 ha with ⟨a0, ha0, haeq⟩
    rcases mem_scale.1 hb with ⟨b0, hb0, hbeq⟩
    have hne' : a0 ≠ b0 := by
      intro h
      apply hne
      simp [← haeq, ← hbeq, h]
    refine ⟨a0 + 2 * b0, raw_of_pair ha0 hb0 hne', ?_⟩
    have ha' : a = a0 * d := haeq.symm
    have hb' : b = b0 * d := hbeq.symm
    calc
      x = a + 2 * b := hx
      _ = a0 * d + 2 * (b0 * d) := by rw [ha', hb']
      _ = a0 * d + (2 * b0) * d := by
        simp [Int.mul_assoc, Int.mul_comm]
      _ = (a0 + 2 * b0) * d := by rw [← Int.add_mul]
  · intro hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases mem_rawSums.1 hy with ⟨a, ha, b, hb, hne, hy⟩
    have ha' : a * d ∈ scale d A := mem_scale.2 ⟨a, ha, rfl⟩
    have hb' : b * d ∈ scale d A := mem_scale.2 ⟨b, hb, rfl⟩
    have hne' : a * d ≠ b * d := by
      intro h
      exact hne (Int.eq_of_mul_eq_mul_right hd h)
    refine mem_rawSums.2 ⟨a * d, ha', b * d, hb', hne', ?_⟩
    calc
      y * d = (a + 2 * b) * d := by rw [hy]
      _ = a * d + (2 * b) * d := by rw [Int.add_mul]
      _ = a * d + 2 * (b * d) := by
        simp [Int.mul_assoc, Int.mul_comm]

theorem nodup_map_div {d : Int} (hd : d ≠ 0) {xs : List Int}
    (hn : xs.Nodup) (hsc : ∀ x ∈ xs, ∃ y : Int, x = y * d) :
    (xs.map fun x => x / d).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hnd : xs.Nodup := (List.nodup_cons.mp hn).2
    have hxnot : x ∉ xs := (List.nodup_cons.mp hn).1
    have hscx : ∃ y : Int, x = y * d := hsc x (by simp)
    have hscs : ∀ z ∈ xs, ∃ y : Int, z = y * d := fun z hz => hsc z (by simp [hz])
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.1 hmem with ⟨z, hz, hzx⟩
      rcases hscx with ⟨yx, rfl⟩
      rcases hscs z hz with ⟨yz, rfl⟩
      have hy : yz = yx := by
        have hxdiv : yx * d / d = yx := Int.mul_ediv_cancel yx hd
        have hzdiv : yz * d / d = yz := Int.mul_ediv_cancel yz hd
        omega
      have : yz * d = yx * d := by simp [hy]
      exact hxnot (this ▸ hz)
    · exact ih hnd hscs

theorem rcard_scale {d : Int} (hd : d ≠ 0) (A : List Int) :
    rcard (scale d A) = rcard A := by
  apply Nat.le_antisymm
  · have hpre : ∀ x ∈ rlist (scale d A), ∃ y : Int, x = y * d := by
      intro x hx
      rcases (raw_scale hd).1 ((mem_rlist).1 hx) with ⟨y, _, hxy⟩
      exact ⟨y, hxy⟩
    have hnodup := nodup_map_div hd (rlist_nodup (scale d A)) hpre
    have hsub : ∀ y ∈ (rlist (scale d A)).map (fun x => x / d), y ∈ rlist A := by
      intro y hy
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      rcases (raw_scale hd).1 ((mem_rlist).1 hx) with ⟨z, hz, hxz⟩
      have : x / d = z := by
        rw [hxz]
        exact Int.mul_ediv_cancel z hd
      simpa [this] using (mem_rlist).2 hz
    have hlen := length_le_of_nodup_subset hnodup hsub
    simpa [rcard] using hlen
  · let f := fun y : Int => y * d
    have hnodup : ((rlist A).map f).Nodup :=
      List.Pairwise.map f
        (fun a b hne heq => hne (Int.eq_of_mul_eq_mul_right hd heq))
        (rlist_nodup A)
    have hsub : ∀ y ∈ (rlist A).map f, y ∈ rlist (scale d A) := by
      intro y hy
      rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
      have hxraw : x ∈ rawSums A := (mem_rlist).1 hx
      exact (mem_rlist).2 ((raw_scale hd).2 ⟨x, hxraw, rfl⟩)
    have hlen := length_le_of_nodup_subset hnodup hsub
    simpa [rcard] using hlen

/-! ### Arithmetic progressions -/

/-- The progression `a, a+d, ..., a+(k-1)d`. -/
def progression (a d : Int) (k : Nat) : List Int :=
  (List.range k).map fun i => a + d * Int.ofNat i

theorem progression_zero_one (k : Nat) : progression 0 1 k = interval k := by
  simp [progression, interval]

theorem progression_scale (d : Int) (k : Nat) :
    progression 0 d k = scale d (interval k) := by
  simp [progression, scale, interval, Function.comp, Int.mul_comm]

theorem progression_shift (a d : Int) (k : Nat) :
    progression a d k = shift a (progression 0 d k) := by
  simp [progression, shift, Function.comp, Int.add_comm]

theorem rcard_progression {d : Int} (hd : d ≠ 0) {k : Nat} (hk : 4 ≤ k) :
    rcard (progression 0 d k) = 3 * k - 4 := by
  rw [progression_scale, rcard_scale hd, interval_rcard hk]

theorem rcard_progression_shift {a d : Int} (hd : d ≠ 0) {k : Nat} (hk : 4 ≤ k) :
    rcard (progression a d k) = 3 * k - 4 := by
  rw [progression_shift, rcard_shift, rcard_progression hd hk]

end RestrictedDilate
