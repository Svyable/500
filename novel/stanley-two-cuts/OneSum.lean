import Init

/-!
Stanley #499, complete one- and two-edge decks.
Run `lean OneSum.lean` with the pinned toolchain.

The equations below are those of Singleton.lean, with the unused
outer bound removed. Support supplies the strict half-order bound.
This file can be replayed independently of the finite case proofs.
-/

namespace Fringe.OneSum
set_option maxHeartbeats 2000000

abbrev Table := Nat → Nat → Int

def col (d : Table) (b : Nat) : Nat → Int
  | 0 => 0
  | i+1 => col d b i + d (i+1) b

/-- d records differences in strict nesting counts, including leaves.
Only the upper triangle is used. -/
structure Kernel (n : Nat) (d : Table) : Prop where
  diag : ∀ i, d i i = 0
  mass : ∀ j, col d j (j-1) = 0
  split : ∀ a b, 1 ≤ a → a ≤ b → 2*(a+b) < n →
    d a (a+b) + d b (a+b) = d a b
  rim : ∀ a b c, 1 ≤ a → a ≤ b → b ≤ c → 2*c ≤ n → a+b+c = n →
    d a b + d a c + d b c = 0

/-- Nonleaf orders may have arbitrarily many representations of one total.
Doubles are free since the diagonal of a strict nesting table vanishes. -/
def OneTotal (s : Nat → Prop) (z : Nat) : Prop :=
  ∀ a b, 2 ≤ a → a < b → s a → s b → s (a+b) → a+b = z

variable {n z : Nat} {s : Nat → Prop} {d : Table}

def Support (n : Nat) (s : Nat → Prop) (d : Table) : Prop :=
  ∀ i j, 1 ≤ i → i < j → d i j ≠ 0 → s i ∧ s j ∧ 2*j < n

private theorem interior (h : Kernel n d) (hs : Support n s d)
    (one : OneTotal s z) {i j : Nat} (hi : 2 ≤ i) (ij : i+1 < j)
    (nz : d i j ≠ 0) : j = z := by
  obtain ⟨si,sj,hj⟩ := hs i j (by omega) (by omega) nz
  have aux : ∀ a b, 2 ≤ a → a ≤ b → a+b = j →
      (d a j ≠ 0 ∨ d b j ≠ 0) → j = z := by
    intro a b ha ab e ne
    have cut := h.split a b (by omega) ab (by omega)
    rw [e] at cut
    by_cases eq : a = b
    · subst b
      rw [h.diag] at cut
      omega
    have both : s a ∧ s b := by
      by_cases t : d a b = 0
      · exact ⟨(hs a j (by omega) (by omega) (by omega)).1,
               (hs b j (by omega) (by omega) (by omega)).1⟩
      have u := hs a b (by omega) (by omega) t
      exact ⟨u.1,u.2.1⟩
    exact e.symm.trans (one a b ha (by omega) both.1 both.2 (e.symm ▸ sj))
  by_cases l : i ≤ j-i
  · exact aux i (j-i) hi l (by omega) (.inl nz)
  · exact aux (j-i) i (by omega) (by omega) (by omega) (.inr nz)

/-- Pair reflected rows by telescoping the two partial sums. -/
private theorem ends (h : Kernel n d) {j : Nat} (hj : 3 ≤ j)
    (anti : ∀ a b, 2 ≤ a → 2 ≤ b → a+b = j → d a j + d b j = 0) :
    d 1 j + d (j-1) j = 0 := by
  have m := h.mass j
  rw [show j-1 = (j-2)+1 by omega, col] at m
  have middle : col d j (j-2) = col d j 1 := by
    have walk : ∀ k, 1 ≤ k → k ≤ j-2 →
        col d j k - col d j (j-1-k) = col d j 1 - col d j (j-2) := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro lo hi
        by_cases e : k = 0
        · subst k
          rw [show j-1-1 = j-2 by omega]
        have p := ih (by omega) (by omega)
        have q := anti (k+1) (j-1-k) (by omega) (by omega) (by omega)
        rw [show j-1-k = (j-1-(k+1))+1 by omega] at p q
        rw [col] at p
        rw [col]
        omega
    have w := walk (j-2) (by omega) (by omega)
    rw [show j-1-(j-2) = 1 by omega] at w
    omega
  rw [middle, show col d j 1 = 0 + d 1 j by rfl] at m
  rw [show j-1 = (j-2)+1 by omega]
  omega

private theorem leaf (h : Kernel n d) (hs : Support n s d)
    {j : Nat} (hj : 2 ≤ j) (step : 2*(1+j) < n → d 1 (1+j) + d j (1+j) = 0) :
    d 1 j = 0 := by
  apply Classical.byContradiction
  intro ne
  have small := (hs 1 j (by omega) (by omega) ne).2.2
  by_cases e : 2*(1+j) < n
  · exact ne ((h.split 1 j (by omega) (by omega) e).symm.trans (step e))
  by_cases t : n = 1+j+j
  · have := h.rim 1 j j (by omega) (by omega) (by omega) (by omega) t.symm
    have := h.diag j
    omega
  have := h.rim 1 j (j+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a : d 1 (j+1) = 0 := by
    apply Classical.byContradiction
    intro q
    have := (hs 1 (j+1) (by omega) (by omega) q).2.2
    omega
  have b : d j (j+1) = 0 := by
    apply Classical.byContradiction
    intro q
    have := (hs j (j+1) (by omega) (by omega) q).2.2
    omega
  omega

private theorem outside (h : Kernel n d) (hs : Support n s d)
    (one : OneTotal s z) {i j : Nat} (hi : 1 ≤ i) (ij : i < j) (ne : j ≠ z)
    (first : d 1 j = 0) : d i j = 0 := by
  by_cases e : i = 1
  · exact e.symm ▸ first
  have zero : ∀ a, 2 ≤ a → a+1 < j → d a j = 0 := by
    intro a ha aj
    exact Classical.byContradiction fun nz => ne (interior h hs one ha aj nz)
  by_cases t : i+1 < j
  · exact zero i (by omega) t
  have p := ends h (j := j) (by omega) (by
    intro a b ha hb eq
    rw [zero a ha (by omega),zero b hb (by omega)]
    rfl)
  rw [show j-1 = i by omega] at p
  omega

theorem recover (h : Kernel n d) (hs : Support n s d)
    (one : OneTotal s z) (i j : Nat) (hi : 1 ≤ i) (ij : i < j) : d i j = 0 := by
  have plain : ∀ k, 3 ≤ k → k ≠ z → d 1 k + d (k-1) k = 0 := by
    intro k hk ne
    apply ends h hk
    intro a b ha hb eq
    have zero : ∀ x, 2 ≤ x → x+1 < k → d x k = 0 := by
      intro x hx xk
      exact Classical.byContradiction fun nz => ne (interior h hs one hx xk nz)
    rw [zero a ha (by omega),zero b hb (by omega)]
    rfl
  have early : ∀ a b, 1 ≤ a → a < b → b+1 < z → d a b = 0 := by
    intro a b ha ab bz
    apply outside h hs one ha ab (by omega)
    apply leaf h hs (by omega)
    intro _
    simpa only [show 1+b-1 = b by omega] using plain (1+b) (by omega) (by omega)
  have anti : ∀ a b, 2 ≤ a → 2 ≤ b → a+b = z → 2*z < n → d a z + d b z = 0 := by
    have aux : ∀ a b, 2 ≤ a → a ≤ b → a+b = z → 2*z < n → d a z + d b z = 0 := by
      intro a b ha ab eq small
      have p := h.split a b (by omega) ab (by omega)
      rw [eq] at p
      by_cases e : a = b
      · subst b
        exact p.trans (h.diag a)
      exact p.trans (early a b (by omega) (by omega) (by omega))
    intro a b ha hb eq sm
    by_cases le : a ≤ b
    · exact aux a b ha le eq sm
    rw [Int.add_comm]
    exact aux b a hb (by omega) (by omega) sm
  have first : ∀ k, 2 ≤ k → d 1 k = 0 := by
    intro k hk
    apply leaf h hs hk
    intro sm
    have p : d 1 (1+k) + d (1+k-1) (1+k) = 0 := by
      by_cases e : 1+k = z
      · rw [e]
        exact ends h (by omega) fun a b ha hb eq => anti a b ha hb eq (by omega)
      exact plain _ (by omega) e
    simpa only [show 1+k-1 = k by omega] using p
  have out : ∀ a b, 1 ≤ a → a < b → b ≠ z → d a b = 0 :=
    fun _ _ ha ab ne => outside h hs one ha ab ne (first _ (by omega))
  by_cases e : j ≠ z
  · exact out i j hi ij e
  have je : j = z := by omega
  subst j
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Classical.byContradiction
    intro nz
    have sm := (hs i z hi ij nz).2.2
    have f := first z (by omega)
    have last := ends h (j := z) (by
      by_cases q : i = 1
      · subst i
        contradiction
      omega) (fun a b ha hb eq => anti a b ha hb eq sm)
    have ii : 2 ≤ i := by
      by_cases q : i = 1
      · subst i
        contradiction
      omega
    have iz : i+1 < z := by
      by_cases q : i = z-1
      · rw [q] at nz
        omega
      omega
    by_cases low : 2*(i+z) < n
    · have p := h.split i z hi (by omega) low
      rw [out i (i+z) hi (by omega) (by omega),
          out z (i+z) (by omega) (by omega) (by omega)] at p
      omega
    let k := n-(i+z)
    have hk : 1 ≤ k := by omega
    have sum : i+k+z = n := by omega
    by_cases high : z < k
    · have p := h.rim i z k hi (by omega) (by omega) (by omega) (by omega)
      rw [out i k hi (by omega) (by omega),out z k (by omega) high (by omega)] at p
      omega
    by_cases eq : k = z
    · have p := h.rim i z z hi (by omega) (by omega) (by omega) (by omega)
      rw [h.diag] at p
      omega
    have nk : d k z ≠ 0 := by
      by_cases le : i < k
      · have p := h.rim i k z hi (by omega) (by omega) (by omega) sum
        rw [out i k hi le eq] at p
        omega
      have p := h.rim k i z hk (by omega) (by omega) (by omega) (by omega)
      by_cases same : k = i
      · rw [same]
        exact nz
      rw [out k i hk (by omega) (by omega)] at p
      omega
    have big : 2 ≤ k := by
      by_cases q : k = 1
      · rw [q] at nk
        contradiction
      omega
    have gap : 2 ≤ z-k := by
      by_cases q : k = z-1
      · rw [q] at nk
        omega
      omega
    have p := anti (z-k) k gap big (by omega) sm
    have v := ih (z-k) (by omega) (by omega) (by omega)
    omega

/-- A whole interval of nonleaf orders is allowed, regardless of n. -/
theorem band {m : Nat} (h : Kernel n d) (hs : Support n s d)
    (range : ∀ a, 2 ≤ a → s a → m ≤ a ∧ a ≤ 2*m+1)
    (i j : Nat) (hi : 1 ≤ i) (ij : i < j) : d i j = 0 := by
  refine recover h hs (z := 2*m+1) ?_ i j hi ij
  intro a b ha ab sa _ sab
  have := range a ha sa
  have := range (a+b) (by omega) sab
  omega


/-- Two consecutive exceptional columns are harmless in the next wider band. -/
theorem band_wide {m : Nat} (hm : 2 ≤ m) (h : Kernel n d) (hs : Support n s d)
    (range : ∀ a, 2 ≤ a → s a → m ≤ a ∧ a ≤ 2*m+2)
    (i j : Nat) (hi : 1 ≤ i) (ij : i < j) : d i j = 0 := by
  have shape : ∀ a b, 2 ≤ a → a+1 < b → d a b ≠ 0 →
      (b = 2*m+1 ∧ (a = m ∨ a = m+1)) ∨
      (b = 2*m+2 ∧ (a = m ∨ a = m+2)) := by
    intro a b ha ab nz
    obtain ⟨sa,sb,sm⟩ := hs a b (by omega) (by omega) nz
    let c := b-a
    have hc : 2 ≤ c := by omega
    have eq : a+c = b := by omega
    have split : d a b + d c b = (if a ≤ c then d a c else d c a) := by
      split
      next le =>
        simpa only [eq] using h.split a c (by omega) le (by omega)
      next gt =>
        simpa only [Nat.add_comm c a, eq, Int.add_comm (d c b)] using
          h.split c a (by omega) (by omega) (by omega)
    have sc : s c := by
      by_cases ne : d c b ≠ 0
      · exact (hs c b (by omega) (by omega) ne).1
      by_cases le : a ≤ c
      · simp only [ite_eq_left le] at split
        have lt : a < c := by
          apply Classical.byContradiction
          intro hn
          have e : a = c := by omega
          simp only [e, h.diag] at split
          rw [e] at nz
          omega
        exact (hs a c (by omega) lt (by omega)).2.1
      · simp only [ite_eq_right le] at split
        exact (hs c a (by omega) (by omega) (by omega)).1
    have ra := range a ha sa
    have rc := range c hc sc
    have rb := range b (by omega) sb
    have ac : a ≠ c := by
      intro e
      simp only [e, Nat.le_refl, ite_true, h.diag] at split
      rw [e] at nz
      omega
    omega
  have anti : ∀ a b j, 2 ≤ a → 2 ≤ b → a+b=j → 2*j<n →
      d a j + d b j = 0 := by
    intro a b j ha hb e small
    apply Classical.byContradiction
    intro ne
    have hit : d a j ≠ 0 ∨ d b j ≠ 0 := by omega
    have near : j ≤ 2*m+2 := by
      rcases hit with nz|nz
      · have t := shape a j ha (by omega) nz
        omega
      · have t := shape b j hb (by omega) nz
        omega
    have z : ∀ u v, 2 ≤ u → u ≤ v → u+v=j → d u v = 0 := by
      intro u v hu uv es
      by_cases ee : u=v
      · subst v
        exact h.diag _
      by_cases nz : d u v ≠ 0
      · have ru := range u hu (hs u v (by omega) (by omega) nz).1
        by_cases gap : u+1<v
        · have t := shape u v hu gap nz
          omega
        · -- A near-diagonal entry might be an end; here its column is small.
          have pair := ends h (j := v) (by omega) (by
            intro x y hx hy ex
            have zz : ∀ t, 2 ≤ t → t+1<v → d t v=0 := by
              intro t ht tv
              apply Classical.byContradiction
              intro nn
              have ss := shape t v ht tv nn
              omega
            rw [zz x hx (by omega), zz y hy (by omega)]
            rfl)
          have lf : d 1 v = 0 := by
            apply leaf h hs (by omega)
            intro _
            have pair' := ends h (j := 1+v) (by omega) (by
              intro x y hx hy ex
              have zz : ∀ t, 2 ≤ t → t+1<1+v → d t (1+v)=0 := by
                intro t ht tv
                apply Classical.byContradiction
                intro nn
                have ss := shape t (1+v) ht tv nn
                omega
              rw [zz x hx (by omega), zz y hy (by omega)]
              rfl)
            simpa only [show 1+v-1=v by omega] using pair'
          rw [show v-1=u by omega, lf] at pair
          omega
      · exact Classical.byContradiction nz
    by_cases le : a ≤ b
    · have t := h.split a b (by omega) le (by omega)
      rw [e,z a b ha le e] at t
      exact ne t
    · have t := h.split b a (by omega) (by omega) (by omega)
      rw [Nat.add_comm b a,e,z b a hb (by omega) (by omega),Int.add_comm] at t
      exact ne t
  have ep : ∀ j, 3 ≤ j → d 1 j + d (j-1) j = 0 := by
    intro j hj
    apply ends h hj
    intro a b ha hb e
    by_cases lt : 2*j<n
    · exact anti a b j ha hb e lt
    · have zz : ∀ u, 1 ≤ u → u<j → d u j=0 := by
        intro u hu uj
        apply Classical.byContradiction
        intro ne
        have := (hs u j hu uj ne).2.2
        omega
      rw [zz a (by omega) (by omega), zz b (by omega) (by omega)]
      rfl
  have lf : ∀ v, 2 ≤ v → d 1 v = 0 := by
    intro v hv
    apply leaf h hs hv
    intro _
    simpa only [show 1+v-1=v by omega] using ep (1+v) (by omega)
  have allShape : ∀ a b, 1 ≤ a → a<b → d a b≠0 →
      (b = 2*m+1 ∧ (a = m ∨ a = m+1)) ∨
      (b = 2*m+2 ∧ (a = m ∨ a = m+2)) := by
    intro a b ha ab ne
    by_cases hf : a=1
    · subst a
      exact False.elim (ne (lf b (by omega)))
    by_cases hl : a+1=b
    · have p := ep b (by omega)
      rw [lf b (by omega), show b-1=a by omega] at p
      omega
    exact shape a b (by omega) (by omega) ne
  apply Classical.byContradiction
  intro nz
  have sm := (hs i j hi ij nz).2.2
  have someTop : ∃ j, (j = 2*m+1 ∨ j = 2*m+2) ∧ d m j ≠ 0 := by
    refine ⟨j, ?_, ?_⟩
    · have := allShape i j hi ij nz
      omega
    · by_cases e : i=m
      · rwa [e] at nz
      · have a := allShape i j hi ij nz
        have p := anti m i j (by omega) (by omega) (by omega) sm
        omega
  have transport : ∀ u v, 1 ≤ u → u<v → d u v≠0 →
      ∃ w, 1 ≤ w ∧ u+v+w=n ∧ (d (min u w) (max u w) ≠ 0 ∨
        d (min v w) (max v w) ≠ 0) := by
    intro u v hu uv nn
    have hv := (hs u v hu uv nn).2.2
    by_cases small : 2*(u+v)<n
    · have s := h.split u v hu (by omega) small
      have zero : ∀ t, 1 ≤ t → t<u+v → d t (u+v)=0 := by
        intro t ht hh
        apply Classical.byContradiction
        intro ne
        have s₁ := allShape t (u+v) ht hh ne
        have s₂ := allShape u v hu uv nn
        omega
      rw [zero u hu (by omega), zero v (by omega) (by omega)] at s
      omega
    let w := n-(u+v)
    have sw : u+v+w=n := by omega
    have hw : 1 ≤ w := by omega
    refine ⟨w,hw,sw,?_⟩
    by_cases wv : v ≤ w
    · have p := h.rim u v w hu (by omega) wv (by omega) sw
      simp only [Nat.min_eq_left (show u≤w by omega), Nat.max_eq_right (show u≤w by omega),
        Nat.min_eq_left wv, Nat.max_eq_right wv]
      omega
    · by_cases uw : u ≤ w
      · have p := h.rim u w v hu uw (by omega) (by omega) (by omega)
        simp only [Nat.min_eq_left uw, Nat.max_eq_right uw,
          Nat.min_eq_right (show w≤v by omega), Nat.max_eq_left (show w≤v by omega)]
        omega
      · have p := h.rim w u v hw (by omega) (by omega) (by omega) (by omega)
        simp only [Nat.min_eq_right (show w≤u by omega), Nat.max_eq_left (show w≤u by omega),
          Nat.min_eq_right (show w≤v by omega), Nat.max_eq_left (show w≤v by omega)]
        omega
  have sortedShape : ∀ u w, 1 ≤ u → 1 ≤ w → d (min u w) (max u w) ≠ 0 →
      (max u w = 2*m+1 ∧ (min u w = m ∨ min u w = m+1)) ∨
      (max u w = 2*m+2 ∧ (min u w = m ∨ min u w = m+2)) := by
    intro u w hu hw ne
    apply allShape _ _ (by omega) _ ne
    by_cases e : u=w
    · subst w
      simp [h.diag] at ne
    · omega
  obtain ⟨v,vs,nn⟩ := someTop
  obtain ⟨w,hw,ww,hit⟩ := transport m v (by omega) (by omega) nn
  have smv := (hs m v (by omega) (by omega) nn).2.2
  have unequal : w ≠ v := by
    intro same
    have r := h.rim m v v (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h.diag] at r
    omega
  have wOther : w = 2*m+1 ∧ v = 2*m+2 ∨ w = 2*m+2 ∧ v = 2*m+1 := by
    rcases hit with hit|hit
    · have := sortedShape m w (by omega) hw hit
      omega
    · have := sortedShape v w (by omega) hw hit
      omega
  have nval : n=5*m+3 := by omega
  have smlo : 2*(2*m+1)<n := by omega
  have low : d m (2*m+1)≠0 := by
    by_cases e : v=2*m+1
    · rwa [e] at nn
    · rcases hit with hit|hit
      · have t : w=2*m+1 := by omega
        simpa [t, Nat.min_eq_left (show m≤2*m+1 by omega),
          Nat.max_eq_right (show m≤2*m+1 by omega)] using hit
      · have := sortedShape v w (by omega) hw hit
        omega
  have next := anti m (m+1) (2*m+1) (by omega) (by omega) (by omega) smlo
  have hnext : d (m+1) (2*m+1) ≠ 0 := by omega
  -- The rim is now a repeated outer size, so its two entries cancel only at zero.
  have last := h.rim (m+1) (2*m+1) (2*m+1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [h.diag] at last
  omega

end Fringe.OneSum
#print axioms Fringe.OneSum.recover
#print axioms Fringe.OneSum.band
#print axioms Fringe.OneSum.band_wide

/-!
## Overlapping triples in the complete two-cut deck

Use the unique-centroid reduction of SINGLETON.md, with s the set of
fringe orders including leaves. Compare two trees with identical one-
and two-edge decks. A nonzero difference of nesting counts requires both
orders in the common census and an outer size strictly below half the
tree order. Thus Support holds. The theorem recovers all nesting counts.
The repeated-star condition in README.md then suffices to recover the tree.

Here is the mechanism. A change away from the two ends of column j
forces a split of j into *distinct* supported nonleaf orders. Consequently
only column z can have interior changes. Elsewhere column mass cancels
the two ends. Splitting off a leaf then kills the first row except
possibly at z-1. For interior splits a+b=z with a ≤ b, the right side
d(a,b) already vanishes since b ≤ z-2. Thus the interior of column z is
antisymmetric. Its ends also cancel, removing the exception at z-1.

Only column z remains. A nonzero row i there forces a nonzero row
k=n-z-i by the rim equation (a split or a larger third part would
give zero). Reflection inside the column forces row z-k=i-(n-2z),
strictly smaller. This contradicts minimality.

For m ≥ 4 make a single branch of size 2m+1 with a spine of orders
2m+1, 2m, ..., m, ending in a star. Add 3m-1 leaves to the centroid,
giving n=5m+1. The centroid is unique. For every integer 0 ≤ t < m/2
the triple (m+t,2m-t,2m+1) is supported and sums to n. All the intervals
[middle,largest] overlap. Only leaves repeat. The band theorem applies
to this family and also allows arbitrary multiplicities for nesting
recovery. The tree interpretation uses the paper reduction. Lean checks
the inversion and the band corollary.

Singletons really matter even inside the band. For m ≥ 2 take n=3m+3.
In one tree use a branch of order m+2 containing a star of order m+1
as its only child, alongside a star of order m. In the other use a
branch of order m+1 containing a star of order m as its only child,
alongside a star of order m+2. Fill the remaining places with leaves
at the centroid. Both have the same three nonleaf orders. Each has
exactly two disjoint pairs of nonleaf edges, both giving (m,m+1,m+2).
The nested pair creates a singleton in each tree. Hence the reduced
decks coincide, yet the nesting tables differ. The complete decks
must differ by the result above.
-/
