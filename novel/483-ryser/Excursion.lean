import Overlap
import Nine

namespace Ryser.Exchange
variable {n d : Nat} {L : Square n} {p q t : Order n} {s i j k x y : Fin n}

/-- No target or distance condition on intermediate states. -/
inductive Reach (L : Square n) (p : Order n) : Order n → Prop
  | start : Reach L p p
  | step {q : Order n} (prev : Reach L p q) (i j : Fin n) (ne : i ≠ j)
      (cap : (holes L (swap q i j)).length ≤ 2) : Reach L p (swap q i j)

structure Stranded (L : Square n) (p : Order n) : Prop where
  valid : Valid p
  cap : (holes L p).length ≤ 2
  fail : ∀ m, ¬ Repair L p m

theorem Stranded.walk (h : Stranded L p) (r : Reach L p q) : Stranded L q := by
  induction r with
  | start => exact h
  | step _ i j ne cap ih =>
    exact ⟨swap_valid ih.valid i j,cap,fun m a =>
      ih.fail (m+1) (.step ih.valid ih.cap i j ne a)⟩

def Floor (L : Square n) (p : Order n) (d : Nat) :=
  ∀ q, Reach L p q → ∀ t, Transversal L (cols t) → d ≤ (diff q t).length

private theorem lower (b : Floor L p d) (r : Reach L p q)
    (tr : Transversal L (cols t)) (a c : Fin n)
    (ok : (holes L (swap q a c)).length ≤ 2) :
    d ≤ (diff (swap q a c) t).length := by
  by_cases ne : a = c
  · subst c
    have e : swap q a a = q := by funext z; by_cases za : z = a <;> simp [swap,za]
    rw [e]
    exact b _ r _ tr
  exact b _ (.step r a c ne ok) _ tr

theorem floor_lock (h : Stranded L p) (b : Floor L p d) (r : Reach L p q)
    (tr : Transversal L (cols t)) (atMin : (diff q t).length ≤ d) : Locked L q t := by
  refine ⟨fun w => Reach L p w ∧ (diff w t).length ≤ d,?_,r,atMin⟩
  constructor
  · exact fun _ e => (h.walk e.1).valid
  · exact fun _ e z => (h.walk e.1).fail 0 (.done (all_hit (h.walk e.1).valid z))
  · exact fun _ e => (h.walk e.1).cap
  · exact fun _ e a c ok => Nat.le_trans e.2 (lower b e.1 tr a c ok)
  · intro w e a c ok le
    by_cases ne : a = c
    · subst c
      have same : swap w a a = w := by funext z; by_cases za : z = a <;> simp [swap,za]
      rwa [same]
    exact ⟨.step e.1 a c ne ok,Nat.le_trans le e.2⟩

theorem global_minimum (h : Stranded L p) (tr : Transversal L (cols t)) :
    ∃ m, 6 ≤ m ∧ Floor L p m ∧ ∃ w u, Reach L p w ∧ Transversal L (cols u) ∧
      (diff w u).length = m ∧ (holes L w).length = 2 := by
  suffices ∀ a, ∀ w u, Reach L p w → Transversal L (cols u) → (diff w u).length = a →
      ∃ m, 6 ≤ m ∧ Floor L p m ∧ ∃ w u, Reach L p w ∧ Transversal L (cols u) ∧
        (diff w u).length = m ∧ (holes L w).length = 2 from this _ p t .start tr rfl
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro w u r tu eq
    by_cases b : Floor L p a
    · obtain ⟨two,dist⟩ := (floor_lock h b r tu (by omega)).size tu
      exact ⟨a,by omega,b,w,u,r,tu,eq,two⟩
    apply Classical.byContradiction
    intro no
    apply b
    intro v rv z tz
    exact Nat.le_of_not_lt fun lt => no (ih _ lt v z rv tz rfl)

/-- One above the minimum, each request and both adjacent edges protect
    their rows, even if a different target realized the minimum. -/
theorem halo (h : Stranded L p) (b : Floor L p d) (r : Reach L p q)
    (tr : Transversal L (cols t)) (one : (holes L q).length = 1)
    (near : (diff q t).length ≤ d + 1) (f : Fix L q t s i j) :
    Single L q i ∧ Single L q j ∧ ∀ k, Neighbor q t i j k → Single L q k := by
  have v := (h.walk r).valid
  have dec := less f.left f.right f.src
  have hs : holes L q = [s] := by
    obtain ⟨a,e⟩ := List.length_eq_one_iff.mp one
    have m := f.miss
    rw [e,List.mem_singleton] at m
    rwa [m]
  have rr := r.step i j f.ne (f.first hs)
  have two := ((floor_lock h b rr tr (by omega)).size tr).1
  have no : ¬ Spare L q i j := by
    intro sp
    have := spare_install f sp
    omega
  refine ⟨fun z e => Classical.byContradiction fun ne => no ⟨i,z,.inl rfl,ne,e⟩,
    fun z e => Classical.byContradiction fun ne => no ⟨j,z,.inr rfl,ne,e⟩,?_⟩
  intro l edge z eq
  apply Classical.byContradiction
  intro ne
  have cap := triple_bound f hs edge ⟨l,z,by simp,ne,eq⟩
  have := lower b rr tr j l cap
  have := next_drop v (diag_perm.mp tr).1 f edge
  omega

theorem anchor (h : Stranded L p) (r : Reach L p q) (tr : Transversal L (cols t))
    (one : (holes L q).length = 1) (near : (diff q t).length ≤ 7)
    (xy : x ≠ y) (eq : sym L q x = sym L q y) :
    (q x = t x ↔ q y ≠ t y) := by
  constructor
  · intro ex ey
    apply xy
    apply inj (f := sym L t) (diag_perm.mp tr).2
    simpa [sym,ex,ey] using eq
  intro ey
  apply Classical.byContradiction
  intro ex
  exact (h.walk r).fail 6 (internal_seven (h.walk r).valid tr one near
    (in_diff.mpr ex) (in_diff.mpr ey) xy eq)

/-- After installation, both displaced symbols demand protected pairs.
    All such pairs avoid the donor and both copies of the old duplicate,
    simultaneously for every minimizing target. -/
theorem protected_overlap (h : Stranded L p) (b : Floor L p d) (r : Reach L p q)
    (tr : Transversal L (cols t)) (one : holes L q = [s])
    (near : (diff q t).length ≤ d + 1) (f : Fix L q t s i j)
    (xy : x ≠ y) (eq : sym L q x = sym L q y) :
    let w := swap q i j
    (diff w t).length = d ∧ (holes L w).Perm [sym L q i,sym L q j] ∧
    ∀ u, Transversal L (cols u) → (diff w u).length ≤ d →
      ∀ a, a ∈ [sym L q i,sym L q j] → ∃ c e, Fix L w u a c e ∧
        ∀ z, z = c ∨ z = e → Single L w z ∧ z ∉ [j,x,y] := by
  let w := swap q i j
  have rw' := r.step i j f.ne (f.first one)
  have drop := less f.left f.right f.src
  have lb := b _ rw' _ tr
  have two := ((floor_lock h b rw' tr (by omega)).size tr).1
  have sub : holes L w ⊆ [sym L q i,sym L q j] := by
    intro a ha
    have := f.loss ha
    simp [one] at this
    simpa using this
  have pm := Ryser.full (hdnd L w) sub two
  have g := halo h b r tr (by simp [one]) near f
  have avoid {a l} (ne : a ≠ l) (e : sym L q a = sym L q l) : a ≠ i ∧ a ≠ j := by
    constructor
    · rintro rfl; exact ne (g.1 l e).symm
    · rintro rfl; exact ne (g.2.1 l e).symm
  obtain ⟨xi,xj⟩ := avoid xy eq
  obtain ⟨yi,yj⟩ := avoid (Ne.symm xy) eq.symm
  have free := partners f one two xi xj yi yj xy eq
  have dup : sym L w x = sym L w y := by simpa [w,sym,swap,xi,xj,yi,yj] using eq
  refine ⟨Nat.le_antisymm (by omega) lb,pm,?_⟩
  intro u tu bu a ha
  obtain ⟨c,e,req⟩ := chooseFix (h.walk rw').valid tu (s := a) (pm.symm.subset ha)
  obtain ⟨gc,ge⟩ := guarded (floor_lock h b rw' tu bu) req
  refine ⟨c,e,req,?_⟩
  intro z hz
  have single : Single L w z := by rcases hz with rfl | rfl; exact gc; exact ge
  refine ⟨single,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl | rfl | rfl)
  · obtain ⟨l,lj,_,el⟩ := free _ (present L w z)
    exact lj (single l el.symm)
  · exact xy (single y dup).symm
  · exact xy (single x dup.symm)

def alternate : Order 9 := swap (swap (swap id 0 6) 0 2) 0 3

theorem retarget : ¬ Descent nine goal9 id ∧ Transversal nine (cols alternate) ∧
    (diff id alternate).length = 4 ∧ Descent nine alternate id := by
  have v := nine_obstruction.2.2.1
  exact ⟨nine_obstruction.2.2.2.2.2,nine_escape.2.2.2.2,by decide +kernel,
    .step v (by decide +kernel) 0 6 (by decide) (by decide +kernel)
      (.step (swap_valid v _ _) (by decide +kernel) 0 2 (by decide) (by decide +kernel)
        (.step (swap_valid (swap_valid v _ _) _ _) (by decide +kernel) 0 3 (by decide)
          (by decide +kernel) (.done nine_escape.2.2.2.2)))⟩
end Ryser.Exchange
