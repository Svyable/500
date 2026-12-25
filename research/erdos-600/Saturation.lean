import Std

namespace Erdos600.Saturation
variable {E : Type} [DecidableEq E]

/-- A triangle ledger lists each triangle by its three undirected edges.
A graph consumer uses the distinct unordered edge and triangle lists. -/
def pages (T : List (List E)) (e : E) : List (List E) :=
  T.filter (fun t => decide (e ∈ t))

def after (T : List (List E)) (D : List E) (e : E) : List (List E) :=
  (pages T e).filter (fun t => t.all (fun x => decide (x ∉ D)))

def saturated (U : List E) (T : List (List E)) (r : Nat) : List E :=
  U.filter (fun e => decide ((pages T e).length = r))

/-- Every surviving edge is covered and has at most the stated number of pages. -/
def Valid (U : List E) (T : List (List E)) (D : List E) (r : Nat) : Prop :=
  ∀ e ∈ U, e ∉ D → 0 < (after T D e).length ∧ (after T D e).length ≤ r

def chargeOne (T : List (List E)) (d : E) : List E :=
  d :: (pages T d).flatMap (fun t => t.erase d)

def charge (T : List (List E)) (D : List E) : List E :=
  D.flatMap (chargeOne T)

private theorem mem_pages {T : List (List E)} {e : E} {t : List E} :
    t ∈ pages T e ↔ t ∈ T ∧ e ∈ t := by
  simp [pages]

private theorem mem_after {T : List (List E)} {D : List E} {e : E} {t : List E} :
    t ∈ after T D e ↔ t ∈ T ∧ e ∈ t ∧ ∀ x ∈ t, x ∉ D := by
  simp [after, mem_pages, and_assoc]

private theorem mem_sat {U : List E} {T : List (List E)} {r : Nat} {e : E} :
    e ∈ saturated U T r ↔ e ∈ U ∧ (pages T e).length = r := by
  simp [saturated]

private theorem length_subset {L M : List E} (nd : L.Nodup)
    (h : ∀ x ∈ L, x ∈ M) : L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons a L ih =>
    have hd := List.nodup_cons.mp nd
    have hm := h a (by simp)
    have hh : ∀ x ∈ L, x ∈ M.erase a := by
      intro x hx
      have ne : x ≠ a := fun eq => hd.1 (eq ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (h x (by simp [hx]))
    have hi := ih hd.2 hh
    rw [List.length_erase_of_mem hm] at hi
    have hp := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

private theorem flatMap_bound {A B : Type} {L : List A} (f : A → List B) (c : Nat)
    (bh : ∀ a ∈ L, (f a).length ≤ c) : (L.flatMap f).length ≤ c * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := bh a (by simp)
    have hb := ih (fun x hx => bh x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

private theorem charge_self {T : List (List E)} {D : List E} {d : E} (hd : d ∈ D) :
    d ∈ charge T D := by
  exact List.mem_flatMap.mpr ⟨d, hd, by simp [chargeOne]⟩

private theorem charge_triangle {T : List (List E)} {D t : List E} {d e : E}
    (hd : d ∈ D) (ht : t ∈ T) (hdt : d ∈ t) (het : e ∈ t) :
    e ∈ charge T D := by
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, ?_⟩
  by_cases he : e = d
  · simp [chargeOne, he]
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨t, mem_pages.mpr ⟨ht, hdt⟩, (List.mem_erase_of_ne he).mpr het⟩)

theorem charge_bound {T : List (List E)} {D : List E} {r : Nat}
    (tri : ∀ t ∈ T, t.length = 3)
    (cap : ∀ d ∈ D, (pages T d).length ≤ r) :
    (charge T D).length ≤ (2*r+1)*D.length := by
  apply flatMap_bound
  intro d hd
  have two : ∀ t ∈ pages T d, (t.erase d).length ≤ 2 := by
    intro t ht
    obtain ⟨hT, hdt⟩ := mem_pages.mp ht
    rw [List.length_erase_of_mem hdt, tri t hT]
    <;> omega
  have h := flatMap_bound (fun t : List E => t.erase d) 2 two
  have cr := cap d hd
  simp only [chargeOne, List.length_cons]
  omega

private theorem after_eq_of_not_charge {T : List (List E)} {D : List E} {e : E}
    (he : e ∉ charge T D) :
    after T D e = pages T e := by
  unfold after
  apply List.filter_eq_self.mpr
  intro t ht
  apply List.all_eq_true.mpr
  intro d hd
  -- The Boolean predicate is true precisely when no deleted edge occurs.
  exact decide_eq_true (fun hD => he (charge_triangle hD (mem_pages.mp ht).1 hd
    (mem_pages.mp ht).2))

/-- Every repair pays for each formerly saturated edge via itself or one destroyed triangle. -/
theorem repair_lower {U D : List E} {T : List (List E)} {r : Nat}
    (hr : 1 ≤ r) (nodup : U.Nodup)
    (tri : ∀ t ∈ T, t.length = 3)
    (cap : ∀ e ∈ U, (pages T e).length ≤ r)
    (sub : ∀ e ∈ D, e ∈ U)
    (valid : Valid U T D (r-1)) :
    (saturated U T r).length ≤ (2*r+1)*D.length := by
  have hsub : ∀ e ∈ saturated U T r, e ∈ charge T D := by
    intro e he
    apply Classical.byContradiction
    intro h
    have hn : e ∉ D := fun hd => h (charge_self hd)
    have hv := (valid e (mem_sat.mp he).1 hn).2
    rw [after_eq_of_not_charge h, (mem_sat.mp he).2] at hv
    omega
  have hn : (saturated U T r).Nodup := List.filter_sublist.nodup nodup
  exact Nat.le_trans (length_subset hn hsub) (charge_bound tri (fun e he => cap e (sub e he)))

/-- Canonical repair: delete saturated edges and then delete only uncovered edges. -/
def repair (U : List E) (T : List (List E)) (r : Nat) : List E :=
  let S := saturated U T r
  U.filter (fun e => decide (e ∈ S ∨ (after T S e).length = 0))

private theorem mem_repair {U : List E} {T : List (List E)} {r : Nat} {e : E} :
    e ∈ repair U T r ↔ e ∈ U ∧
      (e ∈ saturated U T r ∨ (after T (saturated U T r) e).length = 0) := by
  simp [repair]

theorem repair_upper {U : List E} {T : List (List E)} {r : Nat}
    (nodup : U.Nodup) (tri : ∀ t ∈ T, t.length = 3)
    (covered : ∀ e ∈ U, 0 < (pages T e).length)
    (cap : ∀ e ∈ U, (pages T e).length ≤ r) :
    (repair U T r).length ≤ (2*r+1)*(saturated U T r).length := by
  have hsub : ∀ e ∈ repair U T r, e ∈ charge T (saturated U T r) := by
    intro e he
    obtain ⟨hU, hs | hzero⟩ := mem_repair.mp he
    · exact charge_self hs
    · apply Classical.byContradiction
      intro hn
      rw [after_eq_of_not_charge hn] at hzero
      have hv := covered e hU
      omega
  have hn : (repair U T r).Nodup := nodup.filter _
  exact Nat.le_trans (length_subset hn hsub)
    (charge_bound tri (fun e he => cap e (mem_sat.mp he).1))

/-- Removing uncovered edges cannot destroy any surviving triangle. -/
theorem repair_valid {U : List E} {T : List (List E)} {r : Nat}
    (cap : ∀ e ∈ U, (pages T e).length ≤ r) :
    Valid U T (repair U T r) (r-1) := by
  intro e he hnot
  have hS : e ∉ saturated U T r := fun hs => hnot (mem_repair.mpr ⟨he, .inl hs⟩)
  have hn : (after T (saturated U T r) e).length ≠ 0 :=
    fun z => hnot (mem_repair.mpr ⟨he, .inr z⟩)
  have hpos : 0 < (after T (saturated U T r) e).length := by omega
  obtain ⟨t, ht⟩ := List.length_pos_iff_exists_mem.mp hpos
  obtain ⟨hT, hte, clear⟩ := mem_after.mp ht
  have hs : ∀ x ∈ t, x ∉ repair U T r := by
    intro x hx hxD
    rcases (mem_repair.mp hxD).2 with hxS | hxzero
    · exact clear x hx hxS
    · have hxt : t ∈ after T (saturated U T r) x :=
        mem_after.mpr ⟨hT, hx, clear⟩
      have hp := List.length_pos_of_mem hxt
      omega
  have mem : t ∈ after T (repair U T r) e := mem_after.mpr ⟨hT, hte, hs⟩
  have orig := cap e he
  have noeq : (pages T e).length ≠ r := fun h => hS (mem_sat.mpr ⟨he,h⟩)
  have ub := List.length_filter_le
    (fun t : List E => t.all (fun x => decide (x ∉ repair U T r))) (pages T e)
  have lower := List.length_pos_of_mem mem
  exact ⟨lower, by unfold after; omega⟩

/-- The two-sided deletion repair criterion, stated without division or asymptotics. -/
theorem repair_criterion {U : List E} {T : List (List E)} {r : Nat}
    (hr : 1 ≤ r) (nd : U.Nodup) (tri : ∀ t ∈ T, t.length = 3)
    (edges : ∀ t ∈ T, ∀ x ∈ t, x ∈ U)
    (covered : ∀ e ∈ U, 0 < (pages T e).length)
    (cap : ∀ e ∈ U, (pages T e).length ≤ r) :
    (∀ D : List E, (∀ e ∈ D, e ∈ U) → Valid U T D (r-1) →
      (saturated U T r).length ≤ (2*r+1)*D.length) ∧
    (∃ D : List E, (∀ e ∈ D, e ∈ U) ∧ Valid U T D (r-1) ∧
      D.length ≤ (2*r+1)*(saturated U T r).length) := by
  refine ⟨fun D sub h => repair_lower hr nd tri cap sub h,
    ⟨repair U T r, fun e h => (mem_repair.mp h).1, repair_valid cap,
      repair_upper nd tri covered cap⟩⟩

-- K4 in the undirected edge vocabulary: four distinct triangles, six edges.
def k4edges : List (Fin 4 × Fin 4) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def k4triangles : List (List (Fin 4 × Fin 4)) :=
  [[(0,1),(0,2),(1,2)],[(0,1),(0,3),(1,3)],
   [(0,2),(0,3),(2,3)],[(1,2),(1,3),(2,3)]]

theorem k4_graph_consumer : ∀ x y : Fin 4, x < y →
    (pages k4triangles (x,y)).length =
      (([0,1,2,3] : List (Fin 4)).filter (fun z => decide (z ≠ x ∧ z ≠ y))).length := by
  decide

theorem k4_saturation : (saturated k4edges k4triangles 2).length = 6 := by decide

theorem k4_no_free_repair (D : List (Fin 4 × Fin 4))
    (sub : ∀ e ∈ D, e ∈ k4edges) (ok : Valid k4edges k4triangles D 1) :
    2 ≤ D.length := by
  have nd : k4edges.Nodup := by decide
  have tri : ∀ t ∈ k4triangles, t.length = 3 := by
    intro t ht
    simp [k4triangles] at ht
    rcases ht with h | h | h | h <;> simp [h]
  have cap : ∀ e ∈ k4edges, (pages k4triangles e).length ≤ 2 := by
    intro e he
    simp [k4edges] at he
    rcases he with h | h | h | h | h | h <;> rw [h] <;> decide
  have h := repair_lower (r := 2) (by decide) nd tri cap sub ok
  rw [k4_saturation] at h
  omega

#print axioms repair_lower
#print axioms repair_upper
#print axioms repair_valid
#print axioms repair_criterion
#print axioms k4_graph_consumer
#print axioms k4_saturation
#print axioms k4_no_free_repair
end Erdos600.Saturation
