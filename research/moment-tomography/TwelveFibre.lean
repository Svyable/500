import TwelvePlan
import TwelveLine

/-!
# Rigidity of one complete twelve-square report

The four nonzero disagreement words are an antichain. Moreover, for
each ordered pair of different words there are two positions whose
columns would have strictly nested nonempty supports. This cannot
happen because the same antichain governs the columns.
-/

namespace MomentTomography

private abbrev Word12 := Fin 12 → Bool

private def delta (p : Fin 4) : Word12 := fun j => hard12.base j ^^ hard12.alt p j

private def legal (w : Word12) := w = (fun _ => false) ∨ ∃ p, w = delta p

private theorem antichain : ∀ p q : Fin 4,
    (∀ j, delta p j = true → delta q j = true) → p = q := by decide +kernel

private theorem testPair : ∀ p q : Fin 4, p ≠ q → ∃ x y : Fin 12,
    delta p x = true ∧ delta q x = false ∧ delta q y = true ∧
    ∀ r, delta r x = true → delta r y = true := by decide +kernel

private theorem uniqueRow (D : Grid 12 12) (hr : ∀ i, legal (D i))
    (hc : ∀ j, legal (fun i => D i j)) {i k : Fin 12} {p q : Fin 4}
    (a : D i = delta p) (b : D k = delta q) : p = q := by
  by_contra ne
  obtain ⟨x,y,hx,hk,hy,hsub⟩ := testPair p q ne
  have sub (u : Fin 12) : D u x = true → D u y = true := by
    rcases hr u with h | ⟨r,h⟩
    · simp [h]
    · rw [h]
      exact hsub r
  rcases hc x with z | ⟨s,hs⟩
  · have e : D i x = false := congrFun z i
    simp [a, hx] at e
  rcases hc y with z | ⟨t,ht⟩
  · have e : D k y = false := congrFun z k
    simp [b, hy] at e
  have e : s = t := antichain s t (fun u => by
    rw [← hs, ← ht]
    exact sub u)
  have c : D k x = D k y := congrFun (hs.trans (e ▸ ht.symm)) k
  simp [b, hk, hy] at c

private theorem product_form (D : Grid 12 12) (hr : ∀ i, legal (D i))
    (hc : ∀ j, legal (fun i => D i j)) :
    D = (fun _ _ => false) ∨ ∃ s p, D = fun i j => delta s i && delta p j := by
  by_cases ht : ∃ i x, D i x = true
  · obtain ⟨i,x,h⟩ := ht
    rcases hr i with z | ⟨p,hp⟩
    · simp [z] at h
    rcases hc x with z | ⟨s,hs⟩
    · have e : D i x = false := congrFun z i
      simp [h] at e
    refine Or.inr ⟨s,p,?_⟩
    funext k j
    rw [← hs]
    change D k j = (D k x && delta p j)
    rcases hr k with z | ⟨q,hq⟩
    · simp [z]
    have e := uniqueRow D hr hc hp hq
    rw [hq, ← e, ← hp, h, Bool.true_and]
  · left
    funext i j
    exact Bool.eq_false_iff.mpr (fun h => ht ⟨i,j,h⟩)

private theorem legal_line (a : Bool) (v : Word12)
    (hz : ZeroMoments (fun j => bit (a ^^ hard12.base j) - bit (v j))) :
    legal (fun j => (a ^^ hard12.base j) ^^ v j) := by
  let w := fun j => a ^^ v j
  have hs : ZeroMoments (fun j => bit (hard12.base j) - bit (w j)) := by
    have eq : (fun j => bit (hard12.base j) - bit (w j)) =
        (fun j => (if a then (-1 : ℤ) else 1) * (bit (a ^^ hard12.base j) - bit (v j))) := by
      funext j
      unfold w
      cases a <;> cases hard12.base j <;> cases v j <;> decide
    rw [eq]
    exact moments_scale _ _ hz
  have eq : (fun j => (a ^^ hard12.base j) ^^ v j) = fun j => hard12.base j ^^ w j := by
    funext j
    unfold w
    cases a <;> cases hard12.base j <;> cases v j <;> rfl
  rw [eq]
  rcases classify_base12 w hs with e | ⟨p,e⟩
  · left
    funext j
    simp [e]
  · exact Or.inr ⟨p, by rw [e]; rfl⟩

/-- These seventeen images exhaust the fibre of the alternating background. -/
theorem full_report12 :
    SameReports (switchGrid hard12 hard12 none) = switchFamily12 := by
  funext P
  apply propext
  constructor
  · intro h
    let D : Grid 12 12 := fun i j => (hard12.base i ^^ hard12.base j) ^^ P i j
    have hr (i : Fin 12) : legal (D i) :=
      legal_line (hard12.base i) (P i) (h.1 i)
    have hc (j : Fin 12) : legal (fun i => D i j) := by
      have hz := h.2 j
      simp only [diff, switchGrid, Bool.xor_comm _ (hard12.base j)] at hz
      simpa only [D, Bool.xor_comm _ (hard12.base j)] using
        legal_line (hard12.base j) (fun i => P i j) hz
    have inv (i j : Fin 12) : ((hard12.base i ^^ hard12.base j) ^^ D i j) = P i j := by
      unfold D
      cases hard12.base i <;> cases hard12.base j <;> cases P i j <;> rfl
    rcases product_form D hr hc with e | ⟨s,p,e⟩
    · refine ⟨none, ?_⟩
      funext i j
      simpa only [e, switchGrid, Bool.xor_false] using inv i j
    · refine ⟨some (s,p), ?_⟩
      funext i j
      simpa only [e, switchGrid, delta] using inv i j
  · rintro ⟨t,rfl⟩
    exact switchGrid_reports _ _ t

/-- The fibre has one image per tag and no others. -/
theorem report12_cardinality :
    ∃ f : Fin 17 → {P // SameReports (switchGrid hard12 hard12 none) P},
      Function.Bijective f := by
  let T := Option (Fin 4 × Fin 4)
  let e : T ≃ Fin 17 := Fintype.equivFinOfCardEq (by decide)
  let f : T → {P // SameReports (switchGrid hard12 hard12 none) P} :=
    fun p => ⟨switchGrid hard12 hard12 p, switchGrid_reports _ _ p⟩
  refine ⟨f ∘ e.symm, ?_, ?_⟩
  · intro a b h
    exact e.symm.injective (switchGrid_injective hard12 hard12 (congrArg Subtype.val h))
  · rintro ⟨P,hP⟩
    rw [full_report12] at hP
    obtain ⟨p,h⟩ := hP
    refine ⟨e p, Subtype.ext ?_⟩
    simpa only [Function.comp_apply, e.symm_apply_apply, f] using h

/-- A fixed list of cells for just the specified report. -/
def FixedForReport12 (d : ℕ) : Prop :=
  ∃ q : Fin d → Fin 12 × Fin 12, ∀ P Q,
    SameReports (switchGrid hard12 hard12 none) P →
    SameReports (switchGrid hard12 hard12 none) Q →
    (∀ i, P (q i).1 (q i).2 = Q (q i).1 (q i).2) → P = Q

theorem adaptive_exact_report12 :
    Resolves 5 (SameReports (switchGrid hard12 hard12 none)) ∧
      ¬ Resolves 4 (SameReports (switchGrid hard12 hard12 none)) := by
  rw [full_report12]
  exact ⟨five_adaptive_switches, four_adaptive_switches_fail⟩

theorem fixed_six_report12 : FixedForReport12 6 := by
  unfold FixedForReport12
  rw [full_report12]
  exact six_fixed_switches

#print axioms full_report12
#print axioms report12_cardinality
#print axioms adaptive_exact_report12
#print axioms fixed_six_report12

end MomentTomography
