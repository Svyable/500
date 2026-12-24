import Selector

namespace Fixed

/-- Translating a tile and its complement in opposite directions preserves tiling. -/
theorem tiles_shift {T C : Int → Prop} (x : Int) (h : Tiles T C) :
    Tiles (fun w => T (w + x)) (fun u => C (u - x)) := by
  intro t
  obtain ⟨a,⟨ta,ca⟩,u⟩ := h t
  refine ⟨a - x,⟨?_,?_⟩,?_⟩
  · show T (a - x + x)
    rwa [show a - x + x = a by omega]
  · show C (t - (a - x) - x)
    rwa [show t - (a - x) - x = t - a by omega]
  rintro b ⟨tb,cb⟩
  have cb' : C (t - (b + x)) := by
    have : C (t - b - x) := cb
    rwa [show t - b - x = t - (b + x) by omega] at this
  have := u (b + x) ⟨tb,cb'⟩
  omega

/-- Translation does not change the group of periods. -/
theorem least_shift {C : Int → Prop} {P : Int} (x : Int) (h : Least C P) :
    Least (fun u => C (u - x)) P := by
  intro s
  rw [← h s]
  constructor
  · intro p t
    have := p (t + x)
    simp only at this
    rwa [show t + x + s - x = t + s by omega, show t + x - x = t by omega] at this
  · intro p t
    show C (t + s - x) ↔ C (t - x)
    rw [show t + s - x = t - x + s by omega]
    exact p _

/-- If a rule-realizing family is fixed, no tile is a translate of another one. -/
theorem translate_distinct {v : Nat} {T : Fin v → Int → Prop}
    (rule : ∀ K : (Fin v → Prop) → Prop, Down K →
      ∃ P : Int, 0 < P ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S))
    (i j : Fin v) (x : Int) (hx : ∀ w, T i w ↔ T j (w + x)) : i = j := by
  obtain ⟨P,_,test⟩ := rule (fun S => ∀ k, S k → i = k)
    (fun _ _ sub yes k hk => yes k (sub k hk))
  obtain ⟨C,least,tiles⟩ := (test (fun k => i = k) ⟨i,rfl⟩).mp (fun _ h => h)
  have ti := tiles i rfl
  have same : T i = fun w => T j (w + x) := funext fun w => propext (hx w)
  rw [same] at ti
  have tj := tiles_shift (-x) ti
  simp only [show ∀ w, w + -x + x = w by intro w; omega] at tj
  apply (test (fun k => j = k) ⟨j,rfl⟩).mpr _ j rfl
  refine ⟨_,least_shift (-x) least,?_⟩
  rintro k rfl
  exact tj

/-- The period selector with distinctness strengthened to distinctness up to translation. -/
theorem period_selector_translates {N : Nat} (h : 1 < N) (bad : ¬PrimePower N) (v : Nat) :
    ∃ (Q : Int) (T : Fin v → Int → Prop), 0 < Q ∧ (∀ i, Cardinality N (T i)) ∧
      (∀ i j (x : Int), (∀ w, T i w ↔ T j (w + x)) → i = j) ∧
      (∀ i, Tiles (T i) (fun x => (N:Int) ∣ x)) ∧
      ∀ K : (Fin v → Prop) → Prop, Down K →
        ∃ P : Int, 0 < P ∧ P ∣ Q ∧ ∀ S, (∃ i, S i) → (K S ↔ Spectrum T P S) := by
  obtain ⟨Q,T,q,card,_,lat,rule⟩ := period_selector h bad v
  refine ⟨Q,T,q,card,fun i j x hx => translate_distinct ?_ i j x hx,lat,rule⟩
  intro K down
  obtain ⟨P,p,_,r⟩ := rule K down
  exact ⟨P,p,r⟩

#print axioms period_selector_translates
end Fixed
