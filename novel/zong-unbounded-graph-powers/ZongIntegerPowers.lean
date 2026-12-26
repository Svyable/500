import ZongIntegerBridge

/-! Actual integer graph powers via native Cartesian Finset images and the
integer separator. This does not re-prove the donor's tensor obstruction. -/

open Finset IntGHZ ZongIntegerBridge

namespace ZongIntegerPowers

theorem word_image_card {A B : Type*} [DecidableEq B] (G : Finset A) (p : A → B) (k : ℕ) :
    ((Fintype.piFinset (fun _ : Fin k => G)).image (fun w i => p (w i))).card =
      (G.image p).card^k := by
  rw [← Fintype.piFinset_image (fun _ : Fin k => p) (fun _ => G), Fintype.card_piFinset_const]

/-- All four image cardinalities are powered exactly for the same integer graph.
Use one common additive separator on their union. -/
theorem tensor_graph (G : Finset (ℤ × ℤ)) (k : ℕ) :
    ∃ H : Finset (ℤ × ℤ),
      (H.image Prod.fst).card = (G.image Prod.fst).card^k ∧
      (H.image Prod.snd).card = (G.image Prod.snd).card^k ∧
      (H.image (fun p => p.1+p.2)).card = (G.image (fun p => p.1+p.2)).card^k ∧
      differences H = differences G ^ k := by
  classical
  let W := Fintype.piFinset (fun _ : Fin k => G)
  let X (w : Fin k → ℤ × ℤ) : Vec (Fin k) := fun i => (w i).1
  let Y (w : Fin k → ℤ × ℤ) : Vec (Fin k) := fun i => (w i).2
  let S (w : Fin k → ℤ × ℤ) : Vec (Fin k) := X w+Y w
  let D (w : Fin k → ℤ × ℤ) : Vec (Fin k) := X w-Y w
  let U := (W.image X ∪ W.image Y) ∪ (W.image S ∪ W.image D)
  obtain ⟨f,hf,hi⟩ := encode_integer U
  have h0 : f 0 = 0 := by
    have e := hf 0 0
    rw [add_zero] at e
    omega
  have hn (x : Vec (Fin k)) : f (-x) = -f x := by
    have e := hf (-x) x
    rw [neg_add_cancel,h0] at e
    omega
  have hsub (x y : Vec (Fin k)) : f (x-y) = f x-f y := by
    simp only [sub_eq_add_neg,hf,hn]
  have cardMap (p : (ℤ × ℤ) → ℤ)
      (h : W.image (fun w i=>p (w i)) ⊆ U) :
      ((W.image (fun w i=>p (w i))).image f).card = (G.image p).card^k := by
    rw [card_image_of_injOn]
    · exact word_image_card G p k
    · exact hi.mono h
  let H := W.image (fun w => (f (X w), f (Y w)))
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have he : H.image Prod.fst = (W.image X).image f := by dsimp only [H]; rw [image_image,image_image]; rfl
    rw [he]
    exact cardMap Prod.fst (fun _ h => mem_union_left _ (mem_union_left _ h))
  · have he : H.image Prod.snd = (W.image Y).image f := by dsimp only [H]; rw [image_image,image_image]; rfl
    rw [he]
    exact cardMap Prod.snd (fun _ h => mem_union_left _ (mem_union_right _ h))
  · have he : H.image (fun p=>p.1+p.2) = (W.image S).image f := by
      dsimp only [H]
      rw [image_image,image_image]
      congr 1
      funext w
      exact (hf (X w) (Y w)).symm
    rw [he]
    exact cardMap (fun p=>p.1+p.2) (fun _ h => mem_union_right _ (mem_union_left _ h))
  · have he : H.image (fun p=>p.1-p.2) = (W.image D).image f := by
      dsimp only [H]
      rw [image_image,image_image]
      congr 1
      funext w
      exact (hsub (X w) (Y w)).symm
    unfold differences
    rw [he]
    exact cardMap (fun p=>p.1-p.2) (fun _ h => mem_union_right _ (mem_union_right _ h))

/-- Arbitrarily many distinct differences at every strict nonnegative exponent
below the registered donor's log₂(2√3). -/
theorem unbounded_integer_examples {c : ℝ} (h0 : 0≤c)
    (hc : c < Real.log (2 * Real.sqrt 3) / Real.log 2) (K : ℕ) :
    ∃ G : Finset (ℤ × ℤ), K < differences G ∧ (width G:ℝ)^c < (differences G:ℝ) := by
  obtain ⟨G,hG,hgap⟩ := integer_examples h0 hc
  have hw1 : 1 ≤ width G := by
    exact (card_pos.mpr (hG.image Prod.fst)).trans_le
      ((le_max_left _ _).trans (le_max_left _ _))
  have hd1 : 1 < differences G := by
    have h := (Real.one_le_rpow (by exact_mod_cast hw1) h0).trans_lt hgap
    exact_mod_cast h
  let k := K+1
  have hk : 0<k := Nat.zero_lt_succ _
  obtain ⟨H,hx,hy,hs,hd⟩ := tensor_graph G k
  have hW : width H ≤ (width G)^k := by
    unfold width
    rw [hx,hy,hs]
    exact max_le (max_le (Nat.pow_le_pow_left ((le_max_left _ _).trans (le_max_left _ _)) _)
      (Nat.pow_le_pow_left ((le_max_right _ _).trans (le_max_left _ _)) _))
      (Nat.pow_le_pow_left (le_max_right _ _) _)
  have ht : ∀ n : ℕ, n<2^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hDlarge : K < differences H := by
    rw [hd]
    exact (by dsimp [k]; omega : K < k).trans
      ((ht k).trans_le (Nat.pow_le_pow_left (show 2 ≤ differences G by omega) k))
  have hp : (width H:ℝ)^c ≤ ((width G:ℝ)^k)^c :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hW) h0
  have hstrict : ((width G:ℝ)^k)^c < (differences G:ℝ)^k := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (width G:ℝ)),mul_comm,
      Real.rpow_mul_natCast (by positivity : 0 ≤ (width G:ℝ))]
    exact pow_lt_pow_left₀ hgap (by positivity) (Nat.ne_of_gt hk)
  refine ⟨H,hDlarge,?_⟩
  rw [hd, Nat.cast_pow]
  exact hp.trans_lt hstrict

#print axioms word_image_card
#print axioms tensor_graph
#print axioms unbounded_integer_examples

end ZongIntegerPowers
