module
public import SmallDigitAdvance

@[expose] public section
namespace ProofAtlas500.Gap31
open ProofAtlas500.Zaremba ProofAtlas500.SmallDigitTowers ProofAtlas500.SmallDigitAdvance ZarembaConjecture

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Bound-two endpoints do not satisfy the Stable 2 condition. -/
def TightTwo (q : ℕ) : Prop :=
  ∃ w : List ℕ, Valid 2 w ∧ den ((2 :: w) ++ [2]) = q

theorem TightTwo.bound {q : ℕ} (h : TightTwo q) : Bound q 2 := by
  obtain ⟨w,hw,he⟩ := h
  apply fromWord (w := 2 :: w) (b := 2) (k := 2) ?_ (by decide) (by decide) he
  intro d hd
  rcases List.mem_cons.mp hd with rfl | h
  · decide
  · exact hw d h

/-- Nonunit folds z=2 and z=3 preserve endpoint-two words. -/
theorem TightTwo.fold {q z : ℕ} (h : TightTwo q) (hz : 2 ≤ z) (hz' : z ≤ 3) :
    TightTwo (z*q^2) := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, z = t+2 := ⟨z-2,by omega⟩
  refine ⟨w ++ [2,t+1,1,1] ++ w.reverse, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_append,List.mem_reverse] at hd
    rcases hd with (h|h)|h
    · exact hw d h
    · simp at h
      omega
    · exact hw d h
  · have h := scaled_identity (2::w) 0 t
    change den ((2::w) ++ ([2,t+1,1,1] ++ (2::w).reverse)) =
      (t+2)*den ((2::w) ++ [2])^2 at h
    rw [he] at h
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append] using h

theorem tight_extend {q : ℕ} (h : TightTwo q) (zs : List ℕ)
    (hz : ∀ z ∈ zs, 2 ≤ z ∧ z ≤ 3) : TightTwo (extend q zs) := by
  induction zs generalizing q with
  | nil => exact h
  | cons z zs ih =>
    have hgood := hz z (by simp)
    exact ih (h.fold hgood.1 hgood.2) (fun x hx => hz x (List.mem_cons_of_mem _ hx))

theorem seed_7_31 : Stable 3 (7^31) := by
  exact ⟨2,2,[2,1,2,1,1,1,1,3,3,1,3,2,3,3,1,1,1,2,3,1,3,2,1,2,1,3,1,1,3,1,1,3,2,2,2,1,2,3,1,2,3,1,2,2,1,1,1,2,1,2,2,2,1,1,3,2,1,1,1,1,1,2,1,1,1,3,2,2,2,3,1,1,1,1,1,3,1,1,3,2],by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

theorem seed_11_27 : Stable 3 (11^27) := by
  exact ⟨2,2,[1,1,2,1,3,1,2,3,3,1,1,1,1,1,2,1,1,3,2,3,2,2,3,1,2,3,1,2,2,2,2,1,1,1,1,1,1,1,1,2,2,2,3,1,1,2,1,1,1,1,2,1,1,1,2,3,2,2,1,1,1,1,2,3,2,1,1,2,1,1,2,1,2,2,2,1,1,1,2,2,3,1,2,2,2,3,1,3],by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

theorem two_7_3 : TightTwo (7^3) := by
  exact ⟨[1,1,1,1,1,1,1,2],by decide +kernel,by decide +kernel⟩

theorem minimax_two_7_3 : minmaxPartialQuotient (7^3) ≤ 2 :=
  bound_minimax (by decide +kernel) two_7_3.bound

theorem two_7_5 : TightTwo (7^5) := by
  exact ⟨[1,1,2,1,2,1,2,1,1,1,1,2,2],by decide +kernel,by decide +kernel⟩

theorem minimax_two_7_5 : minmaxPartialQuotient (7^5) ≤ 2 :=
  bound_minimax (by decide +kernel) two_7_5.bound

theorem two_7_9 : TightTwo (7^9) := by
  exact ⟨[1,1,1,1,2,1,1,2,1,2,1,1,1,2,1,2,2,1,1,1,1,1,2,2,2,1],by decide +kernel,by decide +kernel⟩

theorem minimax_two_7_9 : minmaxPartialQuotient (7^9) ≤ 2 :=
  bound_minimax (by decide +kernel) two_7_9.bound

theorem two_7_11 : TightTwo (7^11) := by
  exact ⟨[2,1,2,1,2,1,2,1,1,2,2,2,2,2,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,2,1],by decide +kernel,by decide +kernel⟩

theorem minimax_two_7_11 : minmaxPartialQuotient (7^11) ≤ 2 :=
  bound_minimax (by decide +kernel) two_7_11.bound

theorem two_11_7 : TightTwo (11^7) := by
  exact ⟨[1,2,2,2,2,2,1,1,2,2,1,2,2,2,2,1,1,2,1,1,2],by decide +kernel,by decide +kernel⟩

theorem minimax_two_11_7 : minmaxPartialQuotient (11^7) ≤ 2 :=
  bound_minimax (by decide +kernel) two_11_7.bound

theorem two_11_11 : TightTwo (11^11) := by
  exact ⟨[2,1,1,1,2,1,1,1,1,1,1,2,1,2,1,2,1,2,1,2,2,1,1,1,2,1,2,1,1,1,2,1,2,1,2,1,1,2,2,1],by decide +kernel,by decide +kernel⟩

theorem minimax_two_11_11 : minmaxPartialQuotient (11^11) ≤ 2 :=
  bound_minimax (by decide +kernel) two_11_11.bound

theorem stable_7_next (c : ℕ) (hc : 3 ≤ c) (hm : c ≤ 31) (ho : c%2=1) :
    Stable 3 (7^c) := by
  by_cases h : c≤29
  · exact stable_7_expanded c hc (by omega) ho
  · have he : c=31 := by omega
    subst c
    exact seed_7_31

theorem stable_11_next (c : ℕ) (hc : 3 ≤ c) (hm : c ≤ 27) (ho : c%2=1) :
    Stable 3 (11^c) := by
  by_cases h : c≤25
  · exact stable_11_expanded c hc (by omega) ho
  · have he : c=27 := by omega
    subst c
    exact seed_11_27

theorem towers_7_next (c j : ℕ) (hc : c%2=1) (hm : c≤31) :
    Bound (7^(c*2^j)) 3 := by
  by_cases h : c≤29
  · exact towers_7_expanded c j hc (by omega)
  · rw [pow_mul]
    exact ((stable_7_next c (by omega) hm hc).tower j).bound

theorem towers_11_next (c j : ℕ) (hc : c%2=1) (hm : c≤27) :
    Bound (11^(c*2^j)) 3 := by
  by_cases h : c≤25
  · exact towers_11_expanded c j hc (by omega)
  · rw [pow_mul]
    exact ((stable_11_next c (by omega) hm hc).tower j).bound

theorem minimax_7_next (c j : ℕ) (hc : c%2=1) (hm : c≤31) :
    minmaxPartialQuotient (7^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 7≤7^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_7_next c j hc hm)

theorem minimax_11_next (c j : ℕ) (hc : c%2=1) (hm : c≤27) :
    minmaxPartialQuotient (11^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 11≤11^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_11_next c j hc hm)

theorem seven_twist_next (c j a : ℕ) (hc : 3≤c) (hm : c≤31) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*7^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (7^c) (stable_7_next c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound

theorem eleven_twist_next (c j a : ℕ) (hc : 3≤c) (hm : c≤27) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*11^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (11^c) (stable_11_next c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound

end ProofAtlas500.Gap31
