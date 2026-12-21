import Transfer

/-! A split at b adds one required edge from b onward. A put stores a common
edge for all thresholds below that node. Each path consumes two bit masks. -/
namespace SmoothTransfer
inductive Plan where
  | done
  | put (x y : Nat) (rest : Plan)
  | cut (b : Nat) (l r : Plan)

namespace Plan

def size : Plan → Nat
  | done => 0
  | put _ _ a => size a
  | cut _ l r => size l + 1 + size r

def score : Plan → Nat
  | done => 0
  | put _ _ a => score a
  | cut b l r => score l + 10000000000 / b + score r

def check (k D : Nat) : Plan → Nat → Nat → Nat → Nat → Nat → Bool
  | done, _, _, _, n, need => decide (need ≤ n)
  | put x y a, lo, u, v, n, need =>
    decide (1 ≤ x ∧ x ≤ lo ∧ 1 ≤ y ∧ y ≤ lo ∧ x ≠ y ∧
      (D ^ 16) % x = 0 ∧ (D ^ 16) % y = 0 ∧ (k*x*y) % (x+y) = 0) &&
    !u.testBit x && !v.testBit y &&
    check k D a lo (u ||| (1 <<< x)) (v ||| (1 <<< y)) (n+1) need
  | cut b l r, lo, u, v, n, need =>
    decide (lo ≤ b) && check k D l lo u v n need &&
    check k D r b u v n (need + size l + 1)


theorem combine {k D lo need mid b : Nat} {l r : Plan}
    (hb : lo ≤ b) (hl : check k D l lo 0 0 0 need = true)
    (hm : need + l.size + 1 = mid) (hr : check k D r b 0 0 0 mid = true) :
    check k D (cut b l r) lo 0 0 0 need = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hm]
  exact ⟨⟨hb,hl⟩,hr⟩

open Finset

def keys : Plan → List ℕ
  | done => []
  | put _ _ a => keys a
  | cut b l r => b :: (keys l ++ keys r)

def demand (a : Plan) (T : ℕ) := (a.keys.map fun x => if x ≤ T then 1 else 0 : List ℕ).sum

theorem length_keys (a : Plan) : a.keys.length = a.size := by
  induction a <;> simp [keys, size, *]
  omega

theorem score_keys (a : Plan) :
    (a.keys.map fun x => 10000000000 / x).sum = a.score := by
  induction a <;> simp [keys, score, *]
  omega

theorem demand_le (a : Plan) (T : ℕ) : a.demand T ≤ a.size := by
  unfold demand
  induction a with
  | done => simp [keys, size]
  | put _ _ _ ih => exact ih
  | cut b l r il ir =>
    simp only [keys, List.map_cons, List.map_append, List.sum_cons, List.sum_append, size]
    split <;> omega

variable {k D lo u v n need T : ℕ}

theorem lower {a : Plan} (h : check k D a lo u v n need = true) :
    ∀ b ∈ a.keys, lo ≤ b := by
  induction a generalizing lo u v n need with
  | done => simp [keys]
  | put x y a ih =>
    simp only [check, Bool.and_eq_true] at h
    exact ih h.2
  | cut b l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro z hz
    simp only [keys, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | hz
    · exact h.1.1
    · exact il h.1.2 z hz
    · exact h.1.1.trans (ir h.2 z hz)

theorem clear {u x z : ℕ} (h : (u ||| (1 <<< x)).testBit z = false) :
    u.testBit z = false ∧ z ≠ x := by
  simp only [Nat.testBit_or, Bool.or_eq_false_iff] at h
  refine ⟨h.1, ?_⟩
  intro he
  subst z
  simp [Nat.testBit_shiftLeft] at h

def Free (E : Finset (ℕ × ℕ)) (u v : ℕ) :=
  ∀ e ∈ E, u.testBit e.1 = false ∧ v.testBit e.2 = false

theorem sound {a : Plan} (h : check k D a lo u v n need = true) (ht : lo ≤ T) :
    ∃ E, IsMatching k D T E ∧ Free E u v ∧ need + a.demand T ≤ n + E.card := by
  induction a generalizing lo u v n need with
  | done =>
    simp only [check, decide_eq_true_eq] at h
    exact ⟨∅, by simp [IsMatching], by simp [Free], by simpa [demand, keys] using h⟩
  | cut b l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hb : b ≤ T
    · obtain ⟨E, hm, hf, hc⟩ := ir h.2 hb
      refine ⟨E, hm, hf, ?_⟩
      have he : (cut b l r).demand T = 1 + (l.demand T + r.demand T) := by simp [demand, keys, hb]
      rw [he]
      have := demand_le l T
      omega
    · obtain ⟨E, hm, hf, hc⟩ := il h.1.2 ht
      refine ⟨E, hm, hf, ?_⟩
      have hz : r.demand T = 0 := by
        unfold demand
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        have hxt : ¬ x ≤ T := fun hle => hb ((lower h.2 x hx).trans hle)
        simp [hxt]
      have he : (cut b l r).demand T = l.demand T + r.demand T := by simp [demand, keys, hb]
      simpa only [he, hz, add_zero] using hc
  | put x y a ih =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hx,hxl,hy,hyl,hne,hs,hs',hd⟩,hu⟩, hv⟩, ha⟩ := h
    obtain ⟨E, hm, hf, hc⟩ := ih ha ht
    have ex (e) (he : e ∈ E) := clear (hf e he).1
    have ey (e) (he : e ∈ E) := clear (hf e he).2
    have fresh : (x,y) ∉ E := fun he => (ex _ he).2 rfl
    refine ⟨insert (x,y) E, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [coe_insert, Set.injOn_insert (show (x,y) ∉ (E : Set (ℕ × ℕ)) from fresh)]
      exact ⟨hm.1, fun ⟨e,he,eq⟩ => (ex e he).2 eq⟩
    · rw [coe_insert, Set.injOn_insert (show (x,y) ∉ (E : Set (ℕ × ℕ)) from fresh)]
      exact ⟨hm.2.1, fun ⟨e,he,eq⟩ => (ey e he).2 eq⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨mem_Icc.mpr ⟨hx,hxl.trans ht⟩, mem_Icc.mpr ⟨hy,hyl.trans ht⟩,
          ⟨16,Nat.dvd_of_mod_eq_zero hs⟩, ⟨16,Nat.dvd_of_mod_eq_zero hs'⟩,
          hne,Nat.dvd_of_mod_eq_zero hd⟩
      · exact hm.2.2 e he
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨hu,hv⟩
      · exact ⟨(ex e he).1,(ey e he).1⟩
    · rw [card_insert_of_notMem fresh]
      change need + a.demand T ≤ _
      omega

theorem bound {a : Plan} (h : check k D a 1 0 0 0 0 = true) (hd : 0 < D)
    (p : ℕ) (hp : p ≤ 1000000)
    (margin : 2 * (1000000 - p) * (D * 10000000000) < 1000000 * D.totient * a.score) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y) →
      1000000 * A.card < p * N := by
  let b (i : Fin a.keys.length) := a.keys[i.val]
  have hb (i) (_ : i ∈ (univ : Finset (Fin a.keys.length))) : 0 < b i :=
    lower h _ (List.getElem_mem _)
  refine eventual univ b hb ?_ hd 10000000000 (fun i => 10000000000 / b i)
    (fun i _ => Nat.mul_div_le _ _) p hp ?_
  · intro T
    by_cases ht : 1 ≤ T
    · obtain ⟨E, hm, _, hc⟩ := sound h ht
      refine ⟨E,hm,?_⟩
      rw [card_filter]
      have eq := Fin.sum_univ_fun_getElem a.keys (fun x => if x ≤ T then (1 : ℕ) else 0)
      exact eq.le.trans (by simpa only [zero_add, demand] using hc)
    · refine ⟨∅,by simp [IsMatching],?_⟩
      have he : (univ.filter fun i => b i ≤ T) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun i hi => ht ((hb i (mem_univ _)).trans_le (mem_filter.mp hi).2)
      simp only [he, card_empty, le_refl]
  · have eq := Fin.sum_univ_fun_getElem a.keys (fun x => 10000000000 / x)
    rw [score_keys] at eq
    change _ < _ * (∑ i : Fin a.keys.length, 10000000000 / a.keys[i.val])
    rw [eq]
    exact margin

end Plan
end SmoothTransfer
