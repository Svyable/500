import Transfer

/-! A split at b adds one required omission from b onward. A put stores a common
clique for all thresholds below that node. -/
namespace SmoothTransfer
inductive Pack where
  | done
  | put (xs : List Nat) (rest : Pack)
  | cut (b : Nat) (l r : Pack)

namespace Pack

def size : Pack → Nat
  | done => 0
  | put _ a => size a
  | cut _ l r => size l + 1 + size r

def score : Pack → Nat
  | done => 0
  | put _ a => score a
  | cut b l r => score l + 10000000000 / b + score r

def mark (idx : Nat → Nat) (u x : Nat) := u ||| (1 <<< idx x)

def occupy (idx : Nat → Nat) : List Nat → Nat → Nat
  | [], u => u
  | x :: xs, u => occupy idx xs (mark idx u x)

def good (idx : Nat → Nat) (k D lo : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, u =>
    decide (1 ≤ x ∧ x ≤ lo ∧ (D ^ 20) % x = 0) && !u.testBit (idx x) &&
    xs.all (fun y => decide (x ≠ y ∧ (k*x*y) % (x+y) = 0)) &&
    good idx k D lo xs (mark idx u x)

def check (idx : Nat → Nat) (k D : Nat) : Pack → Nat → Nat → Nat → Nat → Bool
  | done, _, _, n, need => decide (need ≤ n)
  | put xs a, lo, u, n, need =>
    good idx k D lo xs u &&
    check idx k D a lo (occupy idx xs u) (n + (xs.length - 1)) need
  | cut b l r, lo, u, n, need =>
    decide (lo ≤ b) && check idx k D l lo u n need &&
    check idx k D r b u n (need + size l + 1)

variable {idx : Nat → Nat}

theorem combine {k D lo need mid b : Nat} {l r : Pack}
    (hb : lo ≤ b) (hl : check idx k D l lo 0 0 need = true)
    (hm : need + l.size + 1 = mid) (hr : check idx k D r b 0 0 mid = true) :
    check idx k D (cut b l r) lo 0 0 need = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hm]
  exact ⟨⟨hb,hl⟩,hr⟩

open Finset
open scoped Classical

def keys : Pack → List ℕ
  | done => []
  | put _ a => keys a
  | cut b l r => b :: (keys l ++ keys r)

def demand (a : Pack) (T : ℕ) := (a.keys.map fun x => if x ≤ T then 1 else 0 : List ℕ).sum

theorem length_keys (a : Pack) : a.keys.length = a.size := by
  induction a <;> simp [keys, size, *]
  omega

theorem score_keys (a : Pack) :
    (a.keys.map fun x => 10000000000 / x).sum = a.score := by
  induction a <;> simp [keys, score, *]
  omega

theorem demand_le (a : Pack) (T : ℕ) : a.demand T ≤ a.size := by
  unfold demand
  induction a with
  | done => simp [keys, size]
  | put _ _ ih => exact ih
  | cut b l r il ir =>
    simp only [keys, List.map_cons, List.map_append, List.sum_cons, List.sum_append, size]
    split <;> omega

variable {k D lo u n need : ℕ}

theorem lower {a : Pack} (h : check idx k D a lo u n need = true) :
    ∀ b ∈ a.keys, lo ≤ b := by
  induction a generalizing lo u n need with
  | done => simp [keys]
  | put xs a ih =>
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

noncomputable def avail (idx : ℕ → ℕ) (D N m : ℕ) (A : Finset ℕ) (u : ℕ) :=
  (gaps D N m A).filter fun z => u.testBit (idx (z / m)) = false

variable {N m : ℕ} {A : Finset ℕ}

/-- A clique can contain at most one selected point. A collision of two
indices only makes the test stricter, so the index map need not be trusted. -/
theorem pay (hm : 0 < m) (ht : lo ≤ N/m)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y)
    {xs : List ℕ} (hg : good idx k D lo xs u = true)
    (allow : ℕ) (ok : ∀ x ∈ xs, m*x ∈ A → 1 ≤ allow) :
    xs.length + (avail idx D N m A (occupy idx xs u)).card ≤
    allow + (avail idx D N m A u).card := by
  induction xs generalizing u allow with
  | nil => simp [occupy]
  | cons x xs ih =>
    simp only [good, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hx,hxl,hs⟩,hu⟩,hp⟩,hr⟩ := hg
    have sub : avail idx D N m A (mark idx u x) ⊆ avail idx D N m A u := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h1,(clear h2).1⟩
    rw [List.length_cons, occupy]
    by_cases hxA : m*x ∈ A
    · have one := ok x (by simp) hxA
      have rest : ∀ y ∈ xs, m*y ∈ A → 1 ≤ 0 := by
        intro y hy hyA
        obtain ⟨hne,hd⟩ := of_decide_eq_true (List.all_eq_true.mp hp y hy)
        obtain ⟨t, ht'⟩ := Nat.dvd_of_mod_eq_zero hd
        exfalso
        apply ha _ hxA _ hyA (fun eq => hne (Nat.eq_of_mul_eq_mul_left hm eq))
        refine ⟨m*t,?_⟩
        rw [← Nat.left_distrib]
        calc
          _ = m*m*(k*x*y) := by ac_rfl
          _ = _ := by rw [ht']; ac_rfl
      have := ih hr 0 rest
      have hcard := card_le_card sub
      omega
    · have hle := (Nat.le_div_iff_mul_le hm).mp (hxl.trans ht)
      rw [mul_comm] at hle
      have mem : m*x ∈ gaps D N m A := mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hx,hle⟩,hxA⟩,x,⟨20,Nat.dvd_of_mod_eq_zero hs⟩,rfl⟩
      have now : m*x ∈ avail idx D N m A u := mem_filter.mpr
        ⟨mem,by rw [Nat.mul_div_cancel_left _ hm]; exact hu⟩
      have gone : m*x ∉ avail idx D N m A (mark idx u x) := by
        intro h
        have hh := (mem_filter.mp h).2
        rw [Nat.mul_div_cancel_left _ hm] at hh
        exact (clear hh).2 rfl
      have lt := card_lt_card (show avail idx D N m A (mark idx u x) ⊂ avail idx D N m A u
        from ⟨sub, fun rev => gone (rev now)⟩)
      have := ih hr allow (fun y hy => ok y (List.mem_cons_of_mem _ hy))
      omega

theorem sound {a : Pack} (h : check idx k D a lo u n need = true)
    (hm : 0 < m) (ht : lo ≤ N/m)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y) :
    need + a.demand (N/m) ≤ n + (avail idx D N m A u).card := by
  induction a generalizing lo u n need with
  | done =>
    simp only [check, decide_eq_true_eq] at h
    simpa [demand, keys] using h.trans (Nat.le_add_right n (avail idx D N m A u).card)
  | put xs a ih =>
    simp only [check, Bool.and_eq_true] at h
    have hc := ih h.2 ht
    have hp := pay hm ht ha h.1 1 (fun _ _ _ => le_rfl)
    change need + a.demand (N/m) ≤ _
    cases xs with
    | nil => simpa [occupy] using hc
    | cons x xs => rw [List.length_cons] at hp hc; omega
  | cut b l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hb : b ≤ (N/m)
    · have hc := ir h.2 hb
      have he : (cut b l r).demand (N/m) = 1 + (l.demand (N/m) + r.demand (N/m)) := by simp [demand, keys, hb]
      rw [he]
      have := demand_le l (N/m)
      omega
    · have hc := il h.1.2 ht
      have hz : r.demand (N/m) = 0 := by
        unfold demand
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        have hxt : ¬ x ≤ (N/m) := fun hle => hb ((lower h.2 x hx).trans hle)
        simp [hxt]
      have he : (cut b l r).demand (N/m) = l.demand (N/m) + r.demand (N/m) := by simp [demand, keys, hb]
      simpa only [he, hz, add_zero] using hc
theorem bound {a : Pack} (h : check idx k D a 1 0 0 0 = true) (hd : 0 < D)
    (p : ℕ) (hp : p ≤ 1000000)
    (margin : 1 * (1000000 - p) * (D * 10000000000) < 1000000 * D.totient * a.score) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y) →
      1000000 * A.card < p * N := by
  let b (i : Fin a.keys.length) := a.keys[i.val]
  have hb (i) (_ : i ∈ (univ : Finset (Fin a.keys.length))) : 0 < b i :=
    lower h _ (List.getElem_mem _)
  refine eventualOfCharges (f := 1) univ b hb ?_ hd 10000000000 (fun i => 10000000000 / b i)
    (fun i _ => Nat.mul_div_le _ _) p hp ?_
  · intro M B ha m hm
    by_cases ht : 1 ≤ M/m
    · have hc := sound h hm ht ha
      rw [card_filter, one_mul]
      have eq := Fin.sum_univ_fun_getElem a.keys (fun x => if x ≤ M/m then (1 : ℕ) else 0)
      refine eq.le.trans (le_trans ?_ (card_le_card (filter_subset _ _ :
        avail idx D M m B 0 ⊆ gaps D M m B)))
      simpa only [zero_add, demand, avail] using hc
    · have he : (univ.filter fun i => b i ≤ M/m) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun i hi => ht ((hb i (mem_univ _)).trans_le (mem_filter.mp hi).2)
      rw [he,card_empty]
      exact Nat.zero_le _
  · have eq := Fin.sum_univ_fun_getElem a.keys (fun x => 10000000000 / x)
    rw [score_keys] at eq
    change _ < _ * (∑ i : Fin a.keys.length, 10000000000 / a.keys[i.val])
    rw [eq]
    exact margin

end Pack
end SmoothTransfer


namespace SmoothTransfer.Pack

-- A triangle pays twice. Losing one adjacency or reusing a vertex fails.
example : check id 1 30 (cut 60 done (cut 60 (put [15,30,60] done)
    (put [15,30,60] done))) 1 0 0 0 = true := by decide +kernel
example : good id 1 30 60 [15,30,45] 0 = false := by decide +kernel
example : check id 1 30 (put [15,30] (put [30,60] done)) 60 0 0 0 = false := by decide +kernel
example : good (fun _ => 0) 1 30 60 [15,30,60] 0 = false := by decide +kernel

end SmoothTransfer.Pack
