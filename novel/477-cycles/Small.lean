import Cycles
namespace Pendant
open Finset

/-- Search only for an involution, ignoring connectivity. Each nontrivial
orbit consumes parents x+y and |x-y|, in one order or the other. -/
private def possible (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | _+1, _, _, [] => true
  | k+1, z, used, x::xs =>
    let t := xs.filter (· != x)
    (z > 0 && possible n k (z-1) used t) ||
    (2*x ≤ n && !(used.contains (2*x)) && possible n k z (2*x::used) t) ||
    t.any (fun y =>
      let d := x-y+(y-x)
      x+y ≤ n && !(used.contains d) && !(used.contains (x+y)) &&
      possible n k z (d::(x+y)::used) (t.filter (· != y)))

private theorem sound {n : ℕ} {u : ℕ → ℕ}
    (bound : ∀ x ∈ Icc 1 n, u x ≤ n ∧ weight u x ∈ Icc 1 n)
    (thin : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, u i ≠ 0 → u i = u j → i = j)
    (inv : ∀ x ∈ Icc 1 n, weight u (weight u x) = x)
    (fuel z : ℕ) (used r : List ℕ)
    (sub : ∀ i ∈ r, i ∈ Icc 1 n)
    (closed : ∀ i ∈ r, weight u i ∈ r)
    (fresh : ∀ i ∈ r, u i ∉ used)
    (roots : (r.toFinset.filter fun i => u i = 0).card ≤ z) :
    possible n fuel z used r = true := by
  induction fuel generalizing z used r with
  | zero => rfl
  | succ k ih =>
    cases r with
    | nil => rfl
    | cons x xs =>
      let t := xs.filter (· != x)
      have mem (i) : i ∈ t ↔ i ∈ x::xs ∧ i ≠ x := by
        simp [t]
        tauto
      have xmem : x ∈ x::xs := List.mem_cons_self
      have bx := sub x xmem
      have ux := (bound x bx).1
      have fx := fresh x xmem
      have rev (i j) (a : i ∈ x::xs) (e : weight u i = j) : weight u j = i :=
        e ▸ inv i (sub i a)
      have block (i j) (a : i ∈ x::xs) (b : j ∈ x::xs) (ne : i ≠ j) (nz : u j ≠ 0) :
          u i ≠ u j := fun e => ne (thin j (sub j b) i (sub i a) nz e.symm).symm
      have subroot (l : List ℕ) (h : ∀ i ∈ l, i ∈ x::xs) :
          (l.toFinset.filter fun i => u i = 0) ⊆ ((x::xs).toFinset.filter fun i => u i = 0) := by
        simp only [subset_iff,mem_filter,List.mem_toFinset]
        exact fun i a => ⟨h i a.1,a.2⟩
      have less (i) (a : i ∈ t) := (mem i).mp a
      have no (a : ℕ) : used.contains a = false ↔ a ∉ used := by simp
      simp only [possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',no,List.any_eq_true]
      by_cases fixed : weight u x = x
      · have rest (i) (a : i ∈ t) : weight u i ∈ t := by
          apply (mem _).mpr
          exact ⟨closed i (less i a).1,fun e =>
            (less i a).2 ((rev i x (less i a).1 e).symm.trans fixed)⟩
        left
        by_cases zero : u x = 0
        · have drop : insert x (t.toFinset.filter fun i => u i = 0) ⊆
              ((x::xs).toFinset.filter fun i => u i = 0) :=
            insert_subset (mem_filter.mpr ⟨List.mem_toFinset.mpr xmem,zero⟩)
              (subroot t (fun i a => (less i a).1))
          have c := (card_le_card drop).trans roots
          rw [card_insert_of_notMem (by simp [t])] at c
          exact .inl ⟨by omega,ih _ _ t (fun i a => sub i (less i a).1)
            rest (fun i a => fresh i (less i a).1) (by omega)⟩
        have eq : 2*x = u x := by unfold weight at fixed;omega
        right
        refine ⟨⟨by omega,by rw [eq];exact fx⟩,ih _ _ t (fun i a => sub i (less i a).1)
          rest ?_ ((card_le_card (subroot t (fun i a => (less i a).1))).trans roots)⟩
        intro i a
        rw [eq,List.mem_cons]
        exact fun h => h.elim (block i x (less i a).1 xmem (less i a).2 zero) (fresh i (less i a).1)
      right
      let y := weight u x
      have ym := closed x xmem
      have yt : y ∈ t := (mem _).mpr ⟨ym,fixed⟩
      have eq : weight u y = x := inv x bx
      have ax : u x ≠ 0 := fun h => fixed (by simp [weight,h])
      have ay : u y ≠ 0 := by
        intro h
        have : weight u y = y := by simp [weight,h]
        exact fixed (this.symm.trans eq)
      have diff := block y x ym xmem fixed ax
      have by' := (bound y (sub y ym)).1
      have fy := fresh y ym
      let d := x-y+(y-x)
      have pair : (u x = d ∧ u y = x+y) ∨ (u y = d ∧ u x = x+y) := by
        have ex : x-u x+(u x-x) = y := rfl
        change y-u y+(u y-y) = x at eq
        unfold d
        omega
      have ds : d ∉ used ∧ x+y ∉ used ∧ x+y ≤ n := by
        rcases pair with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b] <;> tauto
      let l := t.filter (· != y)
      have part (i) (a : i ∈ l) : i ∈ x::xs ∧ i ≠ x ∧ i ≠ y := by
        obtain ⟨b,c⟩ := List.mem_filter.mp a
        exact ⟨(less i b).1,(less i b).2,by simpa using c⟩
      refine ⟨y,yt,⟨⟨ds.2.2,ds.1⟩,ds.2.1⟩,ih _ _ l (fun i a => sub i (part i a).1)
        ?_ ?_ ((card_le_card (subroot l (fun i a => (part i a).1))).trans roots)⟩
      · intro i a
        obtain ⟨b,c,e⟩ := part i a
        apply List.mem_filter.mpr
        exact ⟨(mem _).mpr ⟨closed i b,fun h => e (rev i x b h).symm⟩,
          by simpa using (show weight u i ≠ y from fun h => c ((rev i y b h).symm.trans eq))⟩
      intro i a
      obtain ⟨b,c,e⟩ := part i a
      have sx := block i x b xmem c ax
      have sy := block i y b ym e ay
      have := fresh i b
      change u i ∉ d::(x+y)::used
      simp only [List.mem_cons]
      rcases pair with ⟨a,b⟩|⟨a,b⟩ <;> rw [← a,← b] <;> tauto

private theorem kill :
    possible 7 7 2 [] (List.range' 1 7).reverse = false ∧
    possible 8 8 2 [] (List.range' 1 8).reverse = false ∧
    possible 9 9 2 [] (List.range' 1 9).reverse = false ∧
    possible 10 10 2 [] (List.range' 1 10).reverse = false := by
  decide +kernel

theorem noInvolutivePath {n : ℕ} {u : ℕ → ℕ} (large : 7 ≤ n)
    (host : Host n u)
    (root : ((Icc 1 n).filter fun i => u i = 0).card ≤ 2)
    (thin : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, u i ≠ 0 → u i = u j → i = j) : False := by
  have b (x) (a : x ∈ Icc 1 n) : u x ≤ n ∧ weight u x ∈ Icc 1 n := by
    obtain ⟨l,h⟩ := mem_Icc.mp a
    obtain ⟨p,q,_⟩ := host.2.2 x l h
    exact ⟨(host.2.1.choose_spec x l h).1,mem_Icc.mpr ⟨p,q⟩⟩
  have inv (x) (a : x ∈ Icc 1 n) := (host.2.2 x (mem_Icc.mp a).1 (mem_Icc.mp a).2).2.2
  have h := pathPressure n u (by omega) b root thin
  have e : ((Icc 1 n).filter fun x => weight u (weight u x) ≠ x) = ∅ := by
    exact filter_eq_empty_iff.mpr fun x a => not_not.mpr (inv x a)
  rw [e,card_empty] at h
  let r := (List.range' 1 n).reverse
  have m (i) : i ∈ r ↔ i ∈ Icc 1 n := by simp [r];omega
  have eq : r.toFinset = Icc 1 n := by ext i;rw [List.mem_toFinset,m]
  have p := sound b thin inv n 2 [] r (fun i => (m i).mp)
    (fun i a => (m _).mpr (b i ((m i).mp a)).2) (by simp) (by rwa [eq])
  unfold r at p
  rcases (show n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega) with rfl|rfl|rfl|rfl
  · rw [kill.1] at p; contradiction
  · rw [kill.2.1] at p; contradiction
  · rw [kill.2.2.1] at p; contradiction
  · rw [kill.2.2.2] at p; contradiction

#print axioms noInvolutivePath
end Pendant
