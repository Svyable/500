module
public import Uniform

@[expose] public section
namespace Trifference.Rescue
open Finset
open Trifference.Uniform

def g (i : ℕ) : ℚ := if i < 2 then f i else 25/24 * f i

theorem small (i : ℕ) (hi : i ≤ 2) :
    9*g i + 3*i = 9 + (if i = 2 then (2:ℚ) else 0) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> norm_num [g,f]

theorem save (i j n : ℕ) (h : i ≤ j) (k : j ≤ n+1) (hn : 2 ≤ n) :
    g j + 25/24*b n*j ≤ g i + 25/24*b n*i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h₂ := ih (by omega)
    have h₁ := anti (show j ≤ n by omega)
    have h₃ : g (j+1) + 25/24*b n ≤ g j := by
      by_cases hj : 2 ≤ j
      · simp only [g, ite_eq_right (show ¬ j < 2 by omega), ite_eq_right (show ¬ j+1 < 2 by omega)]
        linarith only [step j,h₁]
      have a := anti hn
      rw [show b 2 = 8/105 by norm_num [b,f]] at a
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        norm_num [g,f] <;> linarith only [a]
    push_cast
    linarith only [h₂,h₃]

theorem tangent (i d : ℕ) (hd : 2 ≤ d) :
    g d + 25/24*b d*d ≤ g i + 25/24*b d*i := by
  rcases Nat.le_total i d with h|h
  · exact save i d d h (by omega) hd
  · rw [g, g, ite_eq_right (show ¬ d < 2 by omega), ite_eq_right (show ¬ i < 2 by omega)]
    linarith only [Uniform.tangent i d]

variable {α : Type} [DecidableEq α]

def P (S : Finset α) (E : Finset (Finset α)) := S.filter (fun x => deg E x = 2)

theorem total (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) (low : ∀ x ∈ S, deg E x ≤ 2) :
    9 * (∑ x ∈ S, g (deg E x)) + 9*E.card = 9*S.card + 2*(P S E).card := by
  have h := sum_congr (s₁ := S) rfl (fun x hx => small (deg E x) (low x hx))
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, degrees S E ok] at h
  rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  unfold P
  linarith only [h]

theorem mixed (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) (low : ∀ x ∈ S, deg E x ≤ 2)
    (bad : (P S E).card % 3 ≠ 0) :
    ∃ x ∈ S, deg E x = 2 ∧ ∃ y ∈ S, y ≠ x ∧ deg E y = 1 ∧
      deg (E.filter fun e => x ∉ e) y = 0 := by
  by_contra no
  have full (e : Finset α) (he : e ∈ E) (x : α) (hx : x ∈ e) (two : deg E x = 2) :
      e ⊆ P S E := by
    intro y hy
    have sy := (ok e he).1 hy
    refine mem_filter.mpr ⟨sy,?_⟩
    by_contra ne
    have ypos : 0 < deg E y := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hy⟩⟩
    have yl := low y sy
    refine no ⟨x,(ok e he).1 hx,two,y,sy,fun h => ne (h ▸ two),by omega,?_⟩
    have sub : (E.filter fun a => x ∉ a).filter (fun a => y ∈ a) ⊂ E.filter (fun a => y ∈ a) := by
      refine ⟨fun a ha => ?_, fun h => ?_⟩
      · simp only [mem_filter] at ha ⊢
        exact ⟨ha.1.1,ha.2⟩
      · exact (mem_filter.mp (mem_filter.mp (h (mem_filter.mpr ⟨he,hy⟩))).1).2 hx
    have h : deg (E.filter fun a => x ∉ a) y < deg E y := card_lt_card sub
    omega
  have h : (P S E).card * 2 = (E.filter fun e => e ⊆ P S E).card * 3 := by
    calc
      _ = ∑ _x ∈ P S E, 2 := by rw [sum_const,Nat.nsmul_eq_mul]
      _ = ∑ x ∈ P S E, deg E x := sum_congr rfl fun _ hx => (mem_filter.mp hx).2.symm
      _ = ∑ e ∈ E, ((P S E).filter fun x => x ∈ e).card := incidence _ _ (fun x e => x ∈ e)
      _ = ∑ e ∈ E, if e ⊆ P S E then 3 else 0 := by
        refine sum_congr rfl fun e he => ?_
        split
        next h =>
          have eq : (P S E).filter (fun x => x ∈ e) = e := by
            ext x
            exact mem_filter.trans (and_iff_right_of_imp (fun a => h a))
          rw [eq,(ok e he).2]
        next h =>
          have eq : (P S E).filter (fun x => x ∈ e) = ∅ := by
            refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
            obtain ⟨a,b⟩ := mem_filter.mp hx
            exact h (full e he x b (mem_filter.mp a).2)
          rw [eq,card_empty]
      _ = _ := by rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
  omega

def bonus (p : ℕ) := if p%3 = 0 then 0 else 1

theorem low_delete (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) (low : ∀ x ∈ S, deg E x ≤ 2) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧
      9*S.card + 2*(P S E).card + bonus (P S E).card ≤ 9*R.card + 9*E.card := by
  by_cases zero : (P S E).card = 0
  · obtain ⟨R,s,h,t,_⟩ := sparse_delete S E ok
    refine ⟨R,s,h,?_⟩
    rw [zero,show bonus 0 = 0 by decide]
    omega
  have choose : ∃ x ∈ S, deg E x = 2 ∧ ((P S E).card%3 ≠ 0 →
      ∃ y ∈ S, y ≠ x ∧ deg E y = 1 ∧ deg (E.filter fun e => x ∉ e) y = 0) := by
    by_cases h : (P S E).card%3 = 0
    · obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
      exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,fun hn => (hn h).elim⟩
    obtain ⟨x,hx,d,t⟩ := mixed S E ok low h
    exact ⟨x,hx,d,fun _ => t⟩
  obtain ⟨x,hx,dx,leaf⟩ := choose
  let F := E.filter fun e => x ∉ e
  have smallS := card_erase_lt_of_mem hx
  have next : ∀ e ∈ F, e ⊆ S.erase x ∧ e.card = 3 := by
    intro a ha
    obtain ⟨mem,miss⟩ := mem_filter.mp ha
    exact ⟨fun z hz => mem_erase.mpr ⟨fun h => miss (h ▸ hz), (ok a mem).1 hz⟩, (ok a mem).2⟩
  have mono (z : α) : deg F z ≤ deg E z :=
    card_le_card fun a ha => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have lo : ∀ z ∈ S.erase x, deg F z ≤ 2 :=
    fun z hz => le_trans (mono z) (low z (mem_erase.mp hz).2)
  obtain ⟨R,sub,good,size⟩ := low_delete (S.erase x) F next lo
  refine ⟨R, fun z hz => (mem_erase.mp (sub hz)).2, ?_, ?_⟩
  · intro a ha hr
    exact good a (mem_filter.mpr ⟨ha, fun h => (mem_erase.mp (sub (hr h))).1 rfl⟩) hr
  have split : deg E x + F.card = E.card :=
    card_filter_add_card_filter_not (fun a => x ∈ a)
  let u := fun z => (if deg E z = 2 then 1 else 0) + deg F z
  let v := fun z => (if deg F z = 2 then 1 else 0) + deg E z
  have weak : ∀ z ∈ S.erase x, u z ≤ v z := by
    intro z hz
    have := mono z
    have := low z (mem_erase.mp hz).2
    unfold u v
    split_ifs <;> omega
  have extra : (∑ z ∈ S.erase x, u z) + bonus (P S E).card ≤ ∑ z ∈ S.erase x, v z := by
    unfold bonus
    split
    next => exact sum_le_sum weak
    next h =>
      obtain ⟨y,hy,ne,ey,fy⟩ := leaf h
      have strict : u y < v y := by
        change deg F y = 0 at fy
        simp [u,v,ey,fy]
      exact sum_lt_sum weak ⟨y,mem_erase.mpr ⟨ne,hy⟩,strict⟩
  have a := degrees S E ok
  rw [← add_sum_erase _ _ hx] at a
  have num (A : Finset α) (H : Finset (Finset α)) :
      (∑ z ∈ A, if deg H z = 2 then 1 else 0) = (P A H).card := by
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]; rfl
  have t := num S E
  rw [← add_sum_erase _ _ hx,dx,ite_eq_left rfl] at t
  simp only [u,v,sum_add_distrib, num, degrees _ _ next] at extra
  rw [num] at t
  have count := card_erase_add_one hx
  unfold bonus at *
  split_ifs at * <;> omega
termination_by S.card


theorem improved_delete (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧
      (∑ x ∈ S, g (deg E x)) ≤ (R.card : ℚ) := by
  by_cases low : ∀ z ∈ S, deg E z ≤ 2
  · obtain ⟨R,sR,good,h⟩ := low_delete S E ok low
    have bound : 9*S.card + 2*(P S E).card ≤ 9*R.card + 9*E.card := by omega
    have q : (9:ℚ)*S.card + 2*(P S E).card ≤ 9*R.card + 9*E.card := by exact_mod_cast bound
    exact ⟨R,sR,good,by linarith only [q,total S E ok low]⟩
  push Not at low
  obtain ⟨y,mem,hy⟩ := low
  obtain ⟨x,hx,mx⟩ := exists_max_image S (deg E) ⟨y,mem⟩
  have high := lt_of_lt_of_le hy (mx y mem)
  have pos : 0 < deg E x := by omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change deg E x = n+1 at hn
  have hn2 : 2 ≤ n := by omega
  let F := E.filter fun e => x ∉ e
  have small := card_erase_lt_of_mem hx
  have next : ∀ e ∈ F, e ⊆ S.erase x ∧ e.card = 3 := by
    intro a ha
    obtain ⟨mem',miss⟩ := mem_filter.mp ha
    exact ⟨fun z hz => mem_erase.mpr ⟨fun h => miss (h ▸ hz), (ok a mem').1 hz⟩, (ok a mem').2⟩
  obtain ⟨R,sub,good,size⟩ := improved_delete (S.erase x) F next
  refine ⟨R, fun z hz => (mem_erase.mp (sub hz)).2, ?_, ?_⟩
  · intro a ha hr
    exact good a (mem_filter.mpr ⟨ha, fun h => (mem_erase.mp (sub (hr h))).1 rfl⟩) hr
  have split : deg E x + F.card = E.card :=
    card_filter_add_card_filter_not (fun a => x ∈ a)
  have diff : ∑ z ∈ S.erase x, deg E z = (∑ z ∈ S.erase x, deg F z) + 2*(n+1) := by
    have a := degrees S E ok
    rw [← add_sum_erase _ _ hx] at a
    rw [degrees _ _ next]
    omega
  have saveAll :
      (∑ z ∈ S.erase x, (g (deg E z) + (25/24*b n) * deg E z)) ≤
      ∑ z ∈ S.erase x, (g (deg F z) + (25/24*b n) * deg F z) := by
    refine sum_le_sum fun z hz => save _ _ _ ?_ ?_ hn2
    · exact card_le_card fun a ha => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
    · rw [← hn]
      exact mx z (mem_erase.mp hz).2
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum] at saveAll
  rw [diff] at saveAll
  push_cast at saveAll
  rw [← add_sum_erase _ _ hx, hn, show g (n+1) = 25/24 * (b n * (2*n+2)) by
    rw [g,ite_eq_right (show ¬ n+1 < 2 by omega),pay]]
  linarith only [saveAll,size]
termination_by S.card


theorem improved_mean (S : Finset α) (E : Finset (Finset α))
    (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3)
    (d : ℕ) (hd : 2 ≤ d) (avg : E.card * 3 ≤ S.card * d) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧ g d * S.card ≤ (R.card : ℚ) := by
  obtain ⟨R,sub,good,size⟩ := improved_delete S E ok
  refine ⟨R,sub,good,?_⟩
  have h := sum_le_sum (s := S) (fun x _ => tangent (deg E x) d hd)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, degrees S E ok] at h
  have hb : 0 < 25/24*b d := mul_pos (by norm_num) (div_pos (pos d) (by positivity))
  have gain := mul_le_mul_of_nonneg_left (show ((E.card * 3 : ℕ) : ℚ) ≤ ↑(S.card*d) by exact_mod_cast avg) hb.le
  push_cast at h gain
  linarith only [h,gain,size]

variable {m : ℕ}
theorem improved_code (S : Finset (Word m)) (d : ℕ) (hd : 2 ≤ d)
    (avg : (triples S off).card ≤ 2*(S.card*d)) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      g d * S.card ≤ (C.card : ℚ) := by
  let T := triples S off
  let E := T.image support3
  have bound : 6 * E.card ≤ T.card := by
    calc
      _ = ∑ _e ∈ E, 6 := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E, (T.filter fun t => e = support3 t).card :=
        sum_le_sum fun e he => six S e he
      _ = T.card := by
        rw [incidence E T (fun e t => e = support3 t)]
        have h : ∀ t ∈ T, E.filter (fun e => e = support3 t) = {support3 t} := by
          intro t ht
          ext y
          simp only [mem_filter,mem_singleton]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ mem_image_of_mem support3 ht)
        calc
          _ = ∑ _t ∈ T, 1 := sum_congr rfl fun t ht => by rw [h t ht, card_singleton]
          _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_one]
  have ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3 := by
    intro e he
    obtain ⟨⟨x,y,z⟩, ht, rfl⟩ := mem_image.mp he
    obtain ⟨h₁,h₂₃⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
    exact ⟨insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)),
      card_triple_eq_three_iff.mpr (mem_filter.mp ht).2.1⟩
  obtain ⟨R,sub,good,size⟩ := improved_mean S E ok d hd (by change T.card ≤ _ at avg; omega)
  have empty : triples R off = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,z⟩ ht
    obtain ⟨h₁,h₂₃⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
    have h : (x,y,z) ∈ T := mem_filter.mpr ⟨mem_product.mpr
      ⟨sub h₁, mem_product.mpr ⟨sub h₂, sub h₃⟩⟩, (mem_filter.mp ht).2⟩
    exact good _ (mem_image_of_mem support3 h)
      (insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)))
  obtain ⟨C,hc,hle⟩ := delete R off
  have noPairs : pairs R off = ∅ := by simp [pairs,off]
  simp only [noPairs, empty, card_empty] at hle
  change 6*E.card ≤ (triples S off).card at bound
  exact ⟨C,hc,le_trans size (by exact_mod_cast (show R.card ≤ C.card by omega))⟩


theorem rescue_product (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      25/24 * f (pivotDegree m) * (9:ℚ)^m ≤ (C.card : ℚ) := by
  have h := exact_product m
  have hd := congrArg (fun t : ℕ => t * 9^m) (degree_eq m)
  simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.mul_pow] at hd
  have a : (triples (univ : Finset (Word m)) off).card ≤
      2*((univ : Finset (Word m)).card * pivotDegree m) := by
    rw [word_count, Nat.mul_comm (9^m)]
    change 2 * (pivotDegree m * 9 ^ m) + 3 * 81 ^ m = 225 ^ m + 2 * 9 ^ m at hd
    omega
  have hbig : 3*9^m + 2 ≤ 25^m := by
    clear h hd a
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih => rw [pow_succ,pow_succ]; omega
  have hp : 2 ≤ pivotDegree m := by have := degree_eq m; omega
  simpa only [word_count,Nat.cast_pow,Nat.cast_ofNat,g,ite_eq_right (show ¬ pivotDegree m < 2 by omega)]
    using improved_code _ _ hp a
end Trifference.Rescue
