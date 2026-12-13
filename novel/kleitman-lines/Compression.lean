/- Adapted from Svyable/500 novel/e14-4-kleitman/E14.lean, compression section.
Ground size and matching size are parameters. A pairwise list checks the matching. -/
namespace EK19
variable {N S : Nat}
def Disj (a b : Nat) : Prop := a &&& b = 0
def Closed (N : Nat) (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ i j, i < j → j < N →
    Nat.testBit m j = true → Nat.testBit m i = false →
    (m ^^^ (2 ^ i ^^^ 2 ^ j)) ∈ F
theorem not_both_of_disj {a b : Nat} (h : Disj a b) (k : Nat) :
    ¬ (Nat.testBit a k = true ∧ Nat.testBit b k = true) := by
  intro hab
  have h1 : Nat.testBit (a &&& b) k = true := by
    simp [Nat.testBit_and, hab.1, hab.2]
  rw [h] at h1
  simp at h1
def swap (i j m : Nat) : Nat := m ^^^ (2 ^ i ^^^ 2 ^ j)


theorem swap_swap (i j m : Nat) : swap i j (swap i j m) = m := by
  unfold swap
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem swap_inj {i j a b : Nat} (h : swap i j a = swap i j b) : a = b := by
  have := congrArg (swap i j) h
  rwa [swap_swap, swap_swap] at this

theorem testBit_swap_of_ne {i j m k : Nat} (hi : i ≠ k) (hj : j ≠ k) :
    Nat.testBit (swap i j m) k = Nat.testBit m k := by
  simp [swap, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hi,
    Nat.testBit_two_pow_of_ne hj]

theorem testBit_swap_i {i j m : Nat} (h : i ≠ j) :
    Nat.testBit (swap i j m) i = !Nat.testBit m i := by
  simp [swap, Nat.testBit_xor, Nat.testBit_two_pow_self,
    Nat.testBit_two_pow_of_ne (Ne.symm h)]

theorem testBit_swap_j {i j m : Nat} (h : i ≠ j) :
    Nat.testBit (swap i j m) j = !Nat.testBit m j := by
  simp [swap, Nat.testBit_xor, Nat.testBit_two_pow_self,
    Nat.testBit_two_pow_of_ne h]

theorem swap_lt {i j m : Nat} (hi : i < N) (hj : j < N) (h : m < 2 ^ N) :
    swap i j m < 2 ^ N := by
  have h14 : swap i j m < 2 ^ N := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    rw [testBit_swap_of_ne (by omega) (by omega)]
    apply Nat.testBit_lt_two_pow
    calc m < 2 ^ N := h
    _ = 2 ^ N := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  calc swap i j m < 2 ^ N := h14
  _ = 2 ^ N := rfl

theorem disj_of_not_both {a b : Nat}
    (h : ∀ k, ¬ (Nat.testBit a k = true ∧ Nat.testBit b k = true)) :
    Disj a b := by
  unfold Disj
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ha : Nat.testBit a k <;> cases hb : Nat.testBit b k
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨ha, hb⟩ (h k)

theorem eq_zero_of_disj_self {a : Nat} (h : Disj a a) : a = 0 := by
  unfold Disj at h
  rwa [Nat.and_self] at h

/- Weight: sum of set-bit positions below n. -/
def cwt : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => cwt n m + (Nat.testBit m n).toNat * n

theorem cwt_swap_aux {i j m : Nat} (hij : i < j)
    (hj : Nat.testBit m j = true) (hi : Nat.testBit m i = false) :
    ∀ n, cwt n (swap i j m) + (if j < n then j else 0)
      = cwt n m + (if i < n then i else 0) := by
  intro n
  induction n with
  | zero => simp [cwt]
  | succ n ih =>
    have hbit : ∀ k, k ≠ i → k ≠ j →
        Nat.testBit (swap i j m) k = Nat.testBit m k :=
      fun k hk1 hk2 => testBit_swap_of_ne (Ne.symm hk1) (Ne.symm hk2)
    by_cases hn_i : n = i
    · rw [hn_i] at ih ⊢
      have h1 : Nat.testBit (swap i j m) i = true := by
        rw [testBit_swap_i (by omega), hi]; rfl
      have e1 : (if j < i + 1 then j else 0) = 0 := by
        simp [show ¬ (j < i + 1) by omega]
      have e2 : (if j < i then j else 0) = 0 := by
        simp [show ¬ (j < i) by omega]
      have e3 : (if i < i + 1 then i else 0) = i := by
        simp [show i < i + 1 by omega]
      have e4 : (if i < i then i else 0) = 0 := by
        simp [show ¬ (i < i) by omega]
      rw [e2, e4] at ih
      simp only [cwt, h1, hi, show (true).toNat = 1 from rfl, show (false).toNat = 0 from rfl]
      rw [e1, e3]
      omega
    · by_cases hn_j : n = j
      · rw [hn_j] at ih ⊢
        have h1 : Nat.testBit (swap i j m) j = false := by
          rw [testBit_swap_j (by omega), hj]; rfl
        have e1 : (if j < j + 1 then j else 0) = j := by
          simp [show j < j + 1 by omega]
        have e2 : (if j < j then j else 0) = 0 := by
          simp [show ¬ (j < j) by omega]
        have e3 : (if i < j + 1 then i else 0) = i := by
          simp [show i < j + 1 by omega]
        have e4 : (if i < j then i else 0) = i := by simp [hij]
        rw [e2, e4] at ih
        simp only [cwt, h1, hj, show (true).toNat = 1 from rfl, show (false).toNat = 0 from rfl]
        rw [e1, e3]
        omega
      · have hb := hbit n hn_i hn_j
        simp only [cwt, hb]
        have e1 : (if j < n + 1 then j else 0) = (if j < n then j else 0) := by
          by_cases hjn : j < n
          · simp [hjn, show j < n + 1 by omega]
          · simp [hjn, show ¬ j < n + 1 by omega]
        have e2 : (if i < n + 1 then i else 0) = (if i < n then i else 0) := by
          by_cases hin : i < n
          · simp [hin, show i < n + 1 by omega]
          · simp [hin, show ¬ i < n + 1 by omega]
        rw [e1, e2]
        omega

theorem cwt_swap_lt {i j m : Nat} (hij : i < j) (hj14 : j < N)
    (hj : Nat.testBit m j = true) (hi : Nat.testBit m i = false) :
    cwt N (swap i j m) < cwt N m := by
  have h := cwt_swap_aux hij hj hi N
  simp only [hj14, show i < N by omega, ite_true] at h
  omega

/- List helpers -/
theorem nodup_map_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      have : a = b := hinj a (List.mem_cons_self) b
        (List.mem_cons_of_mem a hb) hfb.symm
      exact hnd.1 (this ▸ hb)
    · exact ih hnd.2 (fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)

theorem sum_le_sum_nat {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sum_lt_sum {α : Type} {l : List α} {f g : α → Nat} {m : α}
    (h : ∀ x ∈ l, f x ≤ g x) (hm : m ∈ l) (hlt : f m < g m) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases ham : a = m
    · subst ham
      have h2 := sum_le_sum_nat (l := l) (f := f) (g := g)
        (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega
    · have hm' : m ∈ l := by
        cases List.mem_cons.mp hm with
        | inl h => exact absurd h.symm ham
        | inr h => exact h
      have h1 := h a (List.mem_cons_self)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hm'
      omega

/- (i,j)-compression -/
section Compression
variable {i j : Nat} {F : List Nat}

def mov (i j : Nat) (F : List Nat) (m : Nat) : Bool :=
  Nat.testBit m j && !Nat.testBit m i && decide (swap i j m ∉ F)

def comp (i j : Nat) (F : List Nat) (m : Nat) : Nat :=
  if mov i j F m then swap i j m else m

theorem mov_spec {m : Nat} :
    mov i j F m = true ↔
      Nat.testBit m j = true ∧ Nat.testBit m i = false ∧ swap i j m ∉ F := by
  unfold mov
  simp [Bool.and_eq_true, and_assoc]

theorem comp_of_mov {m : Nat} (h : mov i j F m = true) :
    comp i j F m = swap i j m := by simp [comp, h]

theorem comp_of_not_mov {m : Nat} (h : mov i j F m = false) :
    comp i j F m = m := by simp [comp, h]

theorem comp_injOn (a b : Nat) (ha : a ∈ F) (hb : b ∈ F)
    (h : comp i j F a = comp i j F b) : a = b := by
  by_cases hma : mov i j F a = true
  · by_cases hmb : mov i j F b = true
    · rw [comp_of_mov hma, comp_of_mov hmb] at h
      exact swap_inj h
    · have hmb' : mov i j F b = false := by
        cases h' : mov i j F b with
        | false => rfl
        | true => exact absurd h' hmb
      rw [comp_of_mov hma, comp_of_not_mov hmb'] at h
      exact absurd (h ▸ hb) (mov_spec.mp hma).2.2
  · have hma' : mov i j F a = false := by
      cases h' : mov i j F a with
      | false => rfl
      | true => exact absurd h' hma
    by_cases hmb : mov i j F b = true
    · rw [comp_of_not_mov hma', comp_of_mov hmb] at h
      exact absurd (h.symm ▸ ha) (mov_spec.mp hmb).2.2
    · have hmb' : mov i j F b = false := by
        cases h' : mov i j F b with
        | false => rfl
        | true => exact absurd h' hmb
      rwa [comp_of_not_mov hma', comp_of_not_mov hmb'] at h

theorem comp_lt (hi : i < N) (hj : j < N)
    (hlt : ∀ m ∈ F, m < 2 ^ N) {m : Nat} (hm : m ∈ F) :
    comp i j F m < 2 ^ N := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    exact swap_lt hi hj (hlt m hm)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact hlt m hm

theorem cwt_comp_le (hij : i < j) (hj14 : j < N) (m : Nat) :
    cwt N (comp i j F m) ≤ cwt N m := by
  by_cases hmov : mov i j F m = true
  · rw [comp_of_mov hmov]
    have hspec := mov_spec.mp hmov
    exact Nat.le_of_lt (cwt_swap_lt hij hj14 hspec.1 hspec.2.1)
  · have h' : mov i j F m = false := by
      cases h'' : mov i j F m with
      | false => rfl
      | true => exact absurd h'' hmov
    rw [comp_of_not_mov h']
    exact Nat.le_refl _

theorem cwt_comp_lt_of_mov (hij : i < j) (hj14 : j < N) {m : Nat}
    (hmov : mov i j F m = true) :
    cwt N (comp i j F m) < cwt N m := by
  rw [comp_of_mov hmov]
  have hspec := mov_spec.mp hmov
  exact cwt_swap_lt hij hj14 hspec.1 hspec.2.1

/- Representative of a compressed-family member back in F. -/
def rep (i j : Nat) (x : Nat) : Nat :=
  if Nat.testBit x i = Nat.testBit x j then x else swap i j x

theorem rep_bit_i (hij : i ≠ j) (x : Nat) :
    Nat.testBit (rep i j x) i = Nat.testBit x j := by
  unfold rep
  by_cases h : Nat.testBit x i = Nat.testBit x j
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [testBit_swap_i hij]
    cases hi : Nat.testBit x i <;> cases hj : Nat.testBit x j <;> simp_all

theorem rep_bit_j (hij : i ≠ j) (x : Nat) :
    Nat.testBit (rep i j x) j = Nat.testBit x i := by
  unfold rep
  by_cases h : Nat.testBit x i = Nat.testBit x j
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [testBit_swap_j hij]
    cases hi : Nat.testBit x i <;> cases hj : Nat.testBit x j <;> simp_all

theorem rep_bit_of_ne {x k : Nat} (hi : k ≠ i) (hj : k ≠ j) :
    Nat.testBit (rep i j x) k = Nat.testBit x k := by
  unfold rep
  by_cases h : Nat.testBit x i = Nat.testBit x j
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    exact testBit_swap_of_ne (Ne.symm hi) (Ne.symm hj)

theorem rep_eq_zero {x : Nat} (hij : i ≠ j) (h : rep i j x = 0) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hki : k = i
  · subst hki
    have := rep_bit_j hij x
    rw [h] at this
    simp only [Nat.zero_testBit] at this
    rw [Nat.zero_testBit]
    exact this.symm
  · by_cases hkj : k = j
    · subst hkj
      have := rep_bit_i hij x
      rw [h] at this
      simp only [Nat.zero_testBit] at this
      rw [Nat.zero_testBit]
      exact this.symm
    · have := rep_bit_of_ne (x := x) hki hkj
      rw [h] at this
      simp only [Nat.zero_testBit] at this
      rw [Nat.zero_testBit]
      exact this.symm

/-- Facts about a member `x` of the compressed family, given a distinguished
compressed member `a ∉ F` disjoint from (or equal to) `x`. -/
theorem rep_mem (hij : i < j) {a x : Nat}
    (haG : a ∈ F.map (comp i j F)) (haF : a ∉ F)
    (hxG : x ∈ F.map (comp i j F))
    (hax : x = a ∨ Disj a x) :
    rep i j x ∈ F := by
  have hij' : i ≠ j := by omega
  -- distinguished compressed member has bits i=true, j=false, swap a ∈ F
  obtain ⟨ma, hmaF, hma⟩ := List.mem_map.mp haG
  have hmov_a : mov i j F ma = true := by
    apply Classical.byContradiction; intro hcon
    have h' : mov i j F ma = false := by
      cases h'' : mov i j F ma with
      | false => rfl
      | true => exact absurd h'' hcon
    rw [comp_of_not_mov h'] at hma
    exact haF (hma ▸ hmaF)
  have hspec_a := mov_spec.mp hmov_a
  have ha_eq : a = swap i j ma := by rw [← hma, comp_of_mov hmov_a]
  have hai : Nat.testBit a i = true := by
    rw [ha_eq, testBit_swap_i hij', hspec_a.2.1]; rfl
  have haj : Nat.testBit a j = false := by
    rw [ha_eq, testBit_swap_j hij', hspec_a.1]; rfl
  have hswap_a : swap i j a ∈ F := by
    rw [ha_eq, swap_swap]; exact hmaF
  obtain ⟨mx, hmxF, hmx⟩ := List.mem_map.mp hxG
  unfold rep
  by_cases hbits : Nat.testBit x i = Nat.testBit x j
  · simp only [hbits, ite_true]
    -- x ∈ F, else x compressed with unequal bits
    apply Classical.byContradiction; intro hxF
    have hmov_x : mov i j F mx = true := by
      apply Classical.byContradiction; intro hcon
      have h' : mov i j F mx = false := by
        cases h'' : mov i j F mx with
        | false => rfl
        | true => exact absurd h'' hcon
      rw [comp_of_not_mov h'] at hmx
      exact hxF (hmx ▸ hmxF)
    have hspec_x := mov_spec.mp hmov_x
    have hx_eq : x = swap i j mx := by rw [← hmx, comp_of_mov hmov_x]
    have hxi : Nat.testBit x i = true := by
      rw [hx_eq, testBit_swap_i hij', hspec_x.2.1]; rfl
    have hxj : Nat.testBit x j = false := by
      rw [hx_eq, testBit_swap_j hij', hspec_x.1]; rfl
    rw [hxi, hxj] at hbits
    exact Bool.noConfusion hbits
  · simp only [hbits, ite_false]
    -- unequal bits: show swap x ∈ F
    cases hxi : Nat.testBit x i <;> cases hxj : Nat.testBit x j
    · exact absurd (by rw [hxi, hxj]) hbits
    · -- i=false, j=true: x unmoved, swap x ∈ F
      by_cases hmov_x : mov i j F mx = true
      · have hspec_x := mov_spec.mp hmov_x
        have hx_eq : x = swap i j mx := by rw [← hmx, comp_of_mov hmov_x]
        have : Nat.testBit x i = true := by
          rw [hx_eq, testBit_swap_i hij', hspec_x.2.1]; rfl
        rw [hxi] at this; exact Bool.noConfusion this
      · have h' : mov i j F mx = false := by
          cases h'' : mov i j F mx with
          | false => rfl
          | true => exact absurd h'' hmov_x
        rw [comp_of_not_mov h'] at hmx
        -- x = mx ∈ F and mov x = false with bits j/i gives swap x ∈ F
        have hxF : x ∈ F := hmx ▸ hmxF
        apply Classical.byContradiction; intro hswap
        have : mov i j F x = true := mov_spec.mpr ⟨hxj, hxi, hswap⟩
        rw [← hmx] at this
        rw [h'] at this
        exact Bool.noConfusion this
    · -- i=true, j=false
      cases hax with
      | inl hxa =>
        rw [hxa]; exact hswap_a
      | inr hdisj =>
        exact absurd ⟨hai, hxi⟩ (not_both_of_disj hdisj i)
    · exact absurd (by rw [hxi, hxj]) hbits

theorem rep_disj (hij : i < j) {a x y : Nat}
    (haG : a ∈ F.map (comp i j F)) (_haF : a ∉ F)
    (hxG : x ∈ F.map (comp i j F)) (hyG : y ∈ F.map (comp i j F))
    (_hax : x = a ∨ Disj a x) (_hay : y = a ∨ Disj a y)
    (hxy : Disj x y) (hne : x ≠ y) :
    Disj (rep i j x) (rep i j y) ∧ rep i j x ≠ rep i j y := by
  have hij' : i ≠ j := by omega
  have hdisj : Disj (rep i j x) (rep i j y) := by
    apply disj_of_not_both
    intro k hboth
    by_cases hki : k = i
    · subst hki
      rw [rep_bit_i hij', rep_bit_i hij'] at hboth
      exact not_both_of_disj hxy j hboth
    · by_cases hkj : k = j
      · subst hkj
        rw [rep_bit_j hij', rep_bit_j hij'] at hboth
        exact not_both_of_disj hxy i hboth
      · rw [rep_bit_of_ne hki hkj, rep_bit_of_ne hki hkj] at hboth
        exact not_both_of_disj hxy k hboth
  refine ⟨hdisj, fun heq => ?_⟩
  have hx0 : x = 0 := by
    apply rep_eq_zero hij'
    apply eq_zero_of_disj_self
    rw [← heq] at hdisj
    exact hdisj
  have hy0 : y = 0 := by
    apply rep_eq_zero hij'
    apply eq_zero_of_disj_self
    rw [heq] at hdisj
    exact hdisj
  exact hne (by rw [hx0, hy0])

def Sep (x y : Nat) := Disj x y ∧ x ≠ y
def Free (S : Nat) (f : List Nat) : Prop :=
  ∀ g : List Nat, g ⊆ f → g.Pairwise Sep → g.length = S → False

theorem relate {g : List Nat} (hg : g.Pairwise Sep) {a x : Nat} (ha : a ∈ g) (hx : x ∈ g) :
    x = a ∨ Disj a x := by
  induction g with
  | nil => simp at ha
  | cons b g ih =>
    rw [List.pairwise_cons] at hg
    rcases List.mem_cons.mp ha with rfl | ha2 <;> rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl rfl
    · exact .inr (hg.1 _ hx).1
    · exact .inr (by unfold Disj; rw [Nat.and_comm]; exact (hg.1 _ ha2).1)
    · exact ih hg.2 ha2 hx

theorem no6_comp (hij : i < j) (hn : Free S F) : Free S (F.map (comp i j F)) := by
  intro g sub pw le
  by_cases h : ∃ a ∈ g, a ∉ F
  · obtain ⟨a,ha,hna⟩ := h
    apply hn (g.map (rep i j))
    · intro b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      exact rep_mem hij (sub ha) hna (sub hx) (relate pw ha hx)
    · rw [List.pairwise_map]
      exact pw.imp_of_mem fun hx hy sep =>
        rep_disj hij (sub ha) hna (sub hx) (sub hy) (relate pw ha hx) (relate pw ha hy) sep.1 sep.2
    · simpa
  · exact hn g (fun x hx => Classical.byContradiction fun h' => h ⟨x,hx,h'⟩) pw le
end Compression

def totalCWt (N : Nat) (F : List Nat) : Nat := (F.map (cwt N)).sum

theorem compression_exists_aux :
    ∀ W : Nat, ∀ F : List Nat, totalCWt N F = W →
      F.Nodup → (∀ m ∈ F, m < 2 ^ N) → Free S F →
      ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2 ^ N) ∧ Free S G ∧
        Closed N G ∧ G.length = F.length := by
  intro W
  induction W using Nat.strongRecOn with
  | _ W ih =>
    intro F hW hnd hlt hno4
    by_cases hshift : Closed N F
    · exact ⟨F, hnd, hlt, hno4, hshift, rfl⟩
    · -- extract a violating triple
      have hex : ∃ m, m ∈ F ∧ ∃ i j, i < j ∧ j < N ∧
          Nat.testBit m j = true ∧ Nat.testBit m i = false ∧
          swap i j m ∉ F := by
        apply Classical.byContradiction; intro hcon
        apply hshift
        intro m hm i j hij hj14 hbitj hbiti
        apply Classical.byContradiction; intro hnot
        exact hcon ⟨m, hm, i, j, hij, hj14, hbitj, hbiti, hnot⟩
      obtain ⟨m, hmF, i, j, hij, hj14, hbitj, hbiti, hnot⟩ := hex
      have hmov_m : mov i j F m = true :=
        mov_spec.mpr ⟨hbitj, hbiti, hnot⟩
      have hGnd : (F.map (comp i j F)).Nodup :=
        nodup_map_on hnd (fun a ha b hb hab => comp_injOn a b ha hb hab)
      have hGlt : ∀ x ∈ F.map (comp i j F), x < 2 ^ N := by
        intro x hx
        obtain ⟨y, hyF, hy⟩ := List.mem_map.mp hx
        rw [← hy]
        exact comp_lt (by omega) hj14 hlt hyF
      have hGno4 : Free S (F.map (comp i j F)) := no6_comp hij hno4
      have hGlen : (F.map (comp i j F)).length = F.length := List.length_map _
      have hwt_lt : totalCWt N (F.map (comp i j F)) < totalCWt N F := by
        unfold totalCWt
        rw [List.map_map]
        apply sum_lt_sum (m := m)
        · intro x _
          exact cwt_comp_le hij hj14 x
        · exact hmF
        · exact cwt_comp_lt_of_mov hij hj14 hmov_m
      obtain ⟨H, hHnd, hHlt, hHno4, hHshift, hHlen⟩ :=
        ih (totalCWt N (F.map (comp i j F))) (by omega) (F.map (comp i j F)) rfl hGnd hGlt hGno4
      exact ⟨H, hHnd, hHlt, hHno4, hHshift, by rw [hHlen, hGlen]⟩

theorem compression_exists (F : List Nat) (hnd : F.Nodup)
    (hlt : ∀ m ∈ F, m < 2 ^ N) (hno4 : Free S F) :
    ∃ G : List Nat, G.Nodup ∧ (∀ m ∈ G, m < 2 ^ N) ∧ Free S G ∧
      Closed N G ∧ G.length = F.length :=
  compression_exists_aux (totalCWt N F) F rfl hnd hlt hno4

abbrev No6 := Free 6
end EK19
