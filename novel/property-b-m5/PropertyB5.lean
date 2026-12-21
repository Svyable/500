/-
  Property B for 5-uniform hypergraphs: m(5) ≤ 51.

  The witness is the Abbott–Hanson (1969) construction: the Fano plane on
  vertices 0–6 is the 3-uniform core, U = 7–11, V = 12–16.
  The non-2-colorability is checked by the Lean kernel (`decide +kernel`,
  no compiled evaluation) over all 2^17 colourings, split into 32 blocks.
-/
namespace ProofAtlas500.PropertyB

/-- An edge is monochromatic under `f` when all its vertices get one colour. -/
def IsMonochromatic {n : Nat} (f : Fin n → Bool) (e : List (Fin n)) : Prop :=
  ∃ b : Bool, ∀ x ∈ e, f x = b

/-- A hypergraph (list of edges) is 2-colourable (has Property B) when some
colouring leaves no edge monochromatic. -/
def TwoColorable {n : Nat} (E : List (List (Fin n))) : Prop :=
  ∃ f : Fin n → Bool, ∀ e ∈ E, ¬ IsMonochromatic f e

/-- The 51 edges of the Abbott–Hanson hypergraph. -/
def ah51 : List (List (Fin 17)) := [
    [0, 1, 2, 7, 12],
    [0, 3, 4, 7, 12],
    [0, 5, 6, 7, 12],
    [1, 3, 5, 7, 12],
    [1, 4, 6, 7, 12],
    [2, 3, 6, 7, 12],
    [2, 4, 5, 7, 12],
    [0, 1, 2, 8, 13],
    [0, 3, 4, 8, 13],
    [0, 5, 6, 8, 13],
    [1, 3, 5, 8, 13],
    [1, 4, 6, 8, 13],
    [2, 3, 6, 8, 13],
    [2, 4, 5, 8, 13],
    [0, 1, 2, 9, 14],
    [0, 3, 4, 9, 14],
    [0, 5, 6, 9, 14],
    [1, 3, 5, 9, 14],
    [1, 4, 6, 9, 14],
    [2, 3, 6, 9, 14],
    [2, 4, 5, 9, 14],
    [0, 1, 2, 10, 15],
    [0, 3, 4, 10, 15],
    [0, 5, 6, 10, 15],
    [1, 3, 5, 10, 15],
    [1, 4, 6, 10, 15],
    [2, 3, 6, 10, 15],
    [2, 4, 5, 10, 15],
    [0, 1, 2, 11, 16],
    [0, 3, 4, 11, 16],
    [0, 5, 6, 11, 16],
    [1, 3, 5, 11, 16],
    [1, 4, 6, 11, 16],
    [2, 3, 6, 11, 16],
    [2, 4, 5, 11, 16],
    [7, 8, 9, 10, 11],
    [7, 13, 14, 15, 16],
    [8, 12, 14, 15, 16],
    [9, 12, 13, 15, 16],
    [10, 12, 13, 14, 16],
    [11, 12, 13, 14, 15],
    [9, 10, 11, 12, 13],
    [8, 10, 11, 12, 14],
    [8, 9, 11, 12, 15],
    [8, 9, 10, 12, 16],
    [7, 10, 11, 13, 14],
    [7, 9, 11, 13, 15],
    [7, 9, 10, 13, 16],
    [7, 8, 11, 14, 15],
    [7, 8, 10, 14, 16],
    [7, 8, 9, 15, 16]]

def maskOf {n : Nat} (e : List (Fin n)) : Nat := e.foldr (fun i acc => 2 ^ i.val ||| acc) 0

def leaf (c : Nat) : Bool :=
  ah51.any fun e => (c &&& maskOf e == maskOf e) || (c &&& maskOf e == 0)

def go : Nat → Nat → Bool
  | 0, acc => leaf acc
  | k + 1, acc => go k acc && go k (acc + 2 ^ k)
theorem block_0 : go 12 (0 + 0 * 2 ^ 12) = true := by decide +kernel
theorem block_1 : go 12 (0 + 1 * 2 ^ 12) = true := by decide +kernel
theorem block_2 : go 12 (0 + 2 * 2 ^ 12) = true := by decide +kernel
theorem block_3 : go 12 (0 + 3 * 2 ^ 12) = true := by decide +kernel
theorem block_4 : go 12 (0 + 4 * 2 ^ 12) = true := by decide +kernel
theorem block_5 : go 12 (0 + 5 * 2 ^ 12) = true := by decide +kernel
theorem block_6 : go 12 (0 + 6 * 2 ^ 12) = true := by decide +kernel
theorem block_7 : go 12 (0 + 7 * 2 ^ 12) = true := by decide +kernel
theorem block_8 : go 12 (0 + 8 * 2 ^ 12) = true := by decide +kernel
theorem block_9 : go 12 (0 + 9 * 2 ^ 12) = true := by decide +kernel
theorem block_10 : go 12 (0 + 10 * 2 ^ 12) = true := by decide +kernel
theorem block_11 : go 12 (0 + 11 * 2 ^ 12) = true := by decide +kernel
theorem block_12 : go 12 (0 + 12 * 2 ^ 12) = true := by decide +kernel
theorem block_13 : go 12 (0 + 13 * 2 ^ 12) = true := by decide +kernel
theorem block_14 : go 12 (0 + 14 * 2 ^ 12) = true := by decide +kernel
theorem block_15 : go 12 (0 + 15 * 2 ^ 12) = true := by decide +kernel
theorem block_16 : go 12 (0 + 16 * 2 ^ 12) = true := by decide +kernel
theorem block_17 : go 12 (0 + 17 * 2 ^ 12) = true := by decide +kernel
theorem block_18 : go 12 (0 + 18 * 2 ^ 12) = true := by decide +kernel
theorem block_19 : go 12 (0 + 19 * 2 ^ 12) = true := by decide +kernel
theorem block_20 : go 12 (0 + 20 * 2 ^ 12) = true := by decide +kernel
theorem block_21 : go 12 (0 + 21 * 2 ^ 12) = true := by decide +kernel
theorem block_22 : go 12 (0 + 22 * 2 ^ 12) = true := by decide +kernel
theorem block_23 : go 12 (0 + 23 * 2 ^ 12) = true := by decide +kernel
theorem block_24 : go 12 (0 + 24 * 2 ^ 12) = true := by decide +kernel
theorem block_25 : go 12 (0 + 25 * 2 ^ 12) = true := by decide +kernel
theorem block_26 : go 12 (0 + 26 * 2 ^ 12) = true := by decide +kernel
theorem block_27 : go 12 (0 + 27 * 2 ^ 12) = true := by decide +kernel
theorem block_28 : go 12 (0 + 28 * 2 ^ 12) = true := by decide +kernel
theorem block_29 : go 12 (0 + 29 * 2 ^ 12) = true := by decide +kernel
theorem block_30 : go 12 (0 + 30 * 2 ^ 12) = true := by decide +kernel
theorem block_31 : go 12 (0 + 31 * 2 ^ 12) = true := by decide +kernel

theorem go_succ (k acc : Nat) :
    go (k + 1) acc = true ↔ go k acc = true ∧ go k (acc + 2 ^ k) = true := by
  simp [go]

theorem go_sound : ∀ k acc, go k acc = true → ∀ d, d < 2 ^ k → leaf (acc + d) = true
  | 0, acc, h, d, hd => by
      have hd0 : d = 0 := by simp at hd; omega
      subst hd0
      simpa [go] using h
  | k + 1, acc, h, d, hd => by
      rw [go_succ] at h
      by_cases hdk : d < 2 ^ k
      · exact go_sound k acc h.1 d hdk
      · have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2 : d - 2 ^ k < 2 ^ k := by omega
        have := go_sound k (acc + 2 ^ k) h.2 (d - 2 ^ k) h2
        have e : acc + 2 ^ k + (d - 2 ^ k) = acc + d := by omega
        rwa [e] at this

theorem go_of_blocks (k : Nat) : ∀ j acc,
    (∀ a, a < 2 ^ j → go k (acc + a * 2 ^ k) = true) → go (k + j) acc = true
  | 0, acc, h => by simpa using h 0 (by decide)
  | j + 1, acc, h => by
      rw [← Nat.add_assoc, go_succ]
      have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      constructor
      · exact go_of_blocks k j acc fun a ha => h a (by omega)
      · refine go_of_blocks k j (acc + 2 ^ (k + j)) fun a ha => ?_
        have e : acc + 2 ^ (k + j) + a * 2 ^ k = acc + (a + 2 ^ j) * 2 ^ k := by
          rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ j)]; ac_rfl
        rw [e]; exact h _ (by omega)

theorem all_blocks : ∀ a, a < 2 ^ 5 → go 12 (0 + a * 2 ^ 12) = true
  | 0, _ => block_0
  | 1, _ => block_1
  | 2, _ => block_2
  | 3, _ => block_3
  | 4, _ => block_4
  | 5, _ => block_5
  | 6, _ => block_6
  | 7, _ => block_7
  | 8, _ => block_8
  | 9, _ => block_9
  | 10, _ => block_10
  | 11, _ => block_11
  | 12, _ => block_12
  | 13, _ => block_13
  | 14, _ => block_14
  | 15, _ => block_15
  | 16, _ => block_16
  | 17, _ => block_17
  | 18, _ => block_18
  | 19, _ => block_19
  | 20, _ => block_20
  | 21, _ => block_21
  | 22, _ => block_22
  | 23, _ => block_23
  | 24, _ => block_24
  | 25, _ => block_25
  | 26, _ => block_26
  | 27, _ => block_27
  | 28, _ => block_28
  | 29, _ => block_29
  | 30, _ => block_30
  | 31, _ => block_31
  | _ + 32, h => absurd h (by omega)

theorem go17 : go 17 0 = true := go_of_blocks 12 5 0 all_blocks

theorem exists_code : ∀ (n : Nat) (f : Fin n → Bool),
    ∃ c, c < 2 ^ n ∧ ∀ i : Fin n, c.testBit i.val = f i
  | 0, _ => ⟨0, by decide, fun i => i.elim0⟩
  | n + 1, f => by
    obtain ⟨c, hc, h⟩ := exists_code n (fun i => f i.succ)
    refine ⟨2 * c + (f 0).toNat, ?_, ?_⟩
    · have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
      rw [Nat.pow_succ]; omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · cases f 0 <;> simp [Nat.testBit_zero]
      · have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
        have hdiv : (2 * c + (f 0).toNat) / 2 = c := by omega
        rw [Fin.val_succ, Nat.testBit_succ, hdiv]
        exact h j

theorem testBit_maskOf {n : Nat} (e : List (Fin n)) (x : Fin n) (hx : x ∈ e) :
    (maskOf e).testBit x.val = true := by
  induction e with
  | nil => cases hx
  | cons i t ih =>
    have hm : maskOf (i :: t) = 2 ^ i.val ||| maskOf t := rfl
    rw [hm, Nat.testBit_or]
    rcases List.mem_cons.1 hx with rfl | h
    · simp [Nat.testBit_two_pow_self]
    · simp [ih h]

/-- Soundness of the bitmask test: if some edge passes the bitmask test for
the code `c` of `f`, that edge is monochromatic under `f`. -/
theorem mono_of_any {n : Nat} (f : Fin n → Bool) (c : Nat)
    (hcf : ∀ i : Fin n, c.testBit i.val = f i) (E : List (List (Fin n)))
    (h : (E.any fun e => (c &&& maskOf e == maskOf e) || (c &&& maskOf e == 0)) = true) :
    ∃ e ∈ E, IsMonochromatic f e := by
  obtain ⟨e, he, hm⟩ := List.any_eq_true.1 h
  refine ⟨e, he, ?_⟩
  rcases Bool.or_eq_true_iff.1 hm with h1 | h1
  · refine ⟨true, fun x hx => ?_⟩
    have h2 : (c &&& maskOf e).testBit x.val = (maskOf e).testBit x.val := by
      rw [beq_iff_eq.1 h1]
    rw [Nat.testBit_and, testBit_maskOf e x hx] at h2
    rw [← hcf x]; simpa using h2
  · refine ⟨false, fun x hx => ?_⟩
    have h2 : (c &&& maskOf e).testBit x.val = (0 : Nat).testBit x.val := by
      rw [beq_iff_eq.1 h1]
    rw [Nat.testBit_and, testBit_maskOf e x hx, Nat.zero_testBit] at h2
    rw [← hcf x]; simpa using h2

/-- The Abbott–Hanson hypergraph does not have Property B. -/
theorem ah51_not_twoColorable : ¬ TwoColorable ah51 := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hc, hcf⟩ := exists_code 17 f
  have hl := go_sound 17 0 go17 c hc
  rw [Nat.zero_add] at hl
  obtain ⟨e, he, hm⟩ := mono_of_any f c hcf ah51 hl
  exact hf e he hm

/-- **m(5) ≤ 51.** There is a 5-uniform hypergraph with 51 distinct edges
that is not 2-colourable. -/
theorem m5_le_51 : ∃ E : List (List (Fin 17)), E.length = 51 ∧ E.Nodup ∧
    (∀ e ∈ E, e.length = 5 ∧ e.Pairwise (· < ·)) ∧ ¬ TwoColorable E :=
  ⟨ah51, by decide +kernel, by decide +kernel, by decide +kernel, ah51_not_twoColorable⟩


/-
  The U–V block of the Abbott–Hanson construction for n = 5.

  Vertices of the block: u_i = i and v_i = i + 5 (i < 5).  Its 16 edges are
  U, U_K ∪ V̄_K for |K| = 1 and V_K ∪ Ū_K for |K| = 2.

  In the construction each pair {u_i, v_i} is joined to triples T of the core.
  For a colouring of the core, put r_i = "some triple joined to pair i is all
  red" and b_i likewise for blue.  Then pair i may not be red–red when r_i holds
  and may not be blue–blue when b_i holds.  `forcesMono_iff` says exactly which
  flag patterns (r, b) force a monochromatic edge of the block.
-/

def parity : List (List (Fin 10)) := [
    [0, 1, 2, 3, 4],
    [0, 6, 7, 8, 9],
    [1, 5, 7, 8, 9],
    [2, 5, 6, 8, 9],
    [3, 5, 6, 7, 9],
    [4, 5, 6, 7, 8],
    [2, 3, 4, 5, 6],
    [1, 3, 4, 5, 7],
    [1, 2, 4, 5, 8],
    [1, 2, 3, 5, 9],
    [0, 3, 4, 6, 7],
    [0, 2, 4, 6, 8],
    [0, 2, 3, 6, 9],
    [0, 1, 4, 7, 8],
    [0, 1, 3, 7, 9],
    [0, 1, 2, 8, 9]]

def u (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩
def v (i : Fin 5) : Fin 10 := ⟨i.val + 5, by omega⟩

/-- The colouring `f` respects the flags `r`, `b` (bit `i` of `r` is r_i). -/
def Allowed (r b : Nat) (f : Fin 10 → Bool) : Prop :=
  ∀ i : Fin 5, (r.testBit i.val = true → ¬ (f (u i) = true ∧ f (v i) = true)) ∧
    (b.testBit i.val = true → ¬ (f (u i) = false ∧ f (v i) = false))

/-- Every colouring of the block that respects the flags has a monochromatic edge. -/
def ForcesMono (r b : Nat) : Prop :=
  ∀ f : Fin 10 → Bool, Allowed r b f → ∃ e ∈ parity, IsMonochromatic f e

/-- The three shapes: all r, all b, or r and b together at four of the five pairs. -/
def Shape (r b : Nat) : Prop :=
  (∀ i : Fin 5, r.testBit i.val = true) ∨ (∀ i : Fin 5, b.testBit i.val = true) ∨
    ∃ k : Fin 5, ∀ i : Fin 5, i ≠ k → r.testBit i.val = true ∧ b.testBit i.val = true

def witnessTable : List (List Nat) := [
    [0, 61, 59, 55, 47],
    [94, 0, 91, 87, 79],
    [158, 157, 0, 151, 143],
    [286, 285, 283, 0, 271],
    [542, 541, 539, 535, 0]]

def witness (i j : Fin 5) : Fin 10 → Bool :=
  fun x => ((witnessTable.getD i.val []).getD j.val 0).testBit x.val

instance instDecidableIsMonochromatic {n : Nat} (f : Fin n → Bool) (e : List (Fin n)) :
    Decidable (IsMonochromatic f e) :=
  decidable_of_iff (((e.all fun x => f x) || (e.all fun x => !f x)) = true) <| by
    simp only [Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true']
    constructor
    · rintro (h | h)
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb

def leafP (c : Nat) : Bool :=
  parity.any fun e => (c &&& maskOf e == maskOf e) || (c &&& maskOf e == 0)

def allowedBits (r b c : Nat) : Bool :=
  (List.range 5).all fun i =>
    !(r.testBit i && c.testBit i && c.testBit (i + 5)) &&
      !(b.testBit i && !c.testBit i && !c.testBit (i + 5))

def checkPattern (r b : Nat) : Bool :=
  (List.range 1024).all fun c => !allowedBits r b c || leafP c

theorem forcesMono_of_check (r b : Nat) (h : checkPattern r b = true) : ForcesMono r b := by
  intro f hf
  obtain ⟨c, hc, hcf⟩ := exists_code 10 f
  have hc' := List.all_eq_true.1 h c (List.mem_range.2 hc)
  have ha : allowedBits r b c = true := by
    unfold allowedBits
    rw [List.all_eq_true]
    intro i hi
    have hi5 := List.mem_range.1 hi
    have h1 := hf ⟨i, hi5⟩
    have e1 : c.testBit i = f (u ⟨i, hi5⟩) := hcf (u ⟨i, hi5⟩)
    have e2 : c.testBit (i + 5) = f (v ⟨i, hi5⟩) := hcf (v ⟨i, hi5⟩)
    rw [e1, e2]
    revert h1
    cases r.testBit i <;> cases b.testBit i <;> cases f (u ⟨i, hi5⟩) <;>
      cases f (v ⟨i, hi5⟩) <;> simp
  rw [ha] at hc'
  unfold leafP at hc'
  exact mono_of_any f c hcf parity (by simpa using hc')

theorem forcesMono_mono {r b r' b' : Nat}
    (hr : ∀ i : Fin 5, r.testBit i.val = true → r'.testBit i.val = true)
    (hb : ∀ i : Fin 5, b.testBit i.val = true → b'.testBit i.val = true)
    (h : ForcesMono r b) : ForcesMono r' b' :=
  fun f hf => h f fun i => ⟨fun hri => (hf i).1 (hr i hri), fun hbi => (hf i).2 (hb i hbi)⟩

theorem check_all_r : checkPattern 31 0 = true := by decide +kernel
theorem check_all_b : checkPattern 0 31 = true := by decide +kernel
theorem check_four : ∀ k : Fin 5, checkPattern (31 - 2 ^ k.val) (31 - 2 ^ k.val) = true := by
  decide +kernel
theorem four_bits : ∀ k i : Fin 5, (31 - 2 ^ k.val).testBit i.val = true → i ≠ k := by
  decide +kernel

theorem witness_facts : ∀ i j : Fin 5, i ≠ j →
    (∀ e ∈ parity, ¬ IsMonochromatic (witness i j) e) ∧
    (∀ i' : Fin 5, i' ≠ i → ¬ (witness i j (u i') = true ∧ witness i j (v i') = true)) ∧
    (∀ j' : Fin 5, j' ≠ j → ¬ (witness i j (u j') = false ∧ witness i j (v j') = false)) := by
  decide +kernel

theorem shape_of_forcesMono (r b : Nat) (h : ForcesMono r b) : Shape r b := by
  refine Classical.byContradiction fun hs => ?_
  have h1 : ¬ ∀ i : Fin 5, r.testBit i.val = true := fun h' => hs (Or.inl h')
  have h2 : ¬ ∀ i : Fin 5, b.testBit i.val = true := fun h' => hs (Or.inr (Or.inl h'))
  have h3 : ¬ ∃ k : Fin 5, ∀ i : Fin 5, i ≠ k → r.testBit i.val = true ∧ b.testBit i.val = true :=
    fun h' => hs (Or.inr (Or.inr h'))
  have hpair : ∃ i j : Fin 5, i ≠ j ∧ r.testBit i.val = false ∧ b.testBit j.val = false := by
    obtain ⟨i, hi⟩ := Classical.not_forall.1 h1
    obtain ⟨j, hj⟩ := Classical.not_forall.1 h2
    simp only [Bool.not_eq_true] at hi hj
    by_cases hij : i = j
    · subst hij
      have := fun h' => h3 ⟨i, h'⟩
      obtain ⟨i', hi'⟩ := Classical.not_forall.1 this
      obtain ⟨hne, hrb⟩ := Classical.not_imp.1 hi'
      cases hr : r.testBit i'.val
      · exact ⟨i', i, hne, hr, hj⟩
      · cases hb' : b.testBit i'.val
        · exact ⟨i, i', fun e => hne e.symm, hi, hb'⟩
        · exact absurd ⟨hr, hb'⟩ hrb
    · exact ⟨i, j, hij, hi, hj⟩
  obtain ⟨i, j, hij, hri, hbj⟩ := hpair
  obtain ⟨hW, hR, hB⟩ := witness_facts i j hij
  obtain ⟨e, he, hm⟩ := h (witness i j) fun i' =>
    ⟨fun hr' hboth => hR i' (fun heq => by subst heq; simp [hri] at hr') hboth,
     fun hb' hboth => hB i' (fun heq => by subst heq; simp [hbj] at hb') hboth⟩
  exact hW e he hm

theorem forcesMono_of_shape (r b : Nat) (h : Shape r b) : ForcesMono r b := by
  rcases h with hr | hb | ⟨k, hk⟩
  · exact forcesMono_mono (fun i _ => hr i) (fun i h' => by simp at h') (forcesMono_of_check _ _ check_all_r)
  · exact forcesMono_mono (fun i h' => by simp at h') (fun i _ => hb i) (forcesMono_of_check _ _ check_all_b)
  · exact forcesMono_mono (fun i h' => (hk i (four_bits k i h')).1)
      (fun i h' => (hk i (four_bits k i h')).2) (forcesMono_of_check _ _ (check_four k))

/-- **The U–V block lemma.** A flag pattern forces a monochromatic edge of the
16-edge block exactly when it has one of the three shapes. -/
theorem forcesMono_iff (r b : Nat) : ForcesMono r b ↔ Shape r b :=
  ⟨shape_of_forcesMono r b, forcesMono_of_shape r b⟩

end ProofAtlas500.PropertyB

#print axioms ProofAtlas500.PropertyB.m5_le_51
#print axioms ProofAtlas500.PropertyB.forcesMono_iff
