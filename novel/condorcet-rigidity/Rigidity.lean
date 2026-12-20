module

public import Init

@[expose] public section
namespace Rigidity
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096


abbrev B := Fin 5
abbrev A := Fin 3
abbrev Matrix := B → B → Nat

/-- g voters on each unordered pair, in any proportions in the two directions. -/
def Balanced (w : Matrix) (g : Nat) : Prop :=
  ∀ i j, i ≠ j → w i j + w j i = g

/-- The six ordered counts on the triangle. -/
structure Triangle where
  ab : Nat
  ac : Nat
  ba : Nat
  bc : Nat
  ca : Nat
  cb : Nat

def first (t : Triangle) (i : A) : Nat :=
  if i = 0 then t.ab+t.ac else if i = 1 then t.ba+t.bc else t.ca+t.cb

def total (t : Triangle) := first t 0 + first t 1 + first t 2

def degree (t : Triangle) (i : A) : Nat :=
  first t i + (if i = 0 then t.ba+t.ca else if i = 1 then t.ab+t.cb else t.ac+t.bc)

/-- Support of a single selected triangle vertex after its worst triangle
outsider spoils the larger of the two incoming counts. -/
def safe (t : Triangle) (i : A) : Nat :=
  first t i + (if i = 0 then min t.ba t.ca else if i = 1 then min t.ab t.cb else min t.ac t.bc)

/-- All committee shapes, indexed by their number of triangle members.
The threshold q is measured in nineteenth-votes, i.e. 19 times the vote count.
There are no ballots crossing the two blocks. A singleton, pair or triple on
the five-side touches respectively 4, 7 or 9 unordered pairs. An outside
vertex can spoil just the votes it sends to selected vertices. -/
def Attain (t : Triangle) (w : Matrix) (g q : Nat) : Prop :=
  (∃ x y z : B, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∀ c, c ≠ x → c ≠ y → c ≠ z →
      q + 19*(w c x + w c y + w c z) ≤ 19*(9*g)) ∨
  (∃ (i : A) (x y : B), x ≠ y ∧
    q ≤ 19*(safe t i + 7*g) ∧
    ∀ c, c ≠ x → c ≠ y →
      q + 19*(w c x + w c y) ≤ 19*(degree t i + 7*g)) ∨
  (∃ (i : A) (x : B),
    q + 19*first t i ≤ 19*(total t + 4*g) ∧
    ∀ c, c ≠ x → q + 19*w c x ≤ 19*(total t + 4*g)) ∨
  q ≤ 19*total t

def target (t : Triangle) (g : Nat) := 10*(total t + 10*g)

def Cycle (t : Triangle) (g : Nat) : Prop :=
  t = ⟨3*g,0,0,3*g,3*g,0⟩ ∨ t = ⟨0,3*g,3*g,0,0,3*g⟩

/-- Every five-vertex orientation has a dominating pair. Apply this to
the edges carrying more than half the pair mass. -/
theorem pair_bound {w : Matrix} {g : Nat} (hw : Balanced w g) :
    ∃ x y : B, x ≠ y ∧ ∀ c, c ≠ x → c ≠ y → 2*(w c x + w c y) ≤ 3*g := by
  apply Classical.byContradiction
  intro hn
  have bad (x y : B) (h : x ≠ y) :
      ∃ c, c ≠ x ∧ c ≠ y ∧ g < 2*w c x ∧ g < 2*w c y := by
    apply Classical.byContradiction
    intro no
    apply hn
    refine ⟨x,y,h,?_⟩
    intro c hc hd
    have hx := hw c x hc
    have hy := hw c y hd
    apply Classical.byContradiction
    intro hbig
    exact no ⟨c,hc,hd,by omega,by omega⟩
  obtain ⟨c,h0,h1,hc0,hc1⟩ := bad 0 1 (by decide)
  have other (x : B) (hx : c ≠ x) :
      ∃ d, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ c ∧ d ≠ x ∧ g < 2*w d x := by
    obtain ⟨d,hd,hx',hbig,hdx⟩ := bad c x hx
    have hc := hw d c hd
    refine ⟨d,?_,?_,hd,hx',hdx⟩
    · intro he; subst d; omega
    · intro he; subst d; omega
  obtain ⟨d,d0,d1,dc,_,_⟩ := other 0 h0
  obtain ⟨e,e0,e1,ec,ed,hed⟩ := other d (Ne.symm dc)
  obtain ⟨f,f0,f1,fc,fe,hfe⟩ := other e (Ne.symm ec)
  have : f = d := by
    have hp (i : B) (ha : i ≠ 0) (hb : i ≠ 1) : 2 ≤ i.val := by
      have h : i.val ≠ 0 := fun e => ha (Fin.ext e)
      have k : i.val ≠ 1 := fun e => hb (Fin.ext e)
      omega
    have hc := hp c h0 h1
    have hd := hp d d0 d1
    have he := hp e e0 e1
    have hf := hp f f0 f1
    simp only [ne_eq, Fin.ext_iff] at dc ec ed fc fe
    apply Fin.ext
    omega
  subst f
  have := hw e d ed
  omega



private theorem crowded {w : Matrix} {g : Nat} (hw : Balanced w g)
    {t : Triangle} (hn : ¬ Attain t w g (target t g + 1)) :
    247*g ≤ 2*target t g ∧
    (∀ i, 19*(safe t i + 7*g) ≤ target t g ∨
      19*(2*degree t i + 11*g) ≤ 2*target t g) ∧
    (∀ i, 19*(total t + 4*g) ≤ target t g + 19*first t i ∨
      19*(total t + 3*g) ≤ target t g) := by
  obtain ⟨x,y,hxy,hpair⟩ := pair_bound hw
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro h
    have hz : ∃ z : B, x ≠ z ∧ y ≠ z := by
      by_cases h0 : x ≠ 0 ∧ y ≠ 0
      · exact ⟨0,h0⟩
      by_cases h1 : x ≠ 1 ∧ y ≠ 1
      · exact ⟨1,h1⟩
      exact ⟨2,(by decide : ∀ a b : Fin 5, ¬(a ≠ 0 ∧ b ≠ 0) → ¬(a ≠ 1 ∧ b ≠ 1) → a ≠ 2 ∧ b ≠ 2) x y h0 h1⟩
    obtain ⟨z,hxz,hyz⟩ := hz
    apply hn
    refine Or.inl ⟨x,y,z,hxy,hxz,hyz,?_⟩
    intro c cx cy cz
    have := hpair c cx cy
    have := hw c z cz
    omega
  · intro i
    apply Classical.byContradiction
    intro h
    apply hn
    refine Or.inr (Or.inl ⟨i,x,y,hxy,by omega,?_⟩)
    intro c cx cy
    have := hpair c cx cy
    omega
  · intro i
    apply Classical.byContradiction
    intro h
    apply hn
    refine Or.inr (Or.inr (Or.inl ⟨i,x,by omega,?_⟩))
    intro c cx
    have := hw c x cx
    omega

private theorem degree_high (t : Triangle) : ∃ i, 2*total t ≤ 3*degree t i := by
  have eq : degree t 0 + degree t 1 + degree t 2 = 2*total t := by
    simp [total, degree, first]; omega
  by_cases h : 2*total t ≤ 3*degree t 0
  · exact ⟨0,h⟩
  by_cases j : 2*total t ≤ 3*degree t 1
  · exact ⟨1,j⟩
  exact ⟨2,by omega⟩

private theorem safe_le (t : Triangle) (i : A) :
    first t i ≤ safe t i ∧ safe t i ≤ degree t i := by
  unfold safe degree
  split <;> try split
  all_goals omega

private theorem incoming (t : Triangle) (i : A) :
    ∃ j, degree t i ≤ safe t i + first t j := by
  have hi := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i
  rcases hi with rfl | rfl | rfl
  · by_cases h : t.ba ≤ t.ca
    · exact ⟨2,by simp [safe,degree,first]; omega⟩
    · exact ⟨1,by simp [safe,degree,first]; omega⟩
  · by_cases h : t.ab ≤ t.cb
    · exact ⟨2,by simp [safe,degree,first]; omega⟩
    · exact ⟨0,by simp [safe,degree,first]; omega⟩
  · by_cases h : t.ac ≤ t.bc
    · exact ⟨1,by simp [safe,degree,first]; omega⟩
    · exact ⟨0,by simp [safe,degree,first]; omega⟩

private theorem regular {w : Matrix} {g : Nat} (hw : Balanced w g)
    {t : Triangle} (hn : ¬ Attain t w g (target t g + 1)) :
    total t = 9*g ∧ ∀ i, first t i = 3*g := by
  obtain ⟨small,one,two⟩ := crowded hw hn
  unfold target at *
  obtain ⟨i,hi⟩ := degree_high t
  have he : total t = first t 0 + first t 1 + first t 2 := rfl
  have hi' := safe_le t i
  have hi'' := one i
  have big : 43*g < 9*total t ∨ g = 0 := by
    obtain ⟨j,hj⟩ := incoming t i
    have hj' := safe_le t j
    have hj'' := one j
    omega
  have bound (j : A) : 9*total t ≤ 19*first t j + 24*g := by
    have := two j
    omega
  have eq : total t = 9*g := by
    have := bound i
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    omega
  refine ⟨eq,?_⟩
  intro j
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  have h := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j
  rcases h with rfl | rfl | rfl <;> omega

private theorem only_cycle {w : Matrix} {g : Nat} (hw : Balanced w g)
    {t : Triangle} (hn : ¬ Attain t w g (target t g + 1)) : Cycle t g := by
  obtain ⟨eq,reg⟩ := regular hw hn
  have rule (i : A) : safe t i ≤ 3*g ∨ 2*degree t i ≤ 9*g := by
    have h := (crowded hw hn).2.1 i
    unfold target at h
    omega
  have h0 := rule 0
  have h1 := rule 1
  have h2 := rule 2
  have p0 := reg 0
  have p1 := reg 1
  have p2 := reg 2
  clear rule reg eq hn
  cases t with
  | mk a b c d e f =>
    simp [first, safe, degree, Cycle] at h0 h1 h2 p0 p1 p2 ⊢
    omega

private theorem cycle_data {t : Triangle} {g : Nat} (h : Cycle t g) :
    total t = 9*g ∧ ∀ i, first t i = 3*g ∧ safe t i = 3*g := by
  rcases h with rfl | rfl
  all_goals
    constructor
    · simp [total,first]; omega
    · intro i
      have hi := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i
      rcases hi with rfl | rfl | rfl <;> simp [safe,first]

theorem equality {w : Matrix} {g : Nat} (hw : Balanced w g) (t : Triangle) :
    ¬ Attain t w g (target t g + 1) ↔ Cycle t g := by
  refine ⟨only_cycle hw,?_⟩
  intro hcycle ha
  obtain ⟨ht,hp⟩ := cycle_data hcycle
  unfold target at ha
  rcases ha with ⟨x,y,z,_,_,_,h⟩ | ⟨i,x,y,_,h,_⟩ | ⟨i,x,h,_⟩ | h
  · have ex : ∃ c : B, c ≠ x ∧ c ≠ y ∧ c ≠ z := by
      have avail (n : Nat) (hn : n < 5) (ha : n ≠ x.val) (hb : n ≠ y.val) (hd : n ≠ z.val) :
          ∃ c : B, c ≠ x ∧ c ≠ y ∧ c ≠ z :=
        ⟨⟨n,hn⟩, fun e => ha (congrArg Fin.val e),
          fun e => hb (congrArg Fin.val e), fun e => hd (congrArg Fin.val e)⟩
      by_cases a : 0 = x.val ∨ 0 = y.val ∨ 0 = z.val
      · by_cases b : 1 = x.val ∨ 1 = y.val ∨ 1 = z.val
        · by_cases d : 2 = x.val ∨ 2 = y.val ∨ 2 = z.val
          · exact avail 3 (by decide) (by omega) (by omega) (by omega)
          · exact avail 2 (by decide) (by omega) (by omega) (by omega)
        · exact avail 1 (by decide) (by omega) (by omega) (by omega)
      · exact avail 0 (by decide) (by omega) (by omega) (by omega)
    obtain ⟨c,cx,cy,cz⟩ := ex
    have := h c cx cy cz
    omega
  · have := (hp i).2
    omega
  · have := (hp i).1
    omega
  · omega

theorem guarantee {w : Matrix} {g : Nat} (hw : Balanced w g) (t : Triangle) :
    Attain t w g (target t g) := by
  by_cases h : Cycle t g
  · obtain ⟨ht,hp⟩ := cycle_data h
    unfold target
    refine Or.inr (Or.inr (Or.inl ⟨0,0,?_,?_⟩))
    · have := (hp 0).1
      omega
    · intro c hc
      have := hw c 0 hc
      omega
  · have hs : Attain t w g (target t g + 1) :=
      Classical.byContradiction fun hn => h ((equality hw t).mp hn)
    rcases hs with ⟨x,y,z,hxy,hxz,hyz,hs⟩ | ⟨i,x,y,hxy,hu,hv⟩ | ⟨i,x,hu,hv⟩ | hs
    · refine Or.inl ⟨x,y,z,hxy,hxz,hyz,?_⟩
      intro c ca cb cc
      have := hs c ca cb cc
      omega
    · refine Or.inr (Or.inl ⟨i,x,y,hxy,by omega,?_⟩)
      intro c ca cb
      have := hv c ca cb
      omega
    · refine Or.inr (Or.inr (Or.inl ⟨i,x,by omega,?_⟩))
      intro c ca
      have := hv c ca
      omega
    · exact Or.inr (Or.inr (Or.inr (by omega)))


end Rigidity
