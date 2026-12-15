/-!
# Atlas #498 — Ramsey R(5,5): checker soundness + order-3 orbit encoding

Exact labels (read first):

* **PURE (Lean, this file):** `check_sound` — for *every* packed
  certificate `cert` and every `n`, if `check cert n = true` then no
  five vertices `a < b < c < d < e < n` span a monochromatic K5 in the
  coloring read off `cert`.  Also `orbitVar_shift` / `orbitRed_shift`:
  the 330-bit free order-3 orbit encoding on 45 vertices is invariant
  under the simultaneous phase shift, and `orbitVar_lt_330` bounds its
  variable indices.  No admissions, no native decision procedure, core
  Lean only (no Mathlib).
* **Classical formalization (chunk files + `Main.lean`):** the
  42-vertex certificate is the first graph of McKay's public
  `r55_42some.g6` (Exoo 1989 lower bound, R(5,5) ≥ 43).  It is *not*
  a new construction.  The 41-vertex certificate is the circulant
  coloring with red distances {1,2,3,5,7,10,13,15,16,17}, also
  classical.  Kernel `decide +kernel` checks both against all
  five-subsets, in chunks by first vertex.
* **Computational / exact wall (README, `check_ramsey498.py`):**
  order-3 orbit SAT (42 and 45 vertices) and local search at
  43/44/45 found no (5,5)-good coloring in the allotted runs.
  A timeout is not UNSAT and not a bound.  R(5,5) is **not** solved:
  the published window 43 ≤ R(5,5) ≤ 46 (Exoo; Angeltveit–McKay)
  is unchanged by this work.

Certificate format: row `i` of the red adjacency matrix occupies bits
`64*i .. 64*i+63` of `cert`; bit `j` of row `i` is the color of edge
`{i,j}` for `i < j` (true = red).  Only the upper triangle is read.

Checker idea: for each `a < b < c < d`, if `{a,b,c,d}` is all red then
the common red neighbourhood `ra &&& rb &&& rc &&& rd` must contain no
vertex `> d`; dually for blue with complemented rows.  That is one
mask test per 4-tuple instead of one test per 5-tuple.
-/

namespace Ramsey498

/-- Row `i` of the packed certificate, masked to `mask` bits. -/
def rowOf (cert mask i : Nat) : Nat := (cert >>> (64 * i)) &&& mask

/-- Bit `j` of a row mask: color of the edge to vertex `j`. -/
def bit (r j : Nat) : Bool := r.testBit j

/-- Color of edge `{i,j}` (read for `i < j`) in the `n`-vertex coloring
packed in `cert`.  `true` = red, `false` = blue. -/
def redEdge (cert n i j : Nat) : Bool := bit (rowOf cert (2 ^ n - 1) i) j

/-- One 4-tuple test: a red K4 on `{a,b,c,d}` (rows `ra rb rc rd`,
indices `b c d`) must have no common red neighbour above `d`, and a
blue K4 must have no common blue neighbour above `d`. -/
def goodD (mask ra rb rc rd b c d : Nat) : Bool :=
  (!(bit ra b && bit ra c && bit ra d && bit rb c && bit rb d && bit rc d) ||
    ((ra &&& rb &&& rc &&& rd) >>> (d + 1)) == 0) &&
  (!(!bit ra b && !bit ra c && !bit ra d && !bit rb c && !bit rb d && !bit rc d) ||
    (((mask ^^^ ra) &&& (mask ^^^ rb) &&& (mask ^^^ rc) &&& (mask ^^^ rd)) >>>
      (d + 1)) == 0)

def loopD (cert n mask ra rb rc b c d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 => goodD mask ra rb rc (rowOf cert mask d) b c d &&
      loopD cert n mask ra rb rc b c (d + 1) fuel

def loopC (cert n mask ra rb b c : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 => loopD cert n mask ra rb (rowOf cert mask c) b c (c + 1)
        (n - (c + 1)) &&
      loopC cert n mask ra rb b (c + 1) fuel

def loopB (cert n mask ra b : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 => loopC cert n mask ra (rowOf cert mask b) b (b + 1)
        (n - (b + 1)) &&
      loopB cert n mask ra (b + 1) fuel

def loopA (cert n mask a : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 => loopB cert n mask (rowOf cert mask a) (a + 1) (n - (a + 1)) &&
      loopA cert n mask (a + 1) fuel

/-- Full checker: all 4-tuples `a < b < c < d < n` pass `goodD`. -/
def check (cert n : Nat) : Bool := loopA cert n (2 ^ n - 1) 0 n

/-! ## Soundness -/

theorem testBit_ones {n e : Nat} (h : e < n) : (2 ^ n - 1).testBit e = true := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    have ha : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    cases e with
    | zero =>
      rw [Nat.testBit_zero]
      have : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
      simp [this]
    | succ e =>
      rw [Nat.testBit_succ]
      have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
      rw [hdiv]
      exact ih (by omega)

theorem testBit_eq_false_of_shiftRight_eq_zero {x d e : Nat}
    (h : (x >>> (d + 1)) = 0) (hde : d < e) : x.testBit e = false := by
  have h1 : (x >>> (d + 1)).testBit (e - (d + 1)) = false := by simp [h]
  rw [Nat.testBit_shiftRight] at h1
  have h2 : d + 1 + (e - (d + 1)) = e := by omega
  rw [h2] at h1
  exact h1

/-- The 4-tuple test is sound: if it passes, no fifth vertex `e`
(`d < e < n`) completes a monochromatic K5 on `{a,b,c,d,e}`. -/
theorem goodD_sound {n mask ra rb rc rd b c d e : Nat}
    (hmask : mask = 2 ^ n - 1) (h : goodD mask ra rb rc rd b c d = true)
    (hde : d < e) (hen : e < n) :
    ¬(bit ra b = true ∧ bit ra c = true ∧ bit ra d = true ∧ bit ra e = true ∧
      bit rb c = true ∧ bit rb d = true ∧ bit rb e = true ∧
      bit rc d = true ∧ bit rc e = true ∧ bit rd e = true) ∧
    ¬(bit ra b = false ∧ bit ra c = false ∧ bit ra d = false ∧
      bit ra e = false ∧ bit rb c = false ∧ bit rb d = false ∧
      bit rb e = false ∧ bit rc d = false ∧ bit rc e = false ∧
      bit rd e = false) := by
  simp only [goodD, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hR, hB⟩ := h
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rcases hR with hR | hR
    · simp [h1, h2, h3, h5, h6, h8] at hR
    · have hbit : (ra &&& rb &&& rc &&& rd).testBit e = true := by
        simp only [Nat.testBit_and, bit] at h4 h7 h9 h10 ⊢
        simp [h4, h7, h9, h10]
      have := testBit_eq_false_of_shiftRight_eq_zero hR hde
      rw [hbit] at this
      exact Bool.noConfusion this
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rcases hB with hB | hB
    · simp [h1, h2, h3, h5, h6, h8] at hB
    · have hbit : ((mask ^^^ ra) &&& (mask ^^^ rb) &&& (mask ^^^ rc) &&&
          (mask ^^^ rd)).testBit e = true := by
        have hones : mask.testBit e = true := by
          rw [hmask]; exact testBit_ones hen
        simp only [Nat.testBit_and, Nat.testBit_xor, bit] at h4 h7 h9 h10 ⊢
        simp [hones, h4, h7, h9, h10]
      have := testBit_eq_false_of_shiftRight_eq_zero hB hde
      rw [hbit] at this
      exact Bool.noConfusion this

theorem loopD_sound {cert n mask ra rb rc b c : Nat} :
    ∀ (fuel d x : Nat), loopD cert n mask ra rb rc b c d fuel = true →
      d ≤ x → x < d + fuel →
      goodD mask ra rb rc (rowOf cert mask x) b c x = true := by
  intro fuel
  induction fuel with
  | zero => intro d x _ _ hx; omega
  | succ fuel ih =>
    intro d x h hdx hx
    simp only [loopD, Bool.and_eq_true] at h
    by_cases hxd : x = d
    · subst hxd; exact h.1
    · exact ih (d + 1) x h.2 (by omega) (by omega)

theorem loopC_sound {cert n mask ra rb b : Nat} :
    ∀ (fuel c x : Nat), loopC cert n mask ra rb b c fuel = true →
      c ≤ x → x < c + fuel →
      loopD cert n mask ra rb (rowOf cert mask x) b x (x + 1)
        (n - (x + 1)) = true := by
  intro fuel
  induction fuel with
  | zero => intro c x _ _ hx; omega
  | succ fuel ih =>
    intro c x h hcx hx
    simp only [loopC, Bool.and_eq_true] at h
    by_cases hxc : x = c
    · subst hxc; exact h.1
    · exact ih (c + 1) x h.2 (by omega) (by omega)

theorem loopB_sound {cert n mask ra : Nat} :
    ∀ (fuel b x : Nat), loopB cert n mask ra b fuel = true →
      b ≤ x → x < b + fuel →
      loopC cert n mask ra (rowOf cert mask x) x (x + 1)
        (n - (x + 1)) = true := by
  intro fuel
  induction fuel with
  | zero => intro b x _ _ hx; omega
  | succ fuel ih =>
    intro b x h hbx hx
    simp only [loopB, Bool.and_eq_true] at h
    by_cases hxb : x = b
    · subst hxb; exact h.1
    · exact ih (b + 1) x h.2 (by omega) (by omega)

theorem loopA_sound {cert n mask : Nat} :
    ∀ (fuel a x : Nat), loopA cert n mask a fuel = true →
      a ≤ x → x < a + fuel →
      loopB cert n mask (rowOf cert mask x) (x + 1) (n - (x + 1)) = true := by
  intro fuel
  induction fuel with
  | zero => intro a x _ _ hx; omega
  | succ fuel ih =>
    intro a x h hax hx
    simp only [loopA, Bool.and_eq_true] at h
    by_cases hxa : x = a
    · subst hxa; exact h.1
    · exact ih (a + 1) x h.2 (by omega) (by omega)

/-- Chunking lemma: a run of `f₁ + f₂` first-vertex tests splits. -/
theorem loopA_append {cert n mask : Nat} :
    ∀ (f₁ f₂ a : Nat), loopA cert n mask a (f₁ + f₂) =
      (loopA cert n mask a f₁ && loopA cert n mask (a + f₁) f₂) := by
  intro f₁
  induction f₁ with
  | zero => intro f₂ a; simp [loopA]
  | succ f₁ ih =>
    intro f₂ a
    rw [show f₁ + 1 + f₂ = (f₁ + f₂) + 1 from by omega]
    rw [show loopA cert n mask a ((f₁ + f₂) + 1) =
        (loopB cert n mask (rowOf cert mask a) (a + 1) (n - (a + 1)) &&
          loopA cert n mask (a + 1) (f₁ + f₂)) from rfl]
    rw [ih f₂ (a + 1)]
    rw [show loopA cert n mask a (f₁ + 1) =
        (loopB cert n mask (rowOf cert mask a) (a + 1) (n - (a + 1)) &&
          loopA cert n mask (a + 1) f₁) from rfl]
    rw [show a + (f₁ + 1) = (a + 1) + f₁ from by omega]
    cases loopB cert n mask (rowOf cert mask a) (a + 1) (n - (a + 1)) <;>
      cases loopA cert n mask (a + 1) f₁ <;>
      cases loopA cert n mask ((a + 1) + f₁) f₂ <;> rfl

/-- **Checker soundness (PURE).**  If the checker accepts `cert` at
size `n`, the packed coloring has no monochromatic K5. -/
theorem check_sound {cert n : Nat} (h : check cert n = true) :
    ∀ a b c d e : Nat, a < b → b < c → c < d → d < e → e < n →
      ¬(redEdge cert n a b = true ∧ redEdge cert n a c = true ∧
        redEdge cert n a d = true ∧ redEdge cert n a e = true ∧
        redEdge cert n b c = true ∧ redEdge cert n b d = true ∧
        redEdge cert n b e = true ∧ redEdge cert n c d = true ∧
        redEdge cert n c e = true ∧ redEdge cert n d e = true) ∧
      ¬(redEdge cert n a b = false ∧ redEdge cert n a c = false ∧
        redEdge cert n a d = false ∧ redEdge cert n a e = false ∧
        redEdge cert n b c = false ∧ redEdge cert n b d = false ∧
        redEdge cert n b e = false ∧ redEdge cert n c d = false ∧
        redEdge cert n c e = false ∧ redEdge cert n d e = false) := by
  intro a b c d e hab hbc hcd hde hen
  have han : a < n := by omega
  have hbn : b < n := by omega
  have hcn : c < n := by omega
  have hdn : d < n := by omega
  have hA := loopA_sound n 0 a h (Nat.zero_le a) (by omega)
  have hB := loopB_sound (n - (a + 1)) (a + 1) b hA (by omega) (by omega)
  have hC := loopC_sound (n - (b + 1)) (b + 1) c hB (by omega) (by omega)
  have hD := loopD_sound (n - (c + 1)) (c + 1) d hC (by omega) (by omega)
  exact goodD_sound rfl hD hde hen

/-! ## Free order-3 orbit encoding on 45 vertices (330 bits)

Vertices are `(orbit, phase)`, `orbit = v / 3 ∈ [0,15)`,
`phase = v % 3`.  The cyclic group C₃ acts by shifting every phase.
Edge orbits: the internal triangle of orbit `i` is one bit `zᵢ`
(indices `0..14`); for `i < j` the nine cross edges split into three
orbits by phase difference `d = (phaseⱼ - phaseᵢ) mod 3`
(indices `15 + 3·pairIndex i j + d`).  Total `15 + 3·C(15,2) = 330`.
Red degree at a representative of orbit `i` is
`2·zᵢ + Σ_{j≠i,d} e_{ijd}`, which a (5,5)-good coloring forces into
`[20,24]` because `R(4,5) = 25` (published; used only as search
pruning, never as a Lean premise). -/

/-- Phase shift: the generator of the free C₃ action. -/
def shift3 (v : Nat) : Nat := 3 * (v / 3) + (v % 3 + 1) % 3

/-- Index of the unordered orbit pair `{i,j}`, `i < j`, in `[0,105)`. -/
def pairIndex (i j : Nat) : Nat := j * (j - 1) / 2 + i

/-- The 330-bit variable index of edge `{u,v}` on 45 vertices. -/
def orbitVar (u v : Nat) : Nat :=
  if u / 3 = v / 3 then u / 3
  else if u / 3 < v / 3 then
    15 + 3 * pairIndex (u / 3) (v / 3) + (v % 3 + 3 - u % 3) % 3
  else
    15 + 3 * pairIndex (v / 3) (u / 3) + (u % 3 + 3 - v % 3) % 3

/-- Color of edge `{u,v}` in the orbit coloring packed in `cert`. -/
def orbitRed (cert u v : Nat) : Bool := cert.testBit (orbitVar u v)

theorem shift3_div (v : Nat) : shift3 v / 3 = v / 3 := by
  unfold shift3
  omega

theorem shift3_mod (v : Nat) : shift3 v % 3 = (v % 3 + 1) % 3 := by
  unfold shift3
  omega

/-- The encoding is exactly the C₃-invariant colorings: simultaneous
phase shift does not change the variable index. -/
theorem orbitVar_shift {u v : Nat} (_hu : u < 45) (_hv : v < 45) :
    orbitVar (shift3 u) (shift3 v) = orbitVar u v := by
  unfold orbitVar
  rw [shift3_div, shift3_div, shift3_mod, shift3_mod]
  have hu3 : u % 3 < 3 := Nat.mod_lt u (by omega)
  have hv3 : v % 3 < 3 := Nat.mod_lt v (by omega)
  by_cases h1 : u / 3 = v / 3
  · simp [h1]
  · by_cases h2 : u / 3 < v / 3
    · simp only [h1, h2, ite_true, ite_false]
      congr 1
      omega
    · simp only [h1, h2, ite_false]
      congr 1
      omega

theorem orbitRed_shift {cert u v : Nat} (hu : u < 45) (hv : v < 45) :
    orbitRed cert (shift3 u) (shift3 v) = orbitRed cert u v := by
  unfold orbitRed
  rw [orbitVar_shift hu hv]

/-- Variable indices really lie in the 330-bit certificate. -/
theorem orbitVar_lt_330 {u v : Nat} (hu : u < 45) (hv : v < 45) :
    orbitVar u v < 330 := by
  have hcheck : ((List.range 45).all fun u =>
      (List.range 45).all fun v => decide (orbitVar u v < 330)) = true := by
    decide
  have h1 := (List.all_eq_true.mp hcheck) u (List.mem_range.mpr hu)
  have h2 := (List.all_eq_true.mp h1) v (List.mem_range.mpr hv)
  exact of_decide_eq_true h2

/-! ## Certificates (literals; checked in chunk files)

`cert42`: first graph of McKay's `r55_42some.g6` (classical, Exoo
1989 / McKay–Radziszowski).  Graph6 line and SHA-256 are recorded in
`cert.json`; `check_ramsey498.py` re-decodes it independently.
`cert41`: circulant coloring, red distances {1,2,3,5,7,10,13,15,16,17}.
`cert42Flip`: `cert42` with one edge flipped so a monochromatic K5
appears — the falsifier control.  `certAllRed5`: all-red K5 control. -/

def cert42 : Nat :=
  14132685862272240734394961457804976418795973936286934302044674969216235889344226137306703120750825773340845100857608089634787222611459760935304629918339059887583294052179393686635368477360521738782115846864998835247273126481734088764749259472383007570945301142217445153416517620736306161128316177384140205125530920732748113644656667718604590419076158515417675283202751949218290918985833983857801222330996122252545534547842642302224691786011261688483943017073068213711977248082969712018725751010649231155346661198498974488420799677154002220329059382040301551985494174576364296986304507420654050524380706008216181676113762199849415499684204628895190254004261184886543099157600961420961727841187636773745752972575498398319935620590034521606047490655447612993008704873762368540359843954515139912538726997600

def cert41 : Nat :=
  436025298756328089668307851538308346052278359425759255860817356572284049794143841292930537657083655758973713339037423169574900525573586604572524907530367238679534843042836793468878991278779960422804974404865595556516066203861738849242666667822447187679362540708609619830449248255617182644229648182534128741195951096303260781224750768966699781173911627576210361765479461007770876100310867475061344537378732317753782766904388173117342686656466063887217569389581087471741934309412243417378262272275712490567920031589657304964059381902911571985913184903714755556526647150154279322096337704597401572621926847109546597493395230640726741877753653800025457825757225014770009033641138094525015180304837143494443864775277025337916179550425135648522195340570968763488445483606455616124175492270

/-- `cert42` with edge `{0,12}` flipped red→blue; `{0,1,2,3,12}` is
then a blue K5 (23 monochromatic K5s in total). -/
def cert42Flip : Nat :=
  14132685862272240734394961457804976418795973936286934302044674969216235889344226137306703120750825773340845100857608089634787222611459760935304629918339059887583294052179393686635368477360521738782115846864998835247273126481734088764749259472383007570945301142217445153416517620736306161128316177384140205125530920732748113644656667718604590419076158515417675283202751949218290918985833983857801222330996122252545534547842642302224691786011261688483943017073068213711977248082969712018725751010649231155346661198498974488420799677154002220329059382040301551985494174576362744468212206711718901544892243505660924790096645503238276447646178577942503877117930306477714452679650473690264596767981465193701638158184054111044894439450830066630026640749897347707377106428937105541166127485764247065684910935648

def certAllRed5 : Nat :=
  1736881338559742931497938115044212275376460550625250126676264005320165057101854

/-- Boundary control: no 5-subset exists below 5 vertices. -/
theorem check_boundary_4 : check cert42 4 = true := by decide

/-- Boundary control: the empty coloring. -/
theorem check_boundary_0 : check 0 0 = true := by decide

/-- Falsifier control: all-red K5 is rejected. -/
theorem check_allRed5 : check certAllRed5 5 = false := by decide

-- Falsifier control: one flipped edge in the 42-certificate creates
-- a monochromatic K5 and the checker rejects it.
set_option maxHeartbeats 0 in
theorem check_cert42Flip : check cert42Flip 42 = false := by decide +kernel

#print axioms check_sound
#print axioms orbitVar_shift
#print axioms orbitVar_lt_330
#print axioms check_cert42Flip

end Ramsey498
