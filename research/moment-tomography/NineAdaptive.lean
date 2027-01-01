import NineBound
import NineWitness

/-!
# A strict advantage for adaptive cell queries

The exact moment reports are given before choosing a probe. For each report
fibre there exists a depth-three binary decision tree. Even on a single
six-grid fibre no depth-two tree and no three fixed probes can succeed.
-/

namespace MomentTomography

/-- Each internal node chooses one cell. Its two children can depend on
the observed bit. Leaves must distinguish all remaining candidates.
An empty branch is allowed, and extra queries can repeat a cell. -/
def Resolves {m n : ℕ} : ℕ → (Grid m n → Prop) → Prop
  | 0, S => ∀ P Q, S P → S Q → P = Q
  | d+1, S => ∃ i j, ∀ b : Bool, Resolves d (fun P => S P ∧ P i j = b)

private abbrev Image9 := Grid 9 9

private def topPair (P : Image9) := (P 0 0, P 0 2)

private theorem opposite : ∀ a b c d : Bool,
    (-1 ≤ bit a - bit c + (bit b - bit d) ∧ bit a - bit c + (bit b - bit d) ≤ 1) →
    a ≠ c → b ≠ d → a ≠ b := by decide

private theorem forced_bit : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

/-- Any two marked positions determine the top pair. -/
private theorem two_marks {P Q : Image9} (h : SameReports P Q)
    (e : (P 0 0 = Q 0 0 ∧ P 0 2 = Q 0 2) ∨ (P 0 0 = Q 0 0 ∧ P 0 3 = Q 0 3) ∨
      (P 0 2 = Q 0 2 ∧ P 0 3 = Q 0 3)) : topPair P = topPair Q := by
  simp only [← diff_cell_zero P Q] at e
  have z := axis_pair9 _ (diff_ternary P Q 0) (h.1 0) e
  exact Prod.ext ((diff_cell_zero _ _ _ _).mp (congrFun z 0))
    ((diff_cell_zero _ _ _ _).mp (congrFun z 2))

private def Coherent (S : Image9 → Prop) :=
  ∀ P Q, S P → S Q → SameReports P Q

/-- One of the three marked cells isolates any prescribed top pair.
For 00 or 11 use the third bit. For a mixed pair, at most one of 00
and 11 can occur, so one of the first two bits isolates the pair. -/
private theorem isolate {S : Image9 → Prop} (h : Coherent S) (R : Image9) (hr : S R) :
    ∃ j : Fin 9, (j = 0 ∨ j = 2 ∨ j = 3) ∧
      ∀ P, S P → P 0 j = R 0 j → topPair P = topPair R := by
  have flip (P Q : Image9) (hp : S P) (hq : S Q) :
      P 0 0 ≠ Q 0 0 → P 0 2 ≠ Q 0 2 → P 0 0 ≠ P 0 2 :=
    opposite _ _ _ _ (axis_width9 _ (diff_ternary P Q 0) ((h P Q hp hq).1 0))
  by_cases he : R 0 0 = R 0 2
  · refine ⟨3, by simp, fun P hp e => ?_⟩
    by_cases ex : R 0 0 = P 0 0
    · exact two_marks (h P R hp hr) (.inr (.inl ⟨ex.symm, e⟩))
    have ey : R 0 2 = P 0 2 := by
      by_contra hy
      exact flip R P hr hp ex hy he
    exact two_marks (h P R hp hr) (.inr (.inr ⟨ey.symm, e⟩))
  by_cases hx : ∀ P, S P → P 0 0 = R 0 0 → topPair P = topPair R
  · exact ⟨0, .inl rfl, hx⟩
  push Not at hx
  obtain ⟨U, hu, ux, hd⟩ := hx
  have uy : U 0 2 ≠ R 0 2 := fun e => hd (Prod.ext ux e)
  have same : U 0 0 = U 0 2 :=
    ux.trans (forced_bit _ _ _ (Ne.symm he) (Ne.symm uy))
  refine ⟨2, by simp, fun P hp py => Prod.ext ?_ py⟩
  change P 0 0 = R 0 0
  by_contra px
  exact flip U P hu hp (fun e => px (e.symm.trans ux))
    (fun e => uy (e.trans py)) same

/-- In each column either 00 or 11 is absent at heights 0 and 2.
A top bit differing from the designated free value fixes the bottom bit. -/
private theorem free_bit {S : Image9 → Prop} (h : Coherent S) (j : Fin 9) :
    ∃ b : Bool, ∀ P, S P → P 0 j ≠ b → P 2 j = b := by
  by_cases he : ∃ U, S U ∧ U 0 j = true ∧ U 2 j = true
  · obtain ⟨U, hu, u0, u2⟩ := he
    refine ⟨true, fun P hp h0 => ?_⟩
    by_contra h2
    have w := axis_width9 _ (fun k => diff_ternary U P k j) ((h U P hu hp).2 j)
    exact opposite _ _ _ _ w (fun e => h0 (e.symm.trans u0))
      (fun e => h2 (e.symm.trans u2)) (u0.trans u2.symm)
  · refine ⟨false, fun P hp h0 => ?_⟩
    by_contra h2
    exact he ⟨P, hp, by simpa using h0, by simpa using h2⟩

/-- A sufficient condition for a three-query tree on a four-cell panel.
Each bottom bit is forced at one value of the corresponding top bit.
Every attained top pair has an isolating query, and a second query always
settles the pair on a miss. The isolating query may lie outside the panel. -/
theorem resolves_of_panel {m n : ℕ} (S : Grid m n → Prop)
    (i r : Fin m) (a₀ a₂ : Fin n)
    (recover : ∀ P Q, S P → S Q → P i a₀ = Q i a₀ → P i a₂ = Q i a₂ →
      P r a₀ = Q r a₀ → P r a₂ = Q r a₂ → P = Q)
    (force : ∀ j, ∃ x y : Bool, ∀ P, S P → P i j ≠ x → P r j = y)
    (splitTop : ∀ R, S R → ∃ j k : Fin n,
      (∀ P, S P → (P i j = R i j ↔ (P i a₀, P i a₂) = (R i a₀, R i a₂))) ∧
      (∀ P Q, S P → S Q → P i j = Q i j → P i k = Q i k →
        (P i a₀, P i a₂) = (Q i a₀, Q i a₂))) : Resolves 3 S := by
  let pair (P : Grid m n) := (P i a₀, P i a₂)
  obtain ⟨a, _, ha⟩ := force a₀
  obtain ⟨b, _, hb⟩ := force a₂
  have choose_pivot (hne : ∃ P, S P) :
      ∃ R, S R ∧ ∀ P, S P → pair P ≠ pair R →
        ∃ j : Fin n, ∀ Q T, S Q → S T → pair Q = pair P →
          pair T = pair P → Q r j = T r j → Q = T := by
    have pick : ∃ R, S R ∧ ∀ P, S P → pair P = (a,b) → pair P = pair R := by
      by_cases e : ∃ P, S P ∧ pair P = (a,b)
      · obtain ⟨R, hr, er⟩ := e
        exact ⟨R, hr, fun _ _ ep => ep.trans er.symm⟩
      obtain ⟨R, hr⟩ := hne
      exact ⟨R, hr, fun P hp ep => (e ⟨P, hp, ep⟩).elim⟩
    obtain ⟨R, hr, choose⟩ := pick
    refine ⟨R, hr, fun P hp ne => ?_⟩
    by_cases x : P i a₀ = a
    · have y : P i a₂ ≠ b := fun y => ne (choose P hp (Prod.ext x y))
      refine ⟨a₀, fun Q T hq ht eq et e => ?_⟩
      have ey : Q i a₂ = P i a₂ := congrArg Prod.snd eq
      have ty : T i a₂ = P i a₂ := congrArg Prod.snd et
      exact recover Q T hq ht (congrArg Prod.fst (eq.trans et.symm))
        (ey.trans ty.symm) e ((hb Q hq (ey ▸ y)).trans (hb T ht (ty ▸ y)).symm)
    · refine ⟨a₂, fun Q T hq ht eq et e => ?_⟩
      have ex : Q i a₀ = P i a₀ := congrArg Prod.fst eq
      have tx : T i a₀ = P i a₀ := congrArg Prod.fst et
      exact recover Q T hq ht (ex.trans tx.symm) (congrArg Prod.snd (eq.trans et.symm))
        ((ha Q hq (ex ▸ x)).trans (ha T ht (tx ▸ x)).symm) e
  by_cases hne : ∃ P, S P
  case neg =>
    refine ⟨i, a₀, fun _ => ⟨i, a₀, fun _ => ⟨i, a₀, fun _ => ?_⟩⟩⟩
    intro P _ hp _
    exact (hne ⟨P, hp.1.1.1⟩).elim
  obtain ⟨R, hr, finish⟩ := choose_pivot hne
  obtain ⟨j, k, test, hk⟩ := splitTop R hr
  refine ⟨i, j, fun u => ?_⟩
  by_cases hit : u = R i j
  · refine ⟨r, a₀, fun x => ⟨r, a₂, fun y => ?_⟩⟩
    rintro P Q ⟨⟨⟨hp, pu⟩, px⟩, py⟩ ⟨⟨⟨hq, qu⟩, qx⟩, qy⟩
    have eq := ((test P hp).mp (pu.trans hit)).trans ((test Q hq).mp (qu.trans hit)).symm
    exact recover P Q hp hq (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      (px.trans qx.symm) (py.trans qy.symm)
  refine ⟨i, k, fun v => ?_⟩
  by_cases live : ∃ P, S P ∧ P i j = u ∧ P i k = v
  case neg =>
    refine ⟨r, a₀, fun _ => ?_⟩
    rintro P _ ⟨⟨⟨hp, pu⟩, pv⟩, _⟩ _
    exact (live ⟨P, hp, pu, pv⟩).elim
  obtain ⟨P, hp, pu, pv⟩ := live
  have ne : pair P ≠ pair R := fun eq => hit (pu.symm.trans ((test P hp).mpr eq))
  obtain ⟨l, hl⟩ := finish P hp ne
  refine ⟨r, l, fun w => ?_⟩
  rintro Q T ⟨⟨⟨hq, qu⟩, qv⟩, qw⟩ ⟨⟨⟨ht, tu⟩, tv⟩, tw⟩
  have qeq := hk Q P hq hp (qu.trans pu.symm) (qv.trans pv.symm)
  have teq := hk T P ht hp (tu.trans pu.symm) (tv.trans pv.symm)
  exact hl Q T hq ht qeq teq (qw.trans tw.symm)

/-- Three sequential probes suffice on every side-nine report fibre. -/
theorem adaptive_three (S : Grid 9 9 → Prop)
    (h : ∀ P Q, S P → S Q → SameReports P Q) : Resolves 3 S := by
  refine resolves_of_panel S 0 2 0 2 (fun P Q hp hq => four_fixed (h P Q hp hq)) ?_ ?_
  · intro j
    obtain ⟨b, hb⟩ := free_bit h j
    exact ⟨b, b, hb⟩
  intro R hr
  obtain ⟨j, hj, test⟩ := isolate h R hr
  have second : ∃ k : Fin 9, ∀ P Q, S P → S Q → P 0 j = Q 0 j → P 0 k = Q 0 k →
      topPair P = topPair Q := by
    rcases hj with rfl | rfl | rfl
    · exact ⟨2, fun _ _ hp hq x y => two_marks (h _ _ hp hq) (.inl ⟨x, y⟩)⟩
    · exact ⟨0, fun _ _ hp hq y x => two_marks (h _ _ hp hq) (.inl ⟨x, y⟩)⟩
    · exact ⟨0, fun _ _ hp hq y x => two_marks (h _ _ hp hq) (.inr (.inl ⟨x, y⟩))⟩
  obtain ⟨k, hk⟩ := second
  refine ⟨j, k, fun P hp => ⟨test P hp, fun eq => ?_⟩, hk⟩
  have z := axis_pair9 _ (diff_ternary P R 0) ((h P R hp hr).1 0)
    (.inl ⟨(diff_cell_zero _ _ _ _).2 (congrArg Prod.fst eq),
      (diff_cell_zero _ _ _ _).2 (congrArg Prod.snd eq)⟩)
  exact (diff_cell_zero _ _ _ _).1 (congrFun z j)

/-- Even when the fibre is specified in advance, two adaptive probes
have only four transcripts for the six distinct signed permutations. -/
theorem two_adaptive_fail : ¬ Resolves 2 (SameReports (sample9 0)) := by
  rintro ⟨i, j, children⟩
  have childCell (u : Bool) : ∃ c : Fin 9 × Fin 9, ∀ P Q : Image9,
      SameReports (sample9 0) P → SameReports (sample9 0) Q →
      P i j = u → Q i j = u → P c.1 c.2 = Q c.1 c.2 → P = Q := by
    obtain ⟨x, y, leaf⟩ := children u
    exact ⟨(x,y), fun P Q hp hq pu qu e =>
      leaf (Q x y) P Q ⟨⟨hp, pu⟩, e⟩ ⟨⟨hq, qu⟩, rfl⟩⟩
  let c := fun u => Classical.choose (childCell u)
  let transcript (p : Fin 6) : Bool × Bool :=
    let u := sample9 p i j
    (u, sample9 p (c u).1 (c u).2)
  have inj : Function.Injective transcript := by
    intro p q eq
    have e : sample9 p i j = sample9 q i j := congrArg Prod.fst eq
    have f := congrArg Prod.snd eq
    simp only [transcript, e] at f
    exact sample9_injective (Classical.choose_spec (childCell (sample9 q i j))
      _ _ (sample9_reports 0 p) (sample9_reports 0 q) e rfl f)
  have impossible := Fintype.card_le_of_injective transcript inj
  exact (by decide : ¬ Fintype.card (Fin 6) ≤ Fintype.card (Bool × Bool)) impossible

/-- Exact worst-case separation in the same model. All fixed choices may
also depend on the given moments, but cannot depend on any cell answers. -/
theorem probe_gap9 :
    (∀ R : Grid 9 9, Resolves 3 (SameReports R)) ∧
    ¬ Resolves 2 (SameReports (sample9 0)) ∧
    (∀ a b c : Fin 9 × Fin 9, ∃ P Q : Grid 9 9, SameReports (sample9 0) P ∧
      SameReports (sample9 0) Q ∧ P ≠ Q ∧ P a.1 a.2 = Q a.1 a.2 ∧
      P b.1 b.2 = Q b.1 b.2 ∧ P c.1 c.2 = Q c.1 c.2) ∧
    (∀ P Q : Grid 9 9, SameReports P Q → P 0 0 = Q 0 0 → P 0 2 = Q 0 2 →
      P 2 0 = Q 2 0 → P 2 2 = Q 2 2 → P = Q) := by
  refine ⟨fun R => adaptive_three _ ?_, two_adaptive_fail, ?_, fun _ _ => four_fixed⟩
  · intro P Q hp hq
    obtain ⟨pr, pc⟩ := (sameReports_iff R P).mp hp
    obtain ⟨qr, qc⟩ := (sameReports_iff R Q).mp hq
    exact (sameReports_iff P Q).mpr
      ⟨fun i d hd => (pr i d hd).symm.trans (qr i d hd),
       fun j d hd => (pc j d hd).symm.trans (qc j d hd)⟩
  · intro a b c
    obtain ⟨p, q, ne, eq⟩ := three_fixed_fail a b c
    exact ⟨sample9 p, sample9 q, sample9_reports _ _, sample9_reports _ _,
      fun e => ne (sample9_injective e), eq⟩

#print axioms resolves_of_panel
#print axioms adaptive_three
#print axioms two_adaptive_fail
#print axioms probe_gap9

end MomentTomography
