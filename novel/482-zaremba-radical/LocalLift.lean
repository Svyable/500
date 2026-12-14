module

public import Zaremba
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Simultaneous lifts of coprime pairs with digits one and two

On a finite residue space, prefixing a digit induces a permutation. Its inverse
on any orbit is a positive power. This lets a word on the alphabet {1,2}
simulate every Euclidean step. A final block of twos gives unbounded height.
-/
namespace ProofAtlas500.LocalLift
open ProofAtlas500.Zaremba

variable {m : ℕ}

private def T (d : ℕ) (x : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (d * x.1 + x.2, x.1)

private theorem inj (d : ℕ) : Function.Injective (T (m := m) d) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [T, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  exact Prod.ext rfl (add_left_cancel h)

private theorem periodic [NeZero m] (d : ℕ) (x : ZMod m × ZMod m) :
    ∃ n : ℕ, (T d)^[n+1] x = x := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (T d)^[n] x)
  wlog lt : i < j generalizing i j with w
  · exact w j i h.symm e.symm (by omega)
  refine ⟨j-i-1, (inj d).iterate i ?_⟩
  rw [← Function.iterate_add_apply, show i + (j-i-1+1) = j by omega]
  exact e.symm

/-- Only residues are prescribed. Both actual entries come from a single word. -/
private def Reaches (N : ℕ) (x : ZMod m × ZMod m) : Prop :=
  ∃ w : List ℕ, Valid 2 w ∧ N ≤ den (w ++ [2]) ∧
    ((den (w ++ [2]) : ZMod m), (num (w ++ [2]) : ZMod m)) = x

variable {x : ZMod m × ZMod m} {N d : ℕ}

private theorem prependDigit (h : Reaches N x) (hd : 1 ≤ d) (hd' : d ≤ 2) :
    Reaches N (T d x) := by
  obtain ⟨w,hw,hn,rfl⟩ := h
  refine ⟨d :: w, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hd,hd'⟩
    · exact hw b hb
  · change N ≤ d * den (w ++ [2]) + num (w ++ [2])
    exact hn.trans ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _))
  · simp [den,num,act,T]

private theorem orbit (h : Reaches N x) (hd : 1 ≤ d) (hd' : d ≤ 2) (n : ℕ) :
    Reaches N ((T d)^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact prependDigit ih hd hd'

variable [NeZero m]

private theorem undo (h : Reaches N (T d x)) (hd : 1 ≤ d) (hd' : d ≤ 2) :
    Reaches N x := by
  obtain ⟨n,e⟩ := periodic d x
  rw [Function.iterate_succ_apply] at e
  exact e ▸ orbit h hd hd' n

private theorem arbitrary_digit (h : Reaches N x) (d : ℕ) : Reaches N (T d x) := by
  induction d with
  | zero =>
    have e : T 1 x = T 2 (x.1, x.2 - x.1) := by
      simp only [T, Prod.mk.injEq, Nat.cast_one, Nat.cast_ofNat]
      exact ⟨by ring,trivial⟩
    have h1 := prependDigit h (d := 1) (by decide) (by decide)
    rw [e] at h1
    have h0 := prependDigit (undo h1 (by decide) (by decide)) (d := 1) (by decide) (by decide)
    simpa [T, add_comm] using h0
  | succ d ih =>
    have e : T d x = T 1 (x.1, (d : ZMod m) * x.1 + x.2 - x.1) := by
      simp [T]
    rw [e] at ih
    have h' := prependDigit (undo ih (by decide) (by decide)) (d := 2) (by decide) (by decide)
    convert h' using 1
    simp only [T, Nat.cast_succ, Prod.mk.injEq]
    exact ⟨by ring,trivial⟩

omit [NeZero m] in
private theorem twos (n : ℕ) :
    let w := List.replicate n 2
    n+1 ≤ den w ∧ ((den w : ZMod m),(num w : ZMod m)) = (T 2)^[n] (1,0) := by
  induction n with
  | zero => simp [den,num,act]
  | succ n ih =>
    obtain ⟨hn,e⟩ := ih
    dsimp only
    rw [List.replicate_succ,Function.iterate_succ_apply',← e]
    constructor
    · change n+1+1 ≤ 2 * den (List.replicate n 2) + num (List.replicate n 2)
      omega
    · simp [den,num,act,T]

private theorem start (N : ℕ) : Reaches (m := m) N (1,0) := by
  obtain ⟨n,e⟩ := periodic (m := m) 2 (1,0)
  let k := (n+1)*(N+1)
  have hk : N+1 ≤ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have he : (T 2)^[k] ((1,0) : ZMod m × ZMod m) = (1,0) := by
    rw [show k = (n+1)*(N+1) from rfl,Function.iterate_mul]
    exact Function.iterate_fixed e _
  obtain ⟨hn,hh⟩ := twos (m := m) k
  refine ⟨List.replicate (k-1) 2, ?_, ?_⟩
  · intro b hb
    have : b = 2 := (List.mem_replicate.mp hb).2
    omega
  · rw [← List.replicate_succ',show k-1+1=k by omega]
    exact ⟨(by omega : N ≤ k+1).trans hn,hh.trans he⟩

private theorem reach (N q a : ℕ) (hc : a.Coprime q) :
    Reaches (m := m) N (q,a) := by
  induction a using Nat.strong_induction_on generalizing q with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      rw [Nat.coprime_zero_left] at hc
      simpa [hc] using start (m := m) N
    have h : (q % a).Coprime a := by
      unfold Nat.Coprime at hc ⊢
      rw [Nat.gcd_rec] at hc
      exact hc
    have prev := ih (q%a) (Nat.mod_lt _ (Nat.pos_of_ne_zero ha)) a h
    have e : T (q/a) ((a : ZMod m),(↑(q%a))) = ((q : ZMod m),(a : ZMod m)) := by
      refine Prod.ext ?_ rfl
      change (↑(q/a) : ZMod m) * ↑a + ↑(q%a) = ↑q
      rw [← Nat.cast_mul,← Nat.cast_add,Nat.mul_comm,Nat.div_add_mod]
    rw [← e]
    exact arbitrary_digit prev _

/-- Every primitive pair admits arbitrarily large simultaneous congruent lifts
with the canonical quotient alphabet {1,2}. -/
theorem simultaneous (m N q a : ℕ) (hm : 0 < m) (hc : a.Coprime q) :
    ∃ Q A : ℕ, N ≤ Q ∧ Q % m = q % m ∧ A % m = a % m ∧ 1 ≤ A ∧ A < Q ∧
      A.Coprime Q ∧ ∀ d ∈ quotients Q A, d ≤ 2 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨w,hw,hn,e⟩ := reach (m := m) N q a hc
  obtain ⟨h1,h2⟩ := Prod.mk.inj e
  obtain ⟨ha,lt,co,dig⟩ := recover hw (le_refl 2)
  refine ⟨_,_,hn,(ZMod.natCast_eq_natCast_iff' _ _ _).mp h1,
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2,ha,lt,co,?_⟩
  rw [dig]
  intro d hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (hw _ hd).2
  · exact le_of_eq (List.mem_singleton.mp hd)


omit [NeZero m] in
theorem liftWord {m a : ℕ} (hm : 0 < m) (hc : a.Coprime m) :
    ∃ w : List ℕ, Valid 2 w ∧ 0 < den (w ++ [2]) ∧ m ∣ den (w ++ [2]) ∧
      num (w ++ [2]) ≡ a [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨w,v,h,e⟩ := reach (m := m) 1 m a hc
  obtain ⟨f,g⟩ := Prod.mk.inj e
  refine ⟨w,v,h,?_,(ZMod.natCast_eq_natCast_iff _ _ m).mp g⟩
  exact Nat.modEq_zero_iff_dvd.mp (((ZMod.natCast_eq_natCast_iff _ _ m).mp f).trans
    (Nat.dvd_refl m).modEq_zero_nat)

end ProofAtlas500.LocalLift
