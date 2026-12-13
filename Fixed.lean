module

public import Latin
public import Sieve
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-! Translation-fixed reduced Latin squares and normalized complete mappings. -/
namespace PrimeRota
open Finset ThreeMarks Equiv Function
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p
local notation "I" => Option (ZMod p)

def reduced (L : Latin I) : Prop := L.row none = 1 ∧ L.col none = 1
noncomputable def redSum (p : ℕ) [Fact p.Prime] : ℤ :=
  Latin.mass (reduced (p := p))

def tr (a : F) : Perm I := (Equiv.addLeft a).optionCongr
@[simp] lemma tr_none (a : F) : tr a none = none := rfl
@[simp] lemma tr_some (a x : F) : tr a (some x) = some (a+x) := rfl
@[simp] lemma tr_zero (x : I) : tr 0 x = x := by cases x <;> simp
lemma tr_add (a b : F) (x : I) : tr (a+b) x = tr a (tr b x) := by cases x <;> simp [add_assoc]

def turn (a : F) (L : Latin I) := L.move (tr a) (tr a) (tr (-a))

theorem turn_zero (L : Latin I) : turn 0 L = L := by
  apply Latin.byRow
  intro i j
  simp [turn,Latin.move]

theorem turn_add (a b : F) (L : Latin I) : turn (a+b) L = turn a (turn b L) := by
  apply Latin.byRow
  intro i j
  simp only [turn, Latin.move, Perm.mul_apply, neg_add, tr_add]
  simp only [← tr_add, add_comm b a]

def fixed (L : Latin I) : Prop := ∀ a, turn a L = L

lemma fixed_eq {L : Latin I} (hf : fixed L) (a : F) (i j : I) :
    L.row (tr a i) (tr a j) = tr a (L.row i j) := by
  have e := congrArg (fun T : Latin I => T.row i j) (hf a)
  change tr (-a) (L.row (tr a i) (tr a j)) = L.row i j at e
  rw [← e, ← tr_add, add_neg_cancel, tr_zero]

def enc (x : F) : I := if x = 0 then none else some x
def aug (f : Perm F) : Perm I := swap none (some 0) * f.optionCongr

@[simp] lemma aug_none (f : Perm F) : aug f none = some 0 := by simp [aug]
@[simp] lemma aug_some (f : Perm F) (x : F) : aug f (some x) = enc (f x) := by
  by_cases h : f x = 0
  · simp [aug,enc,h]
  · simp [aug,enc,h,swap_apply_def]
lemma aug_surj (u : Perm I) (h : u none = some 0) : aug (removeNone u) = u := by
  simp [aug, map_equiv_removeNone, h, ← mul_assoc]

def block (f : Perm F) : Board I
  | none => 1
  | some x => tr x * aug f * tr (-x)

lemma block_sg (h : 2 < p) (f : Perm F) : sg ℤ (block f) = -(Perm.sign f : ℤ) := by
  have eq (x : F) : (Perm.sign (block f (some x)) : ℤ) = -(Perm.sign f : ℤ) := by
    have e : tr x * tr (-x) = 1 := by
      ext1 i
      rw [Perm.mul_apply, ← tr_add, add_neg_cancel, tr_zero, Perm.one_apply]
    have q : Perm.sign (block f (some x)) = Perm.sign (aug f) := by
      rw [block, map_mul, map_mul, mul_right_comm, ← map_mul, e, map_one, one_mul]
    rw [q]
    simp [aug]
  have odd := hp.out.odd_of_ne_two (by omega)
  have unit : (-(Perm.sign f : ℤ))^p = -(Perm.sign f : ℤ) := by
    have z : (-(Perm.sign f : ℤ)) ^ 2 = 1 := by
      rw [neg_sq]
      rw [sq]
      exact congrArg Units.val (show Perm.sign f * Perm.sign f = 1 by
        calc
          _ = Perm.sign f⁻¹ * Perm.sign f := by rw [Perm.sign_inv]
          _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one])
    obtain ⟨k,hk⟩ := odd
    calc
      _ = (-(Perm.sign f : ℤ))^(2*k+1) := congrArg (fun n : ℕ => (-(Perm.sign f : ℤ))^n) hk
      _ = _ := by rw [pow_succ, pow_mul, z, one_pow, one_mul]
  rw [sg, Fintype.prod_option]
  simp only [Int.cast_id, eq, prod_const, card_univ, ZMod.card, unit]
  simp [block]

def fwd (L : Latin I) := removeNone (L.row (some 0))
def rev (L : Latin I) := removeNone (L.col (some 0)) * Equiv.neg F
def mapping (L : Latin I) := fwd L * (rev L)⁻¹

theorem shape {L : Latin I} (r : reduced L) (t : fixed L) :
    L.row = block (fwd L) ∧ L.col = block (rev L * Equiv.neg F) := by
  have u : L.row (some 0) none = some 0 := by rw [L.agree, r.2, Perm.one_apply]
  have v : L.col (some 0) none = some 0 := by rw [← L.agree, r.1, Perm.one_apply]
  have neg2 : (Equiv.neg F : Perm F) * Equiv.neg F = 1 := by ext; simp
  constructor
  · funext i
    cases i with
    | none => exact r.1
    | some x =>
      ext1 y
      rw [block, Perm.mul_apply, Perm.mul_apply, fwd, aug_surj _ u, ← fixed_eq t, ← tr_add]
      simp
  · rw [rev,mul_assoc,neg2,mul_one]
    funext i
    cases i with
    | none => exact r.2
    | some x =>
      ext1 y
      rw [block, Perm.mul_apply, Perm.mul_apply, aug_surj _ v, ← L.agree, ← L.agree,
        ← fixed_eq t, ← tr_add]
      simp

lemma compatibility {L : Latin I} (r : reduced L) (t : fixed L) (d : F) :
    enc (fwd L d) = tr d (enc (rev L d)) := by
  have e := L.agree (some 0) (some d)
  rw [(shape r t).1, (shape r t).2] at e
  simpa [block,Perm.mul_apply] using e

lemma valid {L : Latin I} (h : 2 < p) (r : reduced L) (t : fixed L) :
    (∀ d, fwd L d - rev L d = d) ∧ fwd L 0 = 0 ∧ rev L 0 = 0 := by
  let a := (fwd L).symm 0
  have fa : fwd L a = 0 := (fwd L).apply_symm_apply _
  have ga : rev L a = 0 := by
    have q := compatibility r t a
    by_contra bad
    simp [enc,fa,bad] at q
  have eq (d : F) : fwd L d - rev L d = if d = a then 0 else d := by
    by_cases k : d = a
    · simp [k,fa,ga]
    have f : fwd L d ≠ 0 := fun e => k ((fwd L).injective (e.trans fa.symm))
    have g : rev L d ≠ 0 := fun e => k ((rev L).injective (e.trans ga.symm))
    have q := compatibility r t d
    simp [enc,f,g] at q
    rw [ite_eq_right k, q, add_sub_cancel_right]
  have sum : ∑ d, (fwd L d - rev L d) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp (fwd L) (fun x => x), Equiv.sum_comp (rev L) (fun x => x),
      sub_self]
  have z : a = 0 := by
    have rel (d : F) : fwd L d - rev L d = d - if d = a then a else 0 := by
      rw [eq]; by_cases e : d = a <;> simp [e]
    simp only [rel, sum_sub_distrib, all_sum h, sum_ite_eq', mem_univ, ite_true,
      zero_sub, neg_eq_zero] at sum
    exact sum
  rw [z] at fa ga
  exact ⟨fun d => by rw [eq,z]; by_cases e : d = 0 <;> simp [e],fa,ga⟩

lemma map_eq {L : Latin I} (h : 2 < p) (r : reduced L) (t : fixed L) (x : F) :
    mapping L x - x = (rev L)⁻¹ x := by
  simpa [mapping] using (valid h r t).1 ((rev L)⁻¹ x)

theorem maps {L : Latin I} (h : 2 < p) (r : reduced L) (t : fixed L) :
    Complete (mapping L) := by
  obtain ⟨_,a,b⟩ := valid h r t
  constructor
  · have u : (rev L)⁻¹ 0 = 0 := (rev L).injective (by rw [show rev L ((rev L)⁻¹ 0) = 0 from (rev L).apply_symm_apply _,b])
    rw [mapping,Perm.mul_apply,u,a]
  · rw [show (fun x => mapping L x - x) = ⇑((rev L)⁻¹) from funext (map_eq h r t)]
    exact Equiv.bijective _

theorem maps_inj {L M : Latin I} (h : 2 < p) (r : reduced L) (s : reduced M)
    (t : fixed L) (u : fixed M) (e : mapping L = mapping M) : L = M := by
  have g : (rev L)⁻¹ = (rev M)⁻¹ := by
    ext1 x
    rw [← map_eq h r t, ← map_eq h s u,e]
  have f : fwd L = fwd M := mul_right_cancel (show fwd L * (rev L)⁻¹ = fwd M * (rev L)⁻¹ by
    rw [← mapping, e, g]; rfl)
  exact Latin.byRow fun i j => by rw [(shape r t).1,(shape s u).1,f]

lemma block_formula (f : Perm F) (i j : F) :
    block f (some i) (some j) = tr i (enc (f (j-i))) := by
  simp [block,sub_eq_neg_add]

lemma block_shift (f : Perm F) (a : F) (i j : I) :
    block f (tr a i) (tr a j) = tr a (block f i j) := by
  cases i with
  | none => simp [block]
  | some i =>
    cases j with
    | none => simp [block]
    | some j => simp [block_formula,tr_add]

theorem maps_surj (σ : Perm F) (hs : Complete σ) :
    ∃ L : Latin I, (reduced L ∧ fixed L) ∧ mapping L = σ := by
  let δ : Perm F := Equiv.ofBijective (fun x => σ x - x) hs.2
  let g := δ⁻¹
  let f := σ * g
  have g0 : g 0 = 0 := δ.injective (by
    change δ (δ⁻¹ 0) = σ 0 - 0
    rw [show δ (δ⁻¹ 0) = 0 from δ.apply_symm_apply _,hs.1,sub_zero])
  have f0 : f 0 = 0 := by rw [show f 0 = σ (g 0) from rfl, g0,hs.1]
  have eq (d : F) : enc (f d) = tr d (enc (g d)) := by
    by_cases h : d = 0
    · simp [h,f0,g0,enc]
    have a : f d ≠ 0 := fun q => h (f.injective (q.trans f0.symm))
    have b : g d ≠ 0 := fun q => h (g.injective (q.trans g0.symm))
    have e : f d - g d = d := δ.apply_symm_apply d
    rw [enc,ite_eq_right a,enc,ite_eq_right b,tr_some, sub_eq_iff_eq_add.mp e]
  let k := g * Equiv.neg F
  have agree (i j : I) : block f i j = block k j i := by
    cases i with
    | none => cases j <;> simp [block]
    | some i =>
      cases j with
      | none => simp [block]
      | some j =>
        rw [block_formula,block_formula,eq,← tr_add,show i + (j-i) = j by abel,show k (i-j) = g (j-i) by
          simp [k]]
  let L : Latin I := ⟨block f,block k,agree⟩
  have t : fixed L := by
    intro a
    apply Latin.byRow
    intro i j
    change tr (-a) (block f (tr a i) (tr a j)) = block f i j
    rw [block_shift,← tr_add,neg_add_cancel,tr_zero]
  have r : reduced L := ⟨rfl,rfl⟩
  have recover (u v : Perm F) (e : block u = block v) : u = v := by
    have q := congrFun e (some 0)
    have z : tr (0 : F) = 1 := Equiv.ext tr_zero
    simp only [block,neg_zero,z,mul_one,one_mul,aug] at q
    exact Equiv.optionCongr_injective (mul_left_cancel q)
  have a : fwd L = f := recover _ _ (shape r t).1.symm
  have b : rev L = g := mul_right_cancel (recover _ _ (shape r t).2.symm)
  exact ⟨L,⟨r,t⟩,by rw [mapping,a,b]; exact mul_inv_cancel_right σ g⟩

theorem even_size (h : 2 < p) : Even (Fintype.card I) := by
  rw [Fintype.card_option,ZMod.card]
  obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩

lemma turn_red (a : F) (L : Latin I) : reduced (turn a L) ↔ reduced L := by
  have u : tr (-a) = (tr a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    ext1 x
    rw [Perm.mul_apply,← tr_add,neg_add_cancel,tr_zero,Perm.one_apply]
  simp only [reduced,turn,Latin.move,tr_none,u]
  constructor
  · rintro ⟨q,z⟩
    constructor
    · simpa [mul_assoc] using congrArg (fun v => tr a * v * (tr a)⁻¹) q
    · simpa [mul_assoc] using congrArg (fun v => tr a * v * (tr a)⁻¹) z
  · rintro ⟨q,z⟩
    simp [q,z]

theorem red_eq (h : 2 < p) :
    (redSum p : F) = ((Perm.sign (Equiv.neg F) : ℤ) : F) * completeSum p := by
  have v (a : F) (L : Latin I) :
      (if reduced (turn a L) then ((turn a L).score : F) else 0) =
      if reduced L then (L.score : F) else 0 := by
    simp only [turn_red]
    simp only [turn,Latin.score_move (even_size h)]
  unfold redSum Latin.mass completeSum
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero]
  rw [cyclic_sum turn turn_zero turn_add _ v, mul_sum]
  simp only [← ite_and, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun L _ => mapping L) ?_ ?_ ?_ ?_
  · intro L hL
    obtain ⟨_,t,r⟩ := mem_filter.mp hL
    exact mem_filter.mpr ⟨mem_univ _,maps h r t⟩
  · intro L hL M hM e
    obtain ⟨_,t,r⟩ := mem_filter.mp hL
    obtain ⟨_,u,s⟩ := mem_filter.mp hM
    exact maps_inj h r s t u e
  · intro σ hσ
    obtain ⟨L,⟨r,t⟩,e⟩ := maps_surj σ (mem_filter.mp hσ).2
    exact ⟨L,mem_filter.mpr ⟨mem_univ _,t,r⟩,e⟩
  · intro L hL
    obtain ⟨_,t,r⟩ := mem_filter.mp hL
    rw [Latin.score,(shape r t).1,(shape r t).2,block_sg h,block_sg h,mapping]
    simp only [map_mul,Perm.sign_inv,Units.val_mul,Int.cast_mul,Int.cast_neg]
    ring

theorem red_ne (h : 2 < p) : (redSum p : F) ≠ 0 := by
  rw [red_eq h, complete_sum h]
  refine mul_ne_zero ?_ ?_
  · exact (Units.map (Int.castRingHom F).toMonoidHom (Perm.sign (Equiv.neg F))).ne_zero
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun q => (Nat.not_le_of_lt (show p - 1 < p by omega)) ((hp.out.dvd_factorial).mp q)

end PrimeRota
