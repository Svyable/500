module

public import Erdos589Grid
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Bertrand

/-! A reverse sampling bound on the number of independent subsets of the cube. -/

@[expose] public section
open Finset
open scoped Classical
namespace Erdos589.Grid

variable {k p t r : ℕ}

noncomputable def triples (S : Finset (Word k)) :=
  (S.powersetCard 3).filter fun e : Finset (Word k) =>
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ z : ℝ, z • (point b - point a) + point a = point c

/-- Run the sampling argument backwards. If the escape count were small,
a t-set could simultaneously contain no triple and fail to escape. -/
theorem reverse_sample (S : Finset (Word k)) (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hn : r*(2*t) ≤ S.card) (hb : (triples S).card < t*r^3) :
    r^t < (escapes k t).card := by
  by_contra! he
  let D := (escapes k t).filter (fun U => U ⊆ S)
  have hd : D ⊆ S.powersetCard t := by
    intro U hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    exact mem_powersetCard.mpr ⟨h₂,(mem_powersetCard.mp (mem_filter.mp h₁).1).2⟩
  have hl : 2*t ≤ S.card := (Nat.le_mul_of_pos_left _ hr).trans hn
  have h₁ : (triples S).card * (S.card-3).choose (2*t-3) < t * S.card.choose (2*t) := by
    calc
      _ < t*r^3 * (S.card-3).choose (2*t-3) :=
        Nat.mul_lt_mul_of_pos_right hb (Nat.choose_pos (by omega))
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (sample_factor hr hn (by omega))
  have h₂ : D.card * (S.card-t).choose (2*t-t) ≤ S.card.choose (2*t) :=
    (Nat.mul_le_mul_right _ (le_trans (card_filter_le _ _) he)).trans
      (sample_factor hr hn (by omega))
  obtain ⟨T,hT,hc,hgood⟩ := Sample.alter (B := triples S) (filter_subset _ _) hd
    (by decide : 0 < 3) (by omega) (show t ≤ 2*t by omega) hl (by
      rw [show 2*t+1-t = t+1 by omega,mul_add,mul_one,mul_comm (S.card.choose (2*t)) t]
      exact Nat.add_lt_add_of_lt_of_le h₁ h₂)
  apply hgood T _ Subset.rfl
  refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩,hT⟩)
  intro a ha b hb' c hc' hab hac hbc z hz
  let e : Finset (Word k) := {a,b,c}
  have hes : e ⊆ T := by simp [e,insert_subset_iff,ha,hb',hc']
  refine hgood e (mem_union_left _ (mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨hes.trans hT,by simp [e,hab,hac,hbc]⟩,
    a,by simp [e],b,by simp [e],c,by simp [e],hab,hac,hbc,z,hz⟩)) hes

namespace Cap

abbrev Dir := Fin 3 → ℤ

def Along (a b : Word k) (u : Dir) (m : ℤ) : Prop :=
  ∀ i, m*u i = ((b i).val : ℤ) - (a i).val

lemma Along.bound {a b : Word k} {u : Dir} {m : ℤ} (hm : Along a b u m) (i) :
    m.natAbs * (u i).natAbs ≤ k := by
  rw [← Int.natAbs_mul, hm i]
  omega

lemma Along.nz {a b : Word k} {u : Dir} {m : ℤ} (hm : Along a b u m) (h : a ≠ b) : m ≠ 0 := by
  rintro rfl
  apply h
  funext i
  have e := hm i
  rw [zero_mul] at e
  exact Fin.ext (by omega)

lemma Along.diff {a b c : Word k} {u : Dir} {m n : ℤ}
    (hm : Along a b u m) (hn : Along a c u n) : Along b c u (n-m) := by
  intro i
  rw [sub_mul, hn i,hm i]
  ring

variable [Fact p.Prime]

lemma reduce_dir {a b c : Word k} (i : Fin 3) (u : Dir) (hi : u i ≠ 0)
    (m n : ℤ) (hm : Along a b u m) (hn : Along a c u n) :
    ∃ v : Dir, (∃ j, (v j : ZMod p) ≠ 0) ∧ ∃ x y : ℤ, Along a b v x ∧ Along a c v y := by
  by_cases h : ∃ j, (u j : ZMod p) ≠ 0
  · exact ⟨u,h,m,n,hm,hn⟩
  push Not at h
  choose v hv using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h j)
  have hvi : v i ≠ 0 := right_ne_zero_of_mul ((hv i) ▸ hi : (p : ℤ) * v i ≠ 0)
  exact reduce_dir i v hvi (m*p) (n*p)
    (fun j => by rw [mul_assoc,← hv]; exact hm j)
    (fun j => by rw [mul_assoc,← hv]; exact hn j)
termination_by (u i).natAbs
decreasing_by
  rw [hv i,Int.natAbs_mul,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hvi) (Fact.out : p.Prime).one_lt

lemma param {a b c : Word k} (hab : a ≠ b)
    (z : ℝ) (hz : z • (point b - point a) + point a = point c) :
    ∃ v : Dir, (∃ j, (v j : ZMod p) ≠ 0) ∧ ∃ x y : ℤ, Along a b v x ∧ Along a c v y := by
  let D := point b - point a
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (point_inj.ne hab.symm)
  obtain ⟨v,hv⟩ := primitive D i (sub_ne_zero.mpr hi)
  have key (w : Word k) (t : ℝ) (ht : t • D + point a = point w) :
      ∃ m : ℤ, Along a w v m := by
    have hd (l) : t * D l = (((w l).val : ℤ) - (a l).val : ℤ) := by
      have e : t * D l + ((a l).val : ℝ) = (w l).val := congrFun ht l
      push_cast
      exact eq_sub_of_add_eq e
    obtain ⟨m,hm⟩ := hv t (fun l => ⟨_,hd l⟩)
    exact ⟨m,fun l => Int.cast_injective (α := ℝ) ((hm l).symm.trans (hd l))⟩
  obtain ⟨m,hm⟩ := key b 1 (by simp [D])
  obtain ⟨n,hn⟩ := key c z hz
  have hnz : m * v i ≠ 0 := by
    rw [hm i]
    intro he
    apply hi
    unfold point
    exact_mod_cast sub_eq_zero.mp he
  exact reduce_dir i v (right_ne_zero_of_mul hnz) m n hm hn

def level (d : ZMod p) (a : Word k) : ZMod p :=
  ((a 0).val : ZMod p)^2 - d*((a 1).val : ZMod p)^2 - (a 2).val

def quad (d : ZMod p) (u : Dir) : ZMod p :=
  (u 0 : ZMod p)^2 - d*(u 1 : ZMod p)^2

def lin (d : ZMod p) (a : Word k) (u : Dir) : ZMod p :=
  2*(a 0).val*(u 0 : ZMod p) - 2*d*(a 1).val*(u 1 : ZMod p) - u 2

noncomputable def root (d : ZMod p) (a : Word k) (u : Dir) := -lin d a u / quad d u

lemma roots {d : ZMod p} (hd : ¬ IsSquare d) {a b : Word k}
    (he : level d b = level d a) {u : Dir} (hu : ∃ j, (u j : ZMod p) ≠ 0)
    {m : ℤ} (hm : Along a b u m) :
    (m : ZMod p) = 0 ∨ (m : ZMod p) = root d a u := by
  have h (i) : ((b i).val : ZMod p) = (m : ZMod p)*u i + (a i).val := by
    have e := congrArg (fun z : ℤ => (z : ZMod p)) (hm i)
    push_cast at e
    exact (eq_sub_iff_add_eq.mp e).symm
  have hz : (m : ZMod p) * ((m : ZMod p)*quad d u + lin d a u) = 0 := by
    unfold level at he
    rw [h,h,h] at he
    unfold lin quad
    linear_combination he
  rcases mul_eq_zero.mp hz with h0|hl
  · exact Or.inl h0
  right
  have hq : quad d u ≠ 0 := by
    intro hq
    rw [hq,mul_zero,zero_add] at hl
    have hy : (u 1 : ZMod p) = 0 := by
      by_contra hne
      apply hd
      refine ⟨(u 0 : ZMod p) / u 1,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 hne)]
      exact (sub_eq_zero.mp hq).symm
    have hx : (u 0 : ZMod p) = 0 := by
      simp [quad,hy] at hq
      exact hq
    have h2 : (u 2 : ZMod p) = 0 := by simpa [lin,hx,hy] using hl
    obtain ⟨j,hj⟩ := hu
    fin_cases j
    · exact hj hx
    · exact hj hy
    · exact hj h2
  exact (eq_div_iff hq).mpr (eq_neg_of_add_eq_zero_left hl)

lemma big {m : ℤ} (h : (m : ZMod p) = 0) (hm : m ≠ 0) : p ≤ m.natAbs := by
  simpa using Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) hm

lemma short {d : ZMod p} (hd : ¬ IsSquare d) {a b c : Word k} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hb : level d b = level d a) (hc : level d c = level d a)
    {u : Dir} (hu : ∃ j, (u j : ZMod p) ≠ 0) {m n : ℤ}
    (hm : Along a b u m) (hn : Along a c u n) (i : Fin 3) :
    (u i).natAbs ≤ k/p := by
  apply (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mpr
  rw [mul_comm]
  rcases roots hd hb hu hm with h|h
  · exact (Nat.mul_le_mul_right _ (big h (hm.nz hab))).trans (hm.bound i)
  rcases roots hd hc hu hn with e|e
  · exact (Nat.mul_le_mul_right _ (big e (hn.nz hac))).trans (hn.bound i)
  have h0 : ((n-m : ℤ) : ZMod p) = 0 := by rw [Int.cast_sub,e,h,sub_self]
  exact (Nat.mul_le_mul_right _ (big h0 ((hm.diff hn).nz hbc))).trans ((hm.diff hn).bound i)

abbrev Step (l : ℕ) := Bool × Fin (2*(2*l)+1)

def readStep {l : ℕ} (w : ZMod p) (f : Step l) : ℤ :=
  p * readInt (s := 2*l) f.2 + if f.1 then (w.val : ℤ) else 0

lemma writeStep {m : ℤ} {s : ℕ} (hs : 0 < s) (hp : s ≤ k/p)
    (hm : m.natAbs*s ≤ k) {w : ZMod p} (hw : (m : ZMod p) = 0 ∨ (m : ZMod p) = w) :
    ∃ f : Step (k/p/s), readStep w f = m := by
  let b := decide ((m : ZMod p) = w)
  let z : ℤ := if b then (w.val : ℤ) else 0
  have hz : z.natAbs ≤ p := by
    have := w.val_lt
    unfold z
    split <;> omega
  have he : ((m-z : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub]
    rcases hw with h|h
    · by_cases e : w = 0
      · simp [z,b,h,e]
      · simp [z,b,h,Ne.symm e]
    · simp [z,b,h]
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hq' : p*q.natAbs ≤ m.natAbs+p := by
    have h := congrArg Int.natAbs hq
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    omega
  have hh : q.natAbs ≤ k/p/s + 1 := by
    have hl : q.natAbs - 1 ≤ k/p/s := by
      rw [Nat.le_div_iff_mul_le hs, Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos]
      have h₁ : (q.natAbs-1)*p ≤ m.natAbs := by
        rw [Nat.sub_mul,one_mul,mul_comm]
        omega
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right _ h₁).trans hm
    omega
  have : 1 ≤ k/p/s := (Nat.le_div_iff_mul_le hs).mpr (by simpa using hp)
  obtain ⟨e,he'⟩ := encode (s := 2*(k/p/s)) (z := q) (by omega)
  refine ⟨(b,e),?_⟩
  change (p : ℤ) * readInt (s := 2*(k/p/s)) e + z = m
  rw [he',← hq, sub_add_cancel]

abbrev Packet (k p s : ℕ) := (Fin 3 → Fin (2*(2*s)+1)) × Step (k/p/s) × Step (k/p/s)

noncomputable def land (a : Word k) (u : Dir) (m : ℤ) : Fin 3 → ℝ :=
  fun i => ↑(m*u i) + point a i

lemma Along.land_eq {a b : Word k} {u : Dir} {m : ℤ} (hm : Along a b u m) :
    land a u m = point b := by
  funext i
  simp [land,hm i,point]

noncomputable def unpack {s : ℕ} (d : ZMod p) (a : Word k)
    (q : Packet k p s) : Finset (Fin 3 → ℝ) :=
  let v : Dir := fun i => readInt (s := 2*s) (q.1 i)
  let w := root d a v
  {point a,land a v (readStep w q.2.1),land a v (readStep w q.2.2)}

lemma cover {d : ZMod p} (hd : ¬ IsSquare d) {a b c : Word k} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hb : level d b = level d a) (hc : level d c = level d a)
    (z : ℝ) (hz : z • (point b - point a) + point a = point c) :
    ∃ j ∈ range (Nat.log 2 (k/p)+1), ∃ q : Packet k p (2^j),
      unpack d a q = {point a,point b,point c} := by
  obtain ⟨u,hu,m,n,hm,hn⟩ := param (p := p) hab z hz
  obtain ⟨l,_,hl⟩ := exists_max_image (univ : Finset (Fin 3)) (fun l => (u l).natAbs) univ_nonempty
  let M := (u l).natAbs
  have hp : 0 < M := by
    obtain ⟨i,hi⟩ := hu
    have hui : u i ≠ 0 := fun e => hi (by rw [e,Int.cast_zero])
    exact lt_of_lt_of_le (Int.natAbs_pos.mpr hui) (hl i (mem_univ _))
  have hmk : M ≤ k/p := short hd hab hac hbc hb hc hu hm hn l
  let j := Nat.log 2 M
  have hs : 2^j ≤ M := Nat.pow_log_le_self 2 hp.ne'
  have ht : M < 2 * 2^j := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) M
  have hv' (r) : (u r).natAbs ≤ 2 * 2^j := (hl r (mem_univ _)).trans ht.le
  choose v hv using fun r => encode (hv' r)
  obtain ⟨f,hf⟩ := writeStep (by positivity) (hs.trans hmk)
    ((Nat.mul_le_mul_left _ hs).trans (hm.bound l)) (roots hd hb hu hm)
  obtain ⟨g,hg⟩ := writeStep (by positivity) (hs.trans hmk)
    ((Nat.mul_le_mul_left _ hs).trans (hn.bound l)) (roots hd hc hu hn)
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hmk)),(v,f,g),?_⟩
  simp only [unpack,funext hv,hf,hg,hm.land_eq,hn.land_eq]

omit [Fact p.Prime] in
lemma packets {j : ℕ} (h : 2^j ≤ k/p) :
    Fintype.card (Packet k p (2^j)) ≤ 12500 * (k/p)^2 * 2^j := by
  let s := 2^j
  have hs : 0 < s := by unfold s; positivity
  have hq : 1 ≤ k/p/s := (Nat.le_div_iff_mul_le hs).mpr (by simpa using h)
  have hm : s*(k/p/s) ≤ k/p := Nat.mul_div_le _ _
  simp only [Packet,Step,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_fin,Fintype.card_bool]
  calc
    _ ≤ (5*s)^3 * ((10*(k/p/s)) * (10*(k/p/s))) := by
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_left (by unfold s at *; omega) _
      · exact Nat.mul_le_mul (by unfold s at *; omega) (by unfold s at *; omega)
    _ = 12500 * (s*(k/p/s))^2 * s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))

lemma blocks (x : ℕ) : ∑ j ∈ range x, 2^j < 2^x := by
  induction x with
  | zero => simp
  | succ x ih => rw [sum_range_succ,pow_succ]; omega

theorem sparse {d : ZMod p} (hd : ¬ IsSquare d) {S : Finset (Word k)}
    (hs : ∀ a ∈ S, ∀ b ∈ S, level d b = level d a) :
    (triples S).card ≤ S.card * (25000 * (k/p)^3) := by
  by_cases h : (triples S).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  have hk : p ≤ k := by
    obtain ⟨e,he⟩ := h
    obtain ⟨he',a,ha,b,hb,c,hc,hab,hac,hbc,z,hz⟩ := mem_filter.mp he
    have hes := (mem_powersetCard.mp he').1
    obtain ⟨u,hu,m,n,hm,hn⟩ := param (p := p) hab z hz
    have hbound := short hd hab hac hbc (hs a (hes ha) b (hes hb))
      (hs a (hes ha) c (hes hc)) hu hm hn
    obtain ⟨i,hi⟩ := hu
    have hui : u i ≠ 0 := fun e => hi (by rw [e,Int.cast_zero])
    have hpos : 1 ≤ k/p := (Int.natAbs_pos.mpr hui).trans_le (hbound i)
    simpa using (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mp hpos
  let L := range (Nat.log 2 (k/p) + 1)
  let B := fun (a : Word k) (j : ℕ) =>
    (univ : Finset (Packet k p (2^j))).image (unpack d a)
  let G := fun a => L.biUnion (B a)
  have hkp : 0 < k/p := Nat.div_pos hk (Fact.out : p.Prime).pos
  have size (a : Word k) (_ : a ∈ S) : (G a).card ≤ 25000*(k/p)^3 := by
    have hle : 2 ^ (Nat.log 2 (k/p)) ≤ k/p := Nat.pow_log_le_self 2 hkp.ne'
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ j ∈ L, 12500*(k/p)^2 * 2^j := by
        apply sum_le_sum
        intro j hj
        have hh := Nat.le_of_lt_succ (mem_range.mp hj)
        exact card_image_le.trans (by
          rw [card_univ]
          exact packets ((Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hle))
      _ = 12500*(k/p)^2 * (∑ j ∈ L, 2^j) := by rw [mul_sum]
      _ ≤ 12500*(k/p)^2 * ((k/p)*2) := by
        apply Nat.mul_le_mul_left
        exact (blocks _).le.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ hle)
      _ = _ := by ring
  let f := fun e : Finset (Word k) => e.image point
  have hi : Function.Injective f := by
    intro A B h
    ext x
    have hh := congrArg (fun T : Finset (Fin 3 → ℝ) => point x ∈ T) h
    simpa [f,point_inj.eq_iff] using hh
  have sub : (triples S).image f ⊆ S.biUnion G := by
    intro T hT
    obtain ⟨e,he,rfl⟩ := mem_image.mp hT
    obtain ⟨he',a,ha,b,hb,c,hc,hab,hac,hbc,z,hz⟩ := mem_filter.mp he
    obtain ⟨hes,he3⟩ := mem_powersetCard.mp he'
    have eq : ({a,b,c} : Finset (Word k)) = e := eq_of_subset_of_card_le
      (by simp [insert_subset_iff,ha,hb,hc]) (by simp [he3,hab,hac,hbc])
    obtain ⟨j,hj,q,hq⟩ := cover hd hab hac hbc (hs a (hes ha) b (hes hb))
      (hs a (hes ha) c (hes hc)) z hz
    refine mem_biUnion.mpr ⟨a,hes ha,mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨q,mem_univ _,?_⟩⟩⟩
    simp [f,← eq,hq]
  rw [← card_image_of_injective (triples S) hi]
  exact (card_le_card sub).trans (card_biUnion_le.trans (by
    simpa using sum_le_card_nsmul S _ _ size))

end Cap

/-- A translate of the quadratic surface supplies enough points. Truncate
the richest level before comparing the triple budget. -/
theorem escape_many [Fact p.Prime] (hp : 2 < p) (ht : 2 ≤ t) (hr : 1 ≤ r)
    (hN : p*(r*(2*t)) ≤ k^3) (hsmall : 50000*(k/p)^3 < r^2) :
    r^t < (escapes k t).card := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ringChar.eq (ZMod p) p]; omega)
  let f := Cap.level (k := k) d
  let U := fun y => (univ : Finset (Word k)).filter fun a => f a = y
  obtain ⟨y,_,hy⟩ := exists_max_image (univ : Finset (ZMod p)) (fun y => (U y).card) univ_nonempty
  have hsize : k^3 ≤ p*(U y).card := by
    calc
      _ = (univ : Finset (Word k)).card := by simp [Word]
      _ = ∑ z : ZMod p, (U z).card :=
        card_eq_sum_card_fiberwise (t := univ) (f := f) (fun _ _ => mem_univ _)
      _ ≤ _ := by simpa [ZMod.card] using sum_le_card_nsmul univ (fun z => (U z).card) _ hy
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left (hN.trans hsize)
    (show 0 < p by omega))
  apply reverse_sample S ht hr hc.ge
  have hs : ∀ a ∈ S, ∀ b ∈ S, f b = f a := fun a ha b hb =>
    ((mem_filter.mp (hS hb)).2).trans (mem_filter.mp (hS ha)).2.symm
  calc
    _ ≤ _ := Cap.sparse hd hs
    _ = t*r*(50000*(k/p)^3) := by rw [hc]; ring
    _ < t*r*r^2 := Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = _ := by ring

end Erdos589.Grid

namespace Erdos589.Grid

variable {n k t r : ℕ}

lemma scale_lower (hsize : r*(2*n) ≤ k^3)
    (hfour : (Nat.log 2 k+1)*(3375*k^6) < n*r^4) :
    13500*(Nat.log 2 k+1)*n < r^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a := n*r^2)
  calc
    _ = (Nat.log 2 k+1)*(3375*(r*(2*n))^2) := by ring
    _ ≤ (Nat.log 2 k+1)*(3375*(k^3)^2) := by gcongr
    _ = (Nat.log 2 k+1)*(3375*k^6) := by ring
    _ < _ := hfour
    _ = _ := by ring

lemma volume (hr : 1 ≤ r) (ht : 2 ≤ t) (hk : 4 ≤ k)
    (hlarge : 50000 < r^2) (hsize : 8*r*t ≤ k^3)
    (he : (escapes k t).card ≤ r^t) :
    k^6 ≤ 3200000*r*t^3 := by
  let L := min (k/2) (k^3/(4*r*t))
  have hrt : 0 < 4*r*t := by positivity
  have hl : 2 ≤ L := le_min (by omega) ((Nat.le_div_iff_mul_le hrt).mpr
    (by rw [show 2*(4*r*t) = 8*r*t by ring]; exact hsize))
  obtain ⟨p,hp,hle,hpL⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hN : p*(r*(2*t)) ≤ k^3 := by
    have h := (Nat.le_div_iff_mul_le hrt).mp (show L ≤ k^3/(4*r*t) from min_le_right _ _)
    calc
      _ ≤ 2*L*(r*(2*t)) := Nat.mul_le_mul_right _ hpL
      _ = L*(4*r*t) := by ring
      _ ≤ _ := h
  have hq : r^2 ≤ 50000*(k/p)^3 := le_of_not_gt (fun h =>
    he.not_gt (escape_many hp2 ht hr hN h))
  have hdiv : k^3/(4*r*t) < p := by
    by_contra! hh
    have hh' : k/2 < p := by unfold L at hle; omega
    have h1 : k/p ≤ 1 := by
      have := Nat.div_lt_iff_lt_mul hp.pos |>.mpr (show k < 2*p by omega)
      omega
    have h2 := (Nat.mul_le_mul_left 50000 (Nat.pow_le_pow_left h1 3))
    omega
  have hbound : k^2*(k/p) ≤ 4*r*t := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    calc
      _ = k^2*(p*(k/p)) := by ring
      _ ≤ k^2*k := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = k^3 := by ring
      _ ≤ _ := ((Nat.div_lt_iff_lt_mul hrt).mp hdiv).le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  calc
    _ ≤ (50000*(k/p)^3)*k^6 := Nat.mul_le_mul_right _ hq
    _ = 50000*(k^2*(k/p))^3 := by ring
    _ ≤ 50000*(4*r*t)^3 := by gcongr
    _ = _ := by ring

lemma one_escape (k : ℕ) : k^3 ≤ (escapes k 1).card := by
  rw [show k^3 = (univ : Finset (Word k)).card by simp [Word]]
  apply card_le_card_of_injOn (fun a => ({a} : Finset (Word k)))
  · intro a _
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp⟩,?_⟩
    intro x hx y hy z _ hxy
    exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  · intro a _ b _ he
    simpa using he

/-- Every successful invocation of grid_sample with a nontrivial target
pays the five-sixths power and a logarithmic loss. -/
theorem grid_log_barrier (hr : 1 ≤ r) (hn : 2 ≤ n)
    (ht : 0 < t) (hsmall : 4*t ≤ n) (hsize : r*(2*n) ≤ k^3)
    (hfour : (Nat.log 2 k+1)*(3375*k^6) < n*r^4)
    (he : (escapes k t).card ≤ r^t) :
    (Nat.log 2 k+1)*n^5 < 50000000*t^6 := by
  have ht2 : 2 ≤ t := by
    by_contra! h
    rw [show t = 1 by omega,pow_one] at he
    have h1 := (one_escape k).trans he
    have h2 := (Nat.mul_le_mul_left r (show 2 ≤ 2*n by omega)).trans (hsize.trans h1)
    omega
  have hl := scale_lower hsize hfour
  have hlarge : 50000 < r^2 := by
    have := Nat.mul_le_mul_right n (show 13500 ≤ 13500*(Nat.log 2 k+1) by omega)
    omega
  have hk : 4 ≤ k := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left (show k ≤ 3 by omega) 3
    have h2 := (Nat.le_mul_of_pos_right r (show 0 < 2*n by omega)).trans (hsize.trans h1)
    have := Nat.pow_le_pow_left h2 2
    omega
  have hvol := volume hr ht2 hk hlarge (by
    rw [show 8*r*t = r*(2*(4*t)) by ring]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsmall)).trans hsize) he
  have hlow : r*n^2 ≤ 800000*t^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*r by positivity)
    calc
      _ = (r*(2*n))^2 := by ring
      _ ≤ (k^3)^2 := Nat.pow_le_pow_left hsize _
      _ = k^6 := by ring
      _ ≤ _ := hvol
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := 13500)
  calc
    _ = 13500*(Nat.log 2 k+1)*n*n^4 := by ring
    _ < r^2*n^4 := Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = (r*n^2)^2 := by ring
    _ ≤ (800000*t^3)^2 := Nat.pow_le_pow_left hlow _
    _ = 640000000000*t^6 := by ring
    _ ≤ 675000000000*t^6 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem grid_barrier_five_sixths (hr : 1 ≤ r) (hn : 2 ≤ n)
    (ht : 0 < t) (hsize : r*(2*n) ≤ k^3)
    (hfour : (Nat.log 2 k+1)*(3375*k^6) < n*r^4)
    (he : (escapes k t).card ≤ r^t) : n^5 < 50000000*t^6 := by
  by_cases h : 4*t ≤ n
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt
      (grid_log_barrier hr hn ht h hsize hfour he)
  · calc
      _ < (4*t)^5 := Nat.pow_lt_pow_left (by omega) (by decide)
      _ = 1024*t^5 := by ring
      _ ≤ 50000000*t^5 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))

#print axioms reverse_sample
#print axioms Cap.sparse
#print axioms escape_many
#print axioms grid_log_barrier
#print axioms grid_barrier_five_sixths

end Erdos589.Grid

namespace Erdos589.Grid

variable {k t n p : ℕ}

/-- Parent samples allowing even one adversarial thinning with no escape.
There is no four-point restriction on the choice of the thinning. -/
noncomputable def successes (k n t : ℕ) :=
  ((univ : Finset (Word k)).powersetCard (2*n)).filter fun U =>
    ∃ T ⊆ U, T.card = n ∧ ∀ W ∈ escapes k t, ¬ W ⊆ T

lemma color_charge (f : Word k → ZMod p) [Fact p.Prime] {B : Finset (Finset (Word k))}
    (hB : ∀ e ∈ B, e.Nonempty)
    (hcover : ∀ y : ZMod p, triples (univ.filter fun w => f w = y) ⊆ B)
    {U : Finset (Word k)} (hu : ∃ T ⊆ U, T.card = n ∧ ∀ W ∈ escapes k t, ¬ W ⊆ T) :
    n ≤ p*t + (Sample.inside B U).card := by
  obtain ⟨T,hT,hc,hno⟩ := hu
  obtain ⟨V,hv,hlen,hclean⟩ := Sample.clean hB T
  have small (y : ZMod p) : (V.filter fun w => f w = y).card ≤ t := by
    by_contra! h
    obtain ⟨W,hw,he⟩ := exists_subset_card_eq h.le
    have hsub := hw.trans (filter_subset _ _)
    apply hno W _ (hsub.trans hv)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,?_⟩
    intro a ha b hb c hc' hab hac hbc z hz
    let e : Finset (Word k) := {a,b,c}
    have hes : e ⊆ W := by simp [e,insert_subset_iff,ha,hb,hc']
    refine hclean e (hcover y (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨?_,by simp [e,hab,hac,hbc]⟩,
      a,by simp [e],b,by simp [e],c,by simp [e],hab,hac,hbc,z,hz⟩)) (hes.trans hsub)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hw (hes hx))).2⟩
  have hv' : V.card ≤ p*t := by
    rw [card_eq_sum_card_fiberwise (t := univ) (f := f) (fun _ _ => mem_univ _)]
    simpa [ZMod.card] using sum_le_card_nsmul univ (fun y => (V.filter fun w => f w = y).card)
      t (fun y _ => small y)
  have hle : Sample.inside B T ⊆ Sample.inside B U := fun _ he =>
    mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hT⟩
  exact hc ▸ hlen.trans (Nat.add_le_add hv' (card_le_card hle))

lemma fraction {N l a : ℕ} (hl : l ≤ N) (ha : a ≤ l) :
    N^a * (N-a).choose (l-a) ≤ l^a * N.choose l := by
  induction a generalizing l N with
  | zero => simp
  | succ a ih =>
    obtain _|l := l
    · omega
    obtain _|N := N
    · omega
    by_cases h : l = 0
    · have ha' : a = 0 := by omega
      subst l a
      simp
    have hi := ih (N := N) (l := l) (by omega) (by omega)
    have hm : (N+1)*l ≤ (l+1)*N := by nlinarith
    apply Nat.le_of_mul_le_mul_right _ (show 0 < l^a by positivity)
    rw [Nat.succ_sub_succ,Nat.succ_sub_succ]
    calc
      _ = ((N+1)*l)^a * ((N+1) * (N-a).choose (l-a)) := by rw [mul_pow]; ring
      _ ≤ ((l+1)*N)^a * ((N+1) * (N-a).choose (l-a)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
      _ = (l+1)^a * (N+1) * (N^a * (N-a).choose (l-a)) := by rw [mul_pow]; ring
      _ ≤ (l+1)^a * (N+1) * (l^a * N.choose l) := Nat.mul_le_mul_left _ hi
      _ = (l+1)^a * l^a * ((N+1)*N.choose l) := by ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

lemma charge_family [Fact p.Prime] (hp : 2 < p) (hpt : 2*p*t ≤ n) :
    ∃ B : Finset (Finset (Word k)), B ⊆ (univ : Finset (Word k)).powersetCard 3 ∧
      B.card ≤ k^3*(25000*(k/p)^3) ∧
      ∀ T : Finset (Word k), (∀ W ∈ escapes k t, ¬ W ⊆ T) →
        2*T.card ≤ n + 2*(Sample.inside B T).card := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ringChar.eq (ZMod p) p]; omega)
  let f := Cap.level (k := k) d
  let W := (univ : Finset (Word k))
  let A := fun y => W.filter fun w => f w = y
  let B := (univ : Finset (ZMod p)).biUnion fun y => triples (A y)
  have hw : W.card = k^3 := by simp [W,Word]
  have hB : B ⊆ W.powersetCard 3 := by
    intro e he
    obtain ⟨y,_,hey⟩ := mem_biUnion.mp he
    obtain ⟨_,hc⟩ := mem_powersetCard.mp (mem_filter.mp hey).1
    exact mem_powersetCard.mpr ⟨subset_univ _,hc⟩
  have hb (e) (he : e ∈ B) : e.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp (hB he)).2]; decide)
  have hcover (y : ZMod p) : triples (A y) ⊆ B := fun _ he =>
    mem_biUnion.mpr ⟨y,mem_univ _,he⟩
  have hsize : B.card ≤ k^3*(25000*(k/p)^3) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ y : ZMod p, (A y).card*(25000*(k/p)^3) := by
        apply sum_le_sum
        intro y _
        exact Cap.sparse hd (fun _ ha _ hb' =>
          ((mem_filter.mp hb').2).trans (mem_filter.mp ha).2.symm)
      _ = _ := by
        rw [← sum_mul,← hw]
        exact congrArg (fun z => z*(25000*(k/p)^3))
          (card_eq_sum_card_fiberwise (s := W) (t := univ) (f := f) (fun _ _ => mem_univ _)).symm
  refine ⟨B,hB,hsize,?_⟩
  intro T hno
  have h := color_charge (n := T.card) (U := T) f hb hcover ⟨T,Subset.rfl,rfl,hno⟩
  rw [mul_assoc] at hpt
  omega

lemma success_prime [Fact p.Prime] (hp : 2 < p) (hn : 2 ≤ n)
    (hl : 2*n ≤ k^3) (hpt : 2*p*t ≤ n) :
    (successes k n t).card * (k^3*p^3) ≤ 400000*n^2*(k^3).choose (2*n) := by
  obtain ⟨B,hB,hsize,hcharge⟩ := charge_family (k := k) hp hpt
  let W := (univ : Finset (Word k))
  let L := W.powersetCard (2*n)
  let D := successes k n t
  let cost := fun U => (Sample.inside B U).card
  have hw : W.card = k^3 := by simp [W,Word]
  have hcost : D.card*n ≤ 2 * (B.card * (k^3-3).choose (2*n-3)) := by
    have hsum : ∑ U ∈ L, cost U ≤ B.card * (k^3-3).choose (2*n-3) := by
      rw [← hw]
      exact Sample.count B hB (2*n)
    calc
      _ = ∑ _U ∈ D, n := by simp
      _ ≤ ∑ U ∈ D, 2 * cost U := by
        apply sum_le_sum
        intro U hu
        obtain ⟨T,hT,hc,hno⟩ := (mem_filter.mp hu).2
        have h := hcharge T hno
        have hle : Sample.inside B T ⊆ Sample.inside B U := fun _ he =>
          mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans hT⟩
        have := card_le_card hle
        unfold cost
        omega
      _ ≤ ∑ U ∈ L, 2 * cost U :=
        sum_le_sum_of_subset (show D ⊆ L from filter_subset _ _)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hsum
  have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hl; omega)
  have hp' : 0 < p := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (k^3)^2*n by positivity)
  calc
    _ = (D.card*n) * ((k^3)^3*p^3) := by unfold D; ring
    _ ≤ (2 * (B.card * (k^3-3).choose (2*n-3))) * ((k^3)^3*p^3) :=
      Nat.mul_le_mul_right _ hcost
    _ = 2 * B.card * p^3 * ((k^3)^3 * (k^3-3).choose (2*n-3)) := by ring
    _ ≤ 2 * (k^3*(25000*(k/p)^3)) * p^3 * ((2*n)^3 * (k^3).choose (2*n)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize))
        (fraction (a := 3) hl (by omega))
    _ = ((k^3)*400000*n^3*(k^3).choose (2*n)) * (p*(k/p))^3 := by ring
    _ ≤ ((k^3)*400000*n^3*(k^3).choose (2*n)) * k^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) _)
    _ = _ := by ring

/-- Even choosing the best n survivors of a uniform 2n-sample succeeds
on at most this fraction of samples. -/
theorem thinning_tail (ht : 1 ≤ t) (hn : 8*t ≤ n) (hl : 2*n ≤ k^3) :
    (successes k n t).card * (n*k^3) ≤ 25600000*t^3*(k^3).choose (2*n) := by
  have h4 : 0 < 4*t := by omega
  have h2 : 2 ≤ n/(4*t) := (Nat.le_div_iff_mul_le h4).mpr (by omega)
  obtain ⟨p,hp,hle,hpL⟩ := Nat.exists_prime_lt_and_le_two_mul (n/(4*t)) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hpt : 2*p*t ≤ n := by
    calc
      _ ≤ 2*(2*(n/(4*t)))*t := by gcongr
      _ = (4*t)*(n/(4*t)) := by ring
      _ ≤ _ := Nat.mul_div_le _ _
  have h := success_prime (by omega : 2 < p) (by omega : 2 ≤ n) hl hpt
  have hnp : n ≤ p*(4*t) := ((Nat.div_lt_iff_lt_mul h4).mp hle).le
  have hn0 : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    _ = (successes k n t).card * k^3 * n^3 := by ring
    _ ≤ (successes k n t).card * k^3 * (p*(4*t))^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnp _)
    _ = (successes k n t).card * (k^3*p^3) * (4*t)^3 := by ring
    _ ≤ 400000*n^2*(k^3).choose (2*n) * (4*t)^3 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

#print axioms thinning_tail

end Erdos589.Grid

namespace Erdos589.Grid

/-- A cover satisfying the exact binomial budget from cube_cover_upper
cannot reduce the exponent, irrespective of the algorithm producing it. -/
theorem cover_barrier {m h t c : ℕ} (hm : 2 ≤ m) (hh : 0 < h)
    (hlog : 3375*(Nat.log 2 (2*m*h)+1) < 4*h^3)
    (ht : 0 < t) (hsize : 2^t * c.choose t ≤ (4*m*h^2)^t)
    (hc : Cover (2*m*h) t c) : (m^2*h)^5 < 50000000*t^6 := by
  have hn : 2 ≤ m^2*h := by nlinarith [Nat.mul_le_mul_left (m^2) hh]
  refine grid_barrier_five_sixths (r := 4*m*h^2) (k := 2*m*h)
    (Nat.succ_le_of_lt (by positivity)) hn ht (le_of_eq (by ring)) ?_ (hc.count hsize)
  calc
    _ = (3375*(Nat.log 2 (2*m*h)+1)) * (64*m^6*h^6) := by ring
    _ < 4*h^3 * (64*m^6*h^6) := Nat.mul_lt_mul_of_pos_right hlog (by positivity)
    _ = _ := by ring

/-- At the cube scale k³ ≥ n^(3/2), even unrestricted deletion cannot
beat 5/6 with probability bounded away from zero. -/
theorem thinning_barrier {k n t : ℕ} (ht : 1 ≤ t) (hn : 8*t ≤ n)
    (hl : 2*n ≤ k^3) (hk : n^3 ≤ k^6) :
    (successes k n t).card^2 * n^5 ≤
      655360000000000*t^6*((k^3).choose (2*n))^2 := by
  calc
    _ = (successes k n t).card^2 * n^2 * n^3 := by ring
    _ ≤ (successes k n t).card^2 * n^2 * k^6 := Nat.mul_le_mul_left _ hk
    _ = ((successes k n t).card * (n*k^3))^2 := by ring
    _ ≤ (25600000*t^3*(k^3).choose (2*n))^2 :=
      Nat.pow_le_pow_left (thinning_tail ht hn hl) _
    _ = _ := by ring

#print axioms cover_barrier
#print axioms thinning_barrier

end Erdos589.Grid

namespace Erdos589.Grid

variable {k n t j : ℕ}

/-- After i disjoint triples are discarded, the witness loses at most 3i points. -/
noncomputable def layer (k n t i : ℕ) :=
  ((univ : Finset (Word k)).powersetCard (2*n-3*i)).filter fun U =>
    ∃ T ⊆ U, n ≤ T.card + 3*i ∧ ∀ W ∈ escapes k t, ¬ W ⊆ T

lemma layer_step {B : Finset (Finset (Word k))}
    (hB : B ⊆ (univ : Finset (Word k)).powersetCard 3)
    (hcharge : ∀ T : Finset (Word k), (∀ W ∈ escapes k t, ¬ W ⊆ T) →
      2*T.card ≤ n + 2*(Sample.inside B T).card)
    (hj : 12*j ≤ n) :
    (layer k n t j).card*n ≤ (4*B.card)*(layer k n t (j+1)).card := by
  let L := layer k n t j
  let R := layer k n t (j+1)
  have enough (U) (hu : U ∈ L) : n ≤ 4*(Sample.inside B U).card := by
    obtain ⟨T,hT,hc,hno⟩ := (mem_filter.mp hu).2
    have hle : Sample.inside B T ⊆ Sample.inside B U := fun _ he =>
      mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hT⟩
    have := card_le_card hle
    have := hcharge T hno
    omega
  have step (e) (he : e ∈ B) : (L.filter fun U => e ⊆ U).card ≤ R.card := by
    have he3 := (mem_powersetCard.mp (hB he)).2
    apply card_le_card_of_injOn (fun U => U \ e)
    · intro U hu
      obtain ⟨hu',heU⟩ := mem_filter.mp hu
      obtain ⟨hc,T,hT,ht,hno⟩ := mem_filter.mp hu'
      have huj := (mem_powersetCard.mp hc).2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        T \ e,sdiff_subset_sdiff hT Subset.rfl,?_,fun W hw hs => hno W hw (hs.trans sdiff_subset)⟩
      · rw [card_sdiff_of_subset heU]; omega
      · have hsub : T ⊆ T \ e ∪ e := by
          intro a ha
          by_cases h : a ∈ e
          · exact mem_union_right _ h
          exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
        have := (card_le_card hsub).trans (card_union_le _ _)
        omega
    · intro U hu V hv heq
      exact (sdiff_union_of_subset (mem_filter.mp hu).2).symm.trans
        ((congrArg (fun W => W ∪ e) heq).trans (sdiff_union_of_subset (mem_filter.mp hv).2))
  calc
    _ = ∑ _U ∈ L, n := by simp [L]
    _ ≤ ∑ U ∈ L, 4*(Sample.inside B U).card := sum_le_sum enough
    _ = 4 * ∑ e ∈ B, (L.filter fun U => e ⊆ U).card := by
      rw [← mul_sum]
      simp only [Sample.inside, card_filter]
      rw [sum_comm]
    _ ≤ 4 * (B.card * R.card) := by
      apply Nat.mul_le_mul_left
      simpa using sum_le_card_nsmul B _ _ step
    _ = _ := by rw [mul_assoc]

lemma histories {B : Finset (Finset (Word k))}
    (hB : B ⊆ (univ : Finset (Word k)).powersetCard 3)
    (hcharge : ∀ T : Finset (Word k), (∀ W ∈ escapes k t, ¬ W ⊆ T) →
      2*T.card ≤ n + 2*(Sample.inside B T).card)
    (hj : 12*j ≤ n) :
    (successes k n t).card*n^j ≤ (4*B.card)^j * (layer k n t j).card := by
  induction j with
  | zero =>
    simp only [pow_zero,mul_one,one_mul]
    apply card_le_card
    intro U hu
    obtain ⟨hc,T,hT,ht,hno⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨by simpa using hc,T,hT,by omega,hno⟩
  | succ j ih =>
    have h := layer_step hB hcharge (show 12*j ≤ n by omega)
    rw [pow_succ, ← mul_assoc, pow_succ]
    exact (Nat.mul_le_mul_right n (ih (by omega))).trans (by
      rw [mul_assoc, mul_assoc _ (4*B.card)]
      exact Nat.mul_le_mul_left _ h)

/-- A residual set can use the entire grid. Compare consecutive
binomial coefficients with the ambient size held fixed. -/
lemma residual {N l a : ℕ} (hl : 2*l ≤ N) (ha : a ≤ l) :
    N^a * N.choose (l-a) ≤ (2*l)^a * N.choose l := by
  induction a with
  | zero => simp
  | succ a ih =>
    let b := l - (a+1)
    have h : b+1 = l-a := by unfold b; omega
    have hstep : N * N.choose b ≤ 2*l * N.choose (l-a) := by
      calc
        _ ≤ (2*(N-b))*N.choose b := Nat.mul_le_mul_right _ (by unfold b; omega)
        _ = 2*(N.choose b * (N-b)) := by ring
        _ = 2*(N.choose (l-a)*(b+1)) := by rw [← Nat.choose_succ_right_eq,← h]
        _ ≤ 2*(N.choose (l-a)*l) := by gcongr; omega
        _ = _ := by ring
    calc
      _ = N^a * (N * N.choose b) := by rw [pow_succ,mul_assoc]
      _ ≤ N^a * (2*l * N.choose (l-a)) := Nat.mul_le_mul_left _ hstep
      _ = 2*l * (N^a * N.choose (l-a)) := by ring
      _ ≤ 2*l * ((2*l)^a * N.choose l) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ]; ring

/-- The cost of a whole ordered history, without any independence
assumption on successive choices of triples. -/
theorem thinning_power (ht : 1 ≤ t) (hn : 8*t ≤ n) (hl : 4*n ≤ k^3) (hj : 12*j ≤ n) :
    (successes k n t).card * (n*k^3)^j ≤ (409600000*t^3)^j*(k^3).choose (2*n) := by
  have h4 : 0 < 4*t := by omega
  have h2 : 2 ≤ n/(4*t) := (Nat.le_div_iff_mul_le h4).mpr (by omega)
  obtain ⟨p,hp,hle,hpL⟩ := Nat.exists_prime_lt_and_le_two_mul (n/(4*t)) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hpt : 2*p*t ≤ n := by
    calc
      _ ≤ 2*(2*(n/(4*t)))*t := by gcongr
      _ = (4*t)*(n/(4*t)) := by ring
      _ ≤ _ := Nat.mul_div_le _ _
  obtain ⟨B,hB,hsize,hcharge⟩ := charge_family (k := k) (by omega : 2 < p) hpt
  have hcount := histories hB hcharge hj
  have hsub : layer k n t j ⊆ (univ : Finset (Word k)).powersetCard (2*n-3*j) :=
    filter_subset _ _
  have hcard : (layer k n t j).card ≤ (k^3).choose (2*n-3*j) := by
    simpa [Word,card_powersetCard] using card_le_card hsub
  have hnp : n ≤ p*(4*t) := ((Nat.div_lt_iff_lt_mul h4).mp hle).le
  have hq : n*(k/p) ≤ 4*t*k := by
    calc
      _ ≤ p*(4*t)*(k/p) := Nat.mul_le_mul_right _ hnp
      _ = 4*t*(p*(k/p)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hcost : 4*B.card*(4*n)^3 ≤ 409600000*t^3*(k^3)^2 := by
    calc
      _ ≤ 4*(k^3*(25000*(k/p)^3))*(4*n)^3 := by gcongr
      _ = 6400000*k^3*(n*(k/p))^3 := by ring
      _ ≤ 6400000*k^3*(4*t*k)^3 := by gcongr
      _ = _ := by ring
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hl; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((k^3)^2)^j by positivity)
  calc
    _ = (successes k n t).card*n^j * (k^3)^(3*j) := by
      rw [mul_assoc, ← mul_pow, show n*k^3*(k^3)^2 = n*(k^3)^3 by ring, mul_pow, pow_mul (k^3)]
      ring
    _ ≤ ((4*B.card)^j * (k^3).choose (2*n-3*j)) * (k^3)^(3*j) :=
      Nat.mul_le_mul_right _ (hcount.trans (Nat.mul_le_mul_left _ hcard))
    _ = (4*B.card)^j * ((k^3)^(3*j) * (k^3).choose (2*n-3*j)) := by ring
    _ ≤ (4*B.card)^j * ((4*n)^(3*j) * (k^3).choose (2*n)) :=
      by
        have h := residual (N := k^3) (l := 2*n) (a := 3*j) (by omega) (by omega)
        rw [show 2*(2*n) = 4*n by ring] at h
        exact Nat.mul_le_mul_left _ h
    _ = (4*B.card*(4*n)^3)^j * (k^3).choose (2*n) := by
      rw [pow_mul (4*n),mul_pow (4*B.card),mul_assoc]
    _ ≤ (409600000*t^3*(k^3)^2)^j * (k^3).choose (2*n) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcost _)
    _ = _ := by rw [mul_pow (409600000*t^3)]; ring

#print axioms thinning_power

end Erdos589.Grid
