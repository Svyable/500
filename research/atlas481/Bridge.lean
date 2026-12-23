import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Abel
import Exclusions

open Finset
namespace Bridge
variable {I G : Type} [Fintype I] [AddCommGroup G] {d : I → G}

/-- Points indexed without repetition. Each nonzero difference occurs exactly once. -/
structure Perfect (d : I → G) : Prop where
  inj : Function.Injective d
  diff : ∀ z : G, z ≠ 0 → ∃! t : I × I, d t.1 - d t.2 = z

/-- A set of the same size meeting every line is a translate of the line.
Through an omitted point, each point of the blocking set determines a line.
Surjectivity then precludes any double hit through that omitted point. -/
theorem blocking (P : Perfect d) [Nontrivial I] (b : I → G)
    (meets : ∀ t, ∃ i j, b i - d j = t) :
    ∃ t, ∀ k, ∃ i, b i = t + d k := by
  obtain ⟨a,c,ne⟩ := exists_pair_ne I
  obtain ⟨r,s,rs⟩ : ∃ r s, b a - b c = d r - d s := by
    by_cases h : b a - b c = 0
    · exact ⟨a,a,by rw [h,sub_self]⟩
    obtain ⟨⟨u,v⟩,h',_⟩ := P.diff _ h
    exact ⟨u,v,h'.symm⟩
  refine ⟨b a - d r, fun k => ?_⟩
  by_contra! miss
  let z := b a - d r + d k
  have uniq (i : I) := P.diff (b i - z) (sub_ne_zero.mpr (miss i))
  let f (i : I) := (uniq i).exists.choose.2
  have hit (i j l : I) (h : b i - d j = z - d l) : f i = l := by
    have h' : d j - d l = b i - z := by rw [show d j - d l = b i - (b i - d j) - d l by abel, h]; abel
    exact congrArg Prod.snd ((uniq i).unique (uniq i).exists.choose_spec
      (show d (j,l).1 - d (j,l).2 = b i - z from h'))
  have sur : Function.Surjective f := by
    intro l
    obtain ⟨i,j,h⟩ := meets (z-d l)
    exact ⟨i,hit i j l h⟩
  apply ne (Finite.injective_iff_surjective.mpr sur
    ((hit a r k (by dsimp [z]; abel)).trans (hit c s k ?_).symm))
  dsimp [z]
  rw [add_sub_cancel_right]
  rw [show b c - d s = b a - (b a - b c) - d s by abel, rs]; abel

end Bridge

open Finset AddMonoidAlgebra
namespace Bridge
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G] {d : I → G}
variable {p : ℕ} [Fact p.Prime]

noncomputable def pt (p : ℕ) (x : G) : AddMonoidAlgebra (ZMod p) G := single x 1

omit [Fintype G] [Fact p.Prime] in
theorem ptprod (x y : G) : pt p x * pt p y = pt p (x+y) := by
  simp [pt]

omit [Fintype G] [Fact p.Prime] [AddCommGroup G] in
theorem coeffPT (f : I → G) (z : G) [DecidableEq G] :
    (∑ i, pt p (f i)).coeff z = ∑ i, if f i = z then (1 : ZMod p) else 0 := by
  simp [coeff_sum,pt,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem equalJ (P : Perfect d) (hp : (Fintype.card I : ZMod p) = 1) :
    (∑ i, pt p (d i)) * (∑ j, pt p (-d j)) = ∑ z : G, pt p z := by
  classical
  simp_rw [Finset.sum_mul,Finset.mul_sum,ptprod,← sub_eq_add_neg]
  rw [← Fintype.sum_prod_type' (fun i j => pt p (d i - d j))]
  ext z
  rw [coeffPT,coeffPT]
  simp only [sum_ite_eq',mem_univ,ite_true]
  by_cases h : z = 0
  · subst z
    rw [Fintype.sum_prod_type]
    simpa [sub_eq_zero,P.inj.eq_iff] using hp
  · obtain ⟨t,ht,u⟩ := P.diff z h
    rw [Finset.sum_eq_single t]
    · simp [ht]
    · intro y _ ne
      exact ite_eq_right (fun e => ne (u y e))
    · simp

omit [Fact p.Prime] in
theorem timesJ (hp : (Fintype.card I : ZMod p) = 1) (d : I → G) :
    (∑ i, pt p (d i)) * (∑ z : G, pt p z) = ∑ z : G, pt p z := by
  classical
  have h (i : I) : pt p (d i) * (∑ z : G, pt p z) = ∑ z : G, pt p z := by
    simp_rw [Finset.mul_sum,ptprod]
    exact Equiv.sum_comp (Equiv.addLeft (d i)) (pt p)
  rw [Finset.sum_mul]
  simp_rw [h]
  ext z
  rw [coeff_sum,Finsupp.finsetSum_apply]
  simp [nsmul_eq_mul,hp]

theorem meets (P : Perfect d) (hp : (Fintype.card I : ZMod p) = 1) (t : G) :
    ∃ i j, p • d i - d j = t := by
  classical
  have : CharP (AddMonoidAlgebra (ZMod p) G) p := by
    refine ⟨fun n => ?_⟩
    let f : ZMod p →+* AddMonoidAlgebra (ZMod p) G := singleZeroRingHom
    rw [← map_natCast f, ← ZMod.natCast_eq_zero_iff]
    have inj : Function.Injective f := by
      intro x y h
      have t := congrArg (fun a : AddMonoidAlgebra (ZMod p) G => a.coeff 0) h
      change (single (0:G) x : AddMonoidAlgebra (ZMod p) G).coeff 0 = (single (0:G) y : AddMonoidAlgebra (ZMod p) G).coeff 0 at t
      simpa using t
    rw [← map_zero f, inj.eq_iff]
  let D := ∑ i, pt p (d i)
  let N := ∑ j, pt p (-d j)
  let J := ∑ z : G, pt p z
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have powJ : ∀ k : ℕ, D^(k+1)*N = J := by
    intro k
    induction k with
    | zero => simpa [D,N,J] using equalJ P hp
    | succ k ih =>
      rw [pow_succ' D (k+1),mul_assoc,ih]
      exact timesJ hp d
  have e : D^p*N = J := by simpa [Nat.sub_add_cancel pos] using powJ (p-1)
  dsimp [D,N,J] at e
  rw [sum_pow_char] at e
  have powers (x : G) : (pt p x)^p = pt p (p • x) := by simp [pt]
  simp_rw [powers,Finset.sum_mul,Finset.mul_sum,ptprod,← sub_eq_add_neg] at e
  by_contra! no
  have he := congrArg (fun a : AddMonoidAlgebra (ZMod p) G => a.coeff t) e
  simp [pt,coeff_sum,Finsupp.finsetSum_apply,Finsupp.single_apply,no] at he
end Bridge
namespace Bridge
open Finset
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {d : I → G} {n : ℕ}

theorem cancelSize (v : Fintype.card G = n*n+n+1) {x : G}
    (h : (n+1) • x = 0) : x = 0 := by
  have t : Fintype.card G • x = 0 := card_nsmul_eq_zero
  rwa [v,show n*n+n+1 = n*(n+1)+1 by rw [Nat.mul_add,Nat.mul_one],
    add_smul,mul_smul,h,smul_zero,zero_add,one_smul] at t

theorem injDiv (v : Fintype.card G = n*n+n+1) {q : ℕ} (hq : q ∣ n) :
    Function.Injective (fun x : G => q • x) := by
  intro x y h
  have e : q • (x-y) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr h
  have e' : n • (x-y) = 0 := by
    obtain ⟨k,rfl⟩ := hq
    rw [Nat.mul_comm,mul_smul,e,smul_zero]
  have t : Fintype.card G • (x-y) = 0 := card_nsmul_eq_zero
  rw [v,add_smul,add_smul,mul_smul,e',smul_zero,zero_add,zero_add,one_smul] at t
  exact sub_eq_zero.mp t

theorem primeAction (P : Perfect d) (c : Fintype.card I = n+1)
    (v : Fintype.card G = n*n+n+1) (hn : 0 < n)
    (center : ∑ i, d i = 0) {p : ℕ} (hp : p.Prime) (div : p ∣ n) :
    Planar.Action (fun x => ∃ i, d i = x) (fun x => p • x) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have modp : (Fintype.card I : ZMod p) = 1 := by
    rw [c,Nat.cast_add,Nat.cast_one,(ZMod.natCast_eq_zero_iff n p).mpr div,zero_add]
  obtain ⟨t,h⟩ := blocking P (fun i => p • d i) (meets P modp)
  choose f hf using h
  have inj : Function.Injective f := by
    intro a b eq
    exact P.inj (add_left_cancel ((hf a).symm.trans ((congrArg (fun i => p • d i) eq).trans (hf b))))
  let e := Equiv.ofBijective f (show Function.Bijective f from
    ⟨inj,Finite.injective_iff_surjective.mp inj⟩)
  have eq := e.sum_comp (fun i => p • d i)
  change ∑ i, p • d (f i) = ∑ i, p • d i at eq
  simp_rw [hf] at eq
  rw [sum_add_distrib, sum_const,card_univ,c,sum_nsmul,center,add_zero,smul_zero] at eq
  have z := cancelSize v eq
  refine ⟨fun x y => smul_sub p x y,?_,fun h => injDiv v div h⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := (Finite.injective_iff_surjective.mp inj) i
  exact ⟨j,by rw [hf,z,zero_add]⟩

theorem first (P : Perfect d) (c : Fintype.card I = n+1)
    (v : Fintype.card G = n*n+n+1) (hn : 0 < n)
    (center : ∑ i, d i = 0) (q : ℕ) (div : q ∣ n) :
    Planar.Action (fun x => ∃ i, d i = x) (fun x => q • x) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases e : q = 1
    · subst q
      simp only [one_smul]
      exact ⟨fun _ _ => rfl,fun h => h,fun h => h⟩
    obtain ⟨p,hp,pq⟩ := Nat.exists_prime_and_dvd e
    have A := primeAction P c v hn center hp (pq.trans div)
    have B := ih (q/p) (Nat.div_lt_self (Nat.pos_of_dvd_of_pos div hn) hp.one_lt)
      ((Nat.div_dvd_of_dvd pq).trans div)
    refine ⟨fun x y => smul_sub q x y,?_,fun h => injDiv v div h⟩
    intro x hx
    have h := A.maps (B.maps hx)
    simpa only [← mul_smul,Nat.mul_div_cancel' pq] using h

theorem scalars (P : Perfect d) (c : Fintype.card I = n+1)
    (v : Fintype.card G = n*n+n+1) (hn : 0 < n)
    (center : ∑ i, d i = 0) : Nonempty (Planar.Scalars (fun x => ∃ i, d i = x) n) := by
  refine ⟨⟨fun q x => q • x,funext fun x => one_smul ℕ x,
    fun i j x => mul_smul i j x,fun i j x => by rw [add_smul,add_sub_cancel_right],
    ?_,first P c v hn center⟩⟩
  intro m kill r dv big
  obtain ⟨p,hp,pr⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G := G) p (v ▸ pr.trans dv)
  exact ⟨p,hp.one_lt,pr,hx ▸ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kill x))⟩
end Bridge

namespace Bridge
open Finset
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {d : I → G} {n : ℕ}

omit [Fintype G] [Fintype I] in
theorem plane (P : Perfect d) : Planar.Plane (fun x => ∃ i, d i = x) where
  zero := sub_zero
  eq _ _ := sub_eq_zero
  exchange a b c e := by
    constructor
    · intro h
      rw [show a-c = (a-b)+b-c by abel,h]; abel
    · intro h
      rw [show a-b = (a-c)+c-b by abel,h]; abel
  medial _ _ _ _ := by abel
  full z nz := by
    obtain ⟨⟨i,j⟩,h,_⟩ := P.diff z nz
    exact ⟨d i,d j,⟨i,rfl⟩,⟨j,rfl⟩,h⟩
  unique := by
    rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨e,rfl⟩ ne h
    have eq : (a,b) = (c,e) := (P.diff (d a-d b) (sub_ne_zero.mpr ne)).unique rfl h.symm
    cases eq
    exact ⟨rfl,rfl⟩

omit [Fintype G] in
theorem large (P : Perfect d) (c : Fintype.card I = n+1) (hn : 5 ≤ n) :
    ¬ Planar.Small (fun x => ∃ i, d i = x) := by
  classical
  rintro ⟨a,b,u,v,w,h⟩
  let s : Finset G := {a,b,u,v,w}
  have sub : univ.image d ⊆ s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simpa [s] using h (d i) ⟨i,rfl⟩
  have upper := card_le_card sub
  rw [card_image_of_injective _ P.inj,card_univ] at upper
  have cap : s.card ≤ 5 := by
    have ha := card_insert_le a ({b,u,v,w} : Finset G)
    have hb := card_insert_le b ({u,v,w} : Finset G)
    have hu := card_insert_le u ({v,w} : Finset G)
    have hv := card_insert_le v ({w} : Finset G)
    rw [card_singleton] at hv
    unfold s
    omega
  omega

theorem centerExists (P : Perfect d) (c : Fintype.card I = n+1)
    (v : Fintype.card G = n*n+n+1) :
    ∃ t : G, Perfect (fun i => d i + t) ∧ ∑ i, (d i + t) = 0 := by
  let x := ∑ i, d i
  refine ⟨n • x,⟨fun _ _ h => P.inj (add_right_cancel h),fun z nz => ?_⟩,?_⟩
  · simpa only [add_sub_add_right_eq_sub] using P.diff z nz
  · rw [sum_add_distrib,sum_const,card_univ,c,← mul_smul,add_comm,
      show ∑ i, d i = x by rfl]
    have t : Fintype.card G • x = 0 := card_nsmul_eq_zero
    rw [v,show n*n+n+1 = (n+1)*n+1 by rw [Nat.add_mul,Nat.one_mul],add_smul,one_smul] at t
    exact t

/-- Both classical inputs are derived from the actual finite abelian group. -/
theorem exclude (P : Perfect d) (c : Fintype.card I = n+1)
    (v : Fintype.card G = n*n+n+1) (hn : 5 ≤ n) :
    ¬ 382 ∣ n ∧ ¬ 2062 ∣ n := by
  obtain ⟨t,Q,z⟩ := centerExists P c v
  obtain ⟨S⟩ := scalars Q c v (by omega) z
  exact ⟨Planar.no382 (plane Q) (large Q c hn) S (by omega),
    Planar.no2062 (plane Q) (large Q c hn) S (by omega)⟩
#print axioms first
#print axioms exclude
end Bridge

namespace Bridge
/-- No assumptions about multipliers, Cauchy witnesses, or the structure of G. -/
theorem abelianExclusions {G : Type} [AddCommGroup G] [Fintype G]
    {n : ℕ} (hn : 2 ≤ n) (order : Fintype.card G = n*n+n+1)
    (D : Finset G) (size : D.card = n+1)
    (unique : ∀ z : G, z ≠ 0 → ∃! t : G × G, t.1 ∈ D ∧ t.2 ∈ D ∧ t.1 - t.2 = z) :
    ¬ 382 ∣ n ∧ ¬ 2062 ∣ n := by
  by_cases big : 5 ≤ n
  · apply exclude (d := fun i : D => (i:G)) _ (by simpa using size) order big
    refine ⟨fun _ _ h => Subtype.ext h,fun z nz => ?_⟩
    obtain ⟨⟨a,b⟩,⟨ha,hb,h⟩,u⟩ := unique z nz
    refine ⟨(⟨a,ha⟩,⟨b,hb⟩), h, ?_⟩
    rintro ⟨x,y⟩ eq
    have e := u (x,y) ⟨x.property,y.property,eq⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  · omega
#print axioms abelianExclusions
end Bridge
