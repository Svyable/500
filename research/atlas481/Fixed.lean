import Bridge
import Mathlib.GroupTheory.Coset.Card
namespace Bridge
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {d : I → G}

theorem counts (P : Perfect d) :
    Fintype.card G - 1 = Fintype.card I * Fintype.card I - Fintype.card I := by
  classical
  let U := {t : I × I // t.1 ≠ t.2}
  let V := {x : G // x ≠ 0}
  let f : U → V := fun t => ⟨d t.val.1 - d t.val.2,
    sub_ne_zero.mpr (fun e => t.property (P.inj e))⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact (P.diff (f x) (f x).property).unique rfl
        (congrArg Subtype.val h.symm)
    · intro x
      obtain ⟨t,h,_⟩ := P.diff x x.property
      exact ⟨⟨t,fun he => x.property (h.symm.trans (sub_eq_zero.mpr (congrArg d he)))⟩,
        Subtype.ext h⟩
  let diag : I ≃ {t : I × I // t.1 = t.2} :=
    ⟨fun i => ⟨(i,i),rfl⟩,fun t => t.val.1,fun i => rfl,
      fun t => Subtype.ext (Prod.ext rfl t.property)⟩
  have eq := (Fintype.card_congr (Equiv.ofBijective f bij)).symm
  dsimp [U,V,Ne] at eq
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    Fintype.card_subtype_compl,Fintype.card_prod,← Fintype.card_congr diag] at eq
  exact eq

def kernelM (G : Type) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {x | m • x = 0}
  zero_mem' := smul_zero m
  add_mem' := by
    intro a b ha hb
    change m • (a+b) = 0
    rw [smul_add,show m • a = 0 from ha,show m • b = 0 from hb,add_zero]
  neg_mem' := by
    intro a ha
    change m • (-a) = 0
    rw [smul_neg,show m • a = 0 from ha,neg_zero]

omit [Fintype I] [Fintype G] in
theorem restricted (P : Perfect d) {m : ℕ}
    (A : Planar.Action (fun x => ∃ i, d i = x) (fun x => (m+1) • x)) :
    Perfect (fun i : {j // d j ∈ kernelM G m} =>
      (⟨d i.val,i.property⟩ : kernelM G m)) := by
  have fixed (i : I) : d i ∈ kernelM G m ↔ (m+1) • d i = d i := by
    change m • d i = 0 ↔ _
    rw [add_smul,one_smul,add_eq_right]
  refine ⟨fun a b e => Subtype.ext (P.inj (congrArg Subtype.val e)),?_⟩
  intro z nz
  have nz' : (z:G) ≠ 0 := fun h => nz (Subtype.ext h)
  obtain ⟨⟨a,b⟩,h,u⟩ := P.diff _ nz'
  change d a - d b = (z:G) at h
  obtain ⟨r,hr⟩ := A.maps (x := d a) ⟨a,rfl⟩
  obtain ⟨s,hs⟩ := A.maps (x := d b) ⟨b,rfl⟩
  have eq : (r,s) = (a,b) := u (r,s) (by
    change d r - d s = _
    rw [hr,hs,← smul_sub,h,add_smul,one_smul,show m • (z:G) = 0 from z.property,zero_add])
  cases eq
  refine ⟨(⟨_,(fixed _).mpr hr.symm⟩,⟨_,(fixed _).mpr hs.symm⟩),Subtype.ext h,?_⟩
  rintro ⟨x,y⟩ e
  have w := u (x.val,y.val) (congrArg Subtype.val e)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst w)) (Subtype.ext (congrArg Prod.snd w))

theorem dividesKernel {p m : ℕ} [Fact p.Prime] (d : p ∣ Fintype.card G)
    (hm : p ∣ m) : p ∣ Nat.card (kernelM G m) := by
  classical
  obtain ⟨x,h⟩ := exists_prime_addOrderOf_dvd_card p d
  let y : kernelM G m := ⟨x,addOrderOf_dvd_iff_nsmul_eq_zero.mp (h.symm ▸ hm)⟩
  rw [Nat.card_eq_fintype_card,← h]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (show Fintype.card (kernelM G m) • (y:G) = 0 from
      congrArg Subtype.val (card_nsmul_eq_zero (x := y)))

theorem kernelDivides {p m : ℕ} [Fact p.Prime] (d : p ∣ Nat.card (kernelM G m)) :
    p ∣ m := by
  classical
  rw [Nat.card_eq_fintype_card] at d
  obtain ⟨x,h⟩ := exists_prime_addOrderOf_dvd_card p d
  rw [← h]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Subtype.ext x.property)

end Bridge

namespace Bridge
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private theorem arithmetic (t h : ℕ) (cap : t ≤ 719) (pos : 0 < h)
    (eq : h - 1 = t*t-t) (dv : h ∣ 516243) (a : 3 ∣ h) (b : 31 ∣ h) (c : ¬ 7 ∣ h) : False := by
  have test : (List.range 720).all (fun i => decide
      (let m := i*i-i+1; m ∣ 516243 → 3 ∣ m → 31 ∣ m → 7 ∣ m)) = true := by decide
  have e : h = t*t-t+1 := by omega
  subst h
  exact c (of_decide_eq_true (List.all_eq_true.mp test t (List.mem_range.mpr (by omega))) dv a b)

/-- All products of divisors of the order, including the empty product. -/
inductive Generated (n : ℕ) : ℕ → Prop
| one : Generated n 1
| step {a b} : Generated n a → b ∣ n → Generated n (a*b)

theorem Generated.power {a n : ℕ} (h : a ∣ n) (k : ℕ) : Generated n (a^k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ k ih => rw [pow_succ]; exact .step ih h

/-- Necessary arithmetic condition for every forced multiplier at the same order.
The witnessing h is the actual size of the kernel of scalar multiplication by m. -/
theorem fixedSpectrum {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {d : I → G} {n m : ℕ} (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n) (gen : Generated n (m+1)) :
    ∃ t h : ℕ, t ≤ n+1 ∧ 0 < h ∧ h - 1 = t*t-t ∧ h ∣ n*n+n+1 ∧
      h = Nat.card (kernelM G m) ∧
      ∀ p : ℕ, p.Prime → (p ∣ h ↔ p ∣ n*n+n+1 ∧ p ∣ m) := by
  classical
  obtain ⟨u,Q,z⟩ := centerExists P size order
  have act : ∀ a, Generated n a →
      Planar.Action (fun x => ∃ i, d i + u = x) (fun x => a • x) := by
    intro a ha
    induction ha with
    | one =>
      simp only [one_smul]
      exact ⟨fun _ _ => rfl,fun a => a,fun a => a⟩
    | step _ hb ih =>
      have B := first Q size order pos z _ hb
      simp only [mul_smul]
      exact ⟨fun x y => by rw [smul_sub,smul_sub],
        fun a => ih.maps (B.maps a), fun a => B.inj (ih.inj a)⟩
  have dv := (kernelM G m).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G), order] at dv
  have eq := counts (restricted Q (act _ gen))
  rw [← Nat.card_eq_fintype_card (α := ↥(kernelM G m))] at eq
  refine ⟨_,_,(Fintype.card_subtype_le _).trans size.le,Nat.card_pos,eq,dv,rfl,?_⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h => ⟨h.trans dv,kernelDivides h⟩,fun h =>
    dividesKernel (order ▸ h.1) h.2⟩

theorem no718 {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {d : I → G} (P : Perfect d) (size : Fintype.card I = 719)
    (order : Fintype.card G = 516243) : False := by
  obtain ⟨t,h,cap,pos,eq,dv,_,f⟩ := fixedSpectrum (n := 718) (m := 1023)
    P size order (by decide) (Generated.power (a := 2) (by decide) 10)
  exact arithmetic t h cap pos eq dv
    ((f 3 (by decide)).mpr (by decide))
    ((f 31 (by decide)).mpr (by decide))
    (fun g => (by decide : ¬ 7 ∣ 1023) ((f 7 (by decide)).mp g).2)

#print axioms counts
#print axioms restricted
#print axioms fixedSpectrum
#print axioms no718
end Bridge
