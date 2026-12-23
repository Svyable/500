import Fixed

namespace Bridge
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {d : I → G} {n : ℕ}

/-- S m b requests equality of the actions of m+b and b. For ordinary
fixed points put b=1. There is no finiteness restriction on S. -/
def joint (G : Type) [AddCommGroup G] (S : ℕ → ℕ → Prop) : AddSubgroup G where
  carrier := {x | ∀ m b, S m b → m • x = 0}
  zero_mem' m _ _ := smul_zero m
  add_mem' := by
    intro x y hx hy m b h
    rw [smul_add,hx m b h,hy m b h,zero_add]
  neg_mem' := by
    intro x hx m b h
    rw [smul_neg,hx m b h,neg_zero]

def Acts (d : I → G) (a : ℕ) :=
  Planar.Action (fun x => ∃ i, d i = x) (fun x => a • x)

omit [Fintype G] [Fintype I] in
theorem jointPerfect (P : Perfect d) (S : ℕ → ℕ → Prop)
    (ok : ∀ m b, S m b → Acts d (m+b) ∧ Acts d b) :
    Perfect (fun i : {j // d j ∈ joint G S} =>
      (⟨d i.val,i.property⟩ : joint G S)) := by
  refine ⟨fun a b e => Subtype.ext (P.inj (congrArg Subtype.val e)),?_⟩
  intro z nz
  have nz' : (z:G) ≠ 0 := fun h => nz (Subtype.ext h)
  obtain ⟨⟨a,c⟩,h,u⟩ := P.diff _ nz'
  change d a - d c = (z:G) at h
  have both (m b : ℕ) (w : S m b) : m • d a = 0 ∧ m • d c = 0 := by
    obtain ⟨A,B⟩ := ok m b w
    obtain ⟨r,hr⟩ := A.maps (x := d a) ⟨a,rfl⟩
    obtain ⟨s,hs⟩ := A.maps (x := d c) ⟨c,rfl⟩
    obtain ⟨t,ht⟩ := B.maps (x := d a) ⟨a,rfl⟩
    obtain ⟨l,hl⟩ := B.maps (x := d c) ⟨c,rfl⟩
    have eq : (m+b) • (z:G) = b • (z:G) := by rw [add_smul,z.property m b w,zero_add]
    have zero : b • (z:G) ≠ 0 := fun hz => nz' (B.inj (hz.trans (smul_zero b).symm))
    have e : (r,s) = (t,l) := (P.diff _ zero).unique
      (by change d r - d s = _; rw [hr,hs,← smul_sub,h,eq])
      (by change d t - d l = _; rw [ht,hl,← smul_sub,h])
    cases e
    have ea := hr.symm.trans ht
    rw [add_smul,add_eq_right] at ea
    have ec := hs.symm.trans hl
    rw [add_smul,add_eq_right] at ec
    exact ⟨ea,ec⟩
  refine ⟨(⟨a,fun m b w => (both m b w).1⟩,⟨c,fun m b w => (both m b w).2⟩),
    Subtype.ext h,?_⟩
  rintro ⟨x,y⟩ e
  have w := u (x.val,y.val) (congrArg Subtype.val e)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst w)) (Subtype.ext (congrArg Prod.snd w))

theorem jointSupport (S : ℕ → ℕ → Prop) (p : ℕ) (hp : p.Prime) :
    p ∣ Nat.card (joint G S) ↔ p ∣ Fintype.card G ∧ ∀ m b, S m b → p ∣ m := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro h
    have dv := (joint G S).card_addSubgroup_dvd_card
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at dv
    refine ⟨h.trans dv,?_⟩
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p h
    intro m b w
    rw [← hx]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (Subtype.ext (x.property m b w))
  · rintro ⟨hv,hm⟩
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card p hv
    let y : joint G S := ⟨x,fun m b w =>
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (hx.symm ▸ hm m b w)⟩
    rw [← hx]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show Fintype.card (joint G S) • (y:G) = 0 from
        congrArg Subtype.val (card_nsmul_eq_zero (x := y)))

theorem commonCenter (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n) :
    ∃ u : G, Perfect (fun i => d i + u) ∧
      ∀ a, Generated n a → Acts (fun i => d i + u) a := by
  obtain ⟨u,Q,z⟩ := centerExists P size order
  have act : ∀ a, Generated n a → Acts (fun i => d i + u) a := by
    intro a ha
    induction ha with
    | one =>
      unfold Acts
      simp only [one_smul]
      exact ⟨fun _ _ => rfl,fun a => a,fun a => a⟩
    | step _ hb ih =>
      have B := first Q size order pos z _ hb
      unfold Acts
      simp only [mul_smul]
      exact ⟨fun x y => by rw [smul_sub,smul_sub],
        fun a => ih.maps (B.maps a), fun a => B.inj (ih.inj a)⟩
  exact ⟨u,Q,act⟩

/-- A single translation works simultaneously for every family of
equalities, and for every intersection of those families. -/
theorem simultaneous (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n) :
    ∃ u : G, ∀ S : ℕ → ℕ → Prop,
      (∀ m b, S m b → Generated n (m+b) ∧ Generated n b) →
      Perfect (fun i : {j // d j + u ∈ joint G S} =>
        (⟨d i.val + u,i.property⟩ : joint G S)) := by
  obtain ⟨u,Q,act⟩ := commonCenter P size order pos
  exact ⟨u,fun S h => jointPerfect Q S (fun m b w =>
    ⟨act _ (h m b w).1, act _ (h m b w).2⟩)⟩

def Matches (n p m b : ℕ) : Prop :=
  Generated n (m+b) ∧ Generated n b ∧ p ∣ m

/-- If p occurs once in the group order and cannot itself be a plane
size, there is ONE other prime q that copies every congruence mod p
between generated scalars, including congruences from unrelated words. -/
theorem companion (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n)
    {p : ℕ} (hp : p.Prime) (dv : p ∣ n*n+n+1) (once : ¬ p*p ∣ n*n+n+1)
    (bad : ∀ t : ℕ, p-1 ≠ t*t-t) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ n*n+n+1 ∧
      ∀ m b, Matches n p m b → q ∣ m := by
  classical
  obtain ⟨u,U⟩ := simultaneous P size order pos
  let S := Matches n p
  have L := counts (U S (fun _ _ h => ⟨h.1,h.2.1⟩))
  rw [← Nat.card_eq_fintype_card (α := ↥(joint G S))] at L
  have hd := (joint G S).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G),order] at hd
  have sub := (jointSupport (G := G) S p hp).mpr
    ⟨order.symm ▸ dv, fun _ _ h => h.2.2⟩
  obtain ⟨k,hk⟩ := sub
  have ne : k ≠ 1 := by
    intro e
    rw [hk,e,mul_one] at L
    exact bad _ L
  obtain ⟨q,hq,h⟩ := Nat.exists_prime_and_dvd ne
  have qd : q ∣ Nat.card (joint G S) := hk.symm ▸ (h.trans (Nat.dvd_mul_left k p))
  refine ⟨q,hq,?_,qd.trans hd,((jointSupport S q hq).mp qd).2⟩
  intro e
  subst q
  rw [hk] at hd
  exact once ((Nat.mul_dvd_mul_left p h).trans hd)

private theorem bad19 (t : ℕ) : 19-1 ≠ t*t-t := by
  intro e
  by_cases h : t ≤ 4
  · have l := Nat.mul_le_mul h h
    omega
  have l := Nat.mul_le_mul_left t (show 5 ≤ t by omega)
  omega

/-- Arbitrary generated scalars, with no assumption of cyclicity. -/
theorem isolate19 (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n)
    (dv : 19 ∣ n*n+n+1) (once : ¬ 361 ∣ n*n+n+1)
    {a b c e : ℕ} (A : Matches n 19 a b) (C : Matches n 19 c e)
    (g : Nat.gcd a c = 38) : False := by
  obtain ⟨q,hq,ne,v,all⟩ := companion P size order pos (by decide : Nat.Prime 19)
    dv once bad19
  have w := Nat.dvd_gcd (all _ _ A) (all _ _ C)
  rw [g] at w
  rcases hq.dvd_mul.mp (show q ∣ 2*19 from w) with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp h
    subst q
    have odd : (n*n+n+1)%2 = 1 := by
      rw [Nat.add_mod,Nat.add_mod (n*n),Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one n with j|j <;> rw [j]
    omega
  · exact ne ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp h)

theorem excludePair (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n)
    (a : 229 ∣ n) (b : 2927 ∣ n)
    (dv : 19 ∣ n*n+n+1) (once : ¬ 361 ∣ n*n+n+1) : False := by
  exact isolate19 P size order pos dv once (a := 228) (b := 1) (c := 2926) (e := 1)
    ⟨Generated.power a 1,.one,by decide⟩ ⟨Generated.power b 1,.one,by decide⟩ (by decide)

theorem progression (k : ℕ) (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1)
    (form : n = 229*2927*(83 + 361*k)) : False := by
  subst n
  have e : 229*2927*(83 + 361*k) ≡ 55633489 [MOD 361] := by
    exact (Nat.ModEq.refl (229*2927)).mul
      (show 83 + 361*k ≡ 83 [MOD 361] by
        unfold Nat.ModEq
        rw [Nat.add_mul_mod_self_left])
  have w := ((e.mul e).add e).add (Nat.ModEq.refl 1)
  apply excludePair P size order (by omega)
    ((by decide : 229 ∣ 229*2927).trans (Nat.dvd_mul_right _ _))
    ((by decide : 2927 ∣ 229*2927).trans (Nat.dvd_mul_right _ _))
  · exact (w.dvd_iff (by decide : 19 ∣ 361)).mpr (by decide)
  · exact fun h => (by decide : ¬ 361 ∣ 55633489*55633489+55633489+1)
      ((w.dvd_iff (dvd_refl _)).mp h)

#print axioms jointPerfect
#print axioms jointSupport
#print axioms simultaneous
#print axioms companion
#print axioms isolate19
#print axioms excludePair
#print axioms progression
end Bridge
