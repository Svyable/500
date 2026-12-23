import Joint
namespace Bridge
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {d : I → G} {n a p : ℕ}

theorem Generated.mul {b : ℕ} (A : Generated n a) (B : Generated n b) :
    Generated n (a*b) := by
  induction B with
  | one => simpa using A
  | step _ h ih => rw [← mul_assoc]; exact .step ih h

omit [Fintype G] [Fintype I] in
private theorem sums (P : Perfect d) {x y u v : G}
    (X : ∃ i, d i = x) (Y : ∃ i, d i = y) (U : ∃ i, d i = u) (V : ∃ i, d i = v)
    (e : x+y = u+v) : x = u ∨ x = v := by
  by_cases h : x = u
  · exact .inl h
  exact .inr ((plane P).unique X U V Y h (by
    rw [show x-u = (x+y)-u-y by abel,e]; abel)).1

/-- A nontrivial involution on a joint restriction of size >3 cannot
have a fixed subgroup of size 1 or 3. -/
private theorem move (P : Perfect d) (S T : ℕ → ℕ → Prop)
    (ok : ∀ m b, S m b → Acts d (m+b) ∧ Acts d b)
    (A : Acts d (a+1))
    (defT : ∀ m b, T m b ↔ S m b ∨ (m=a ∧ b=1))
    (inv : ∀ x ∈ joint G S, (a+1) • ((a+1) • x) = x)
    (big : 3 < Nat.card (joint G S))
    (moved : ∃ z ∈ joint G S, (a+1) • z ≠ z) :
    Nat.card (joint G T) ≠ 1 ∧ Nat.card (joint G T) ≠ 3 := by
  classical
  let K := joint G S
  let L := joint G T
  have F := jointPerfect P S ok
  have E := jointPerfect P T (by
    intro m b h
    rcases (defT m b).mp h with w|⟨rfl,rfl⟩
    · exact ok _ _ w
    refine ⟨A,?_⟩
    unfold Acts
    simp only [one_smul]
    exact ⟨fun _ _ => rfl,fun h => h,fun h => h⟩)
  have fixed (x : G) (hx : x ∈ L) : (a+1) • x = x := by
    rw [add_smul,one_smul,hx a 1 ((defT a 1).mpr (.inr ⟨rfl,rfl⟩)),zero_add]
  have mem (x : G) (hx : x ∈ K) : x + (a+1) • x ∈ L := by
    intro m b w
    rcases (defT m b).mp w with h|⟨hm,rfl⟩
    · rw [smul_add,smul_comm m (a+1),hx m b h,smul_zero,zero_add]
    · subst m
      have e : (a+1) • (x+(a+1) • x) = x+(a+1) • x := by
        rw [smul_add,inv x hx,add_comm]
      rw [add_smul,one_smul,add_eq_right] at e
      exact e
  constructor
  · intro small
    rw [Nat.card_eq_fintype_card] at small big
    have sub := Fintype.card_le_one_iff_subsingleton.mp small.le
    have zero (x : G) (hx : x ∈ K) : (a+1) • x = -x := by
      apply add_eq_zero_iff_eq_neg.mp
      rw [add_comm]
      exact congrArg Subtype.val (Subsingleton.elim (⟨_,mem x hx⟩ : L) 0)
    have c := counts F
    have many : 2 < Fintype.card {i // d i ∈ K} := by
      by_contra! h
      have l := Nat.mul_le_mul_left (Fintype.card {i // d i ∈ K}) h
      change Fintype.card (joint G S) - 1 = _ at c
      dsimp [K] at *
      omega
    obtain ⟨i,j,k,ij,ik,jk⟩ := Fintype.two_lt_card_iff.mp many
    have swap (r : {i // d i ∈ K}) (nr : i ≠ r) : (a+1) • d i.val = d r.val := by
      have ne : d i.val ≠ d r.val := fun h => nr (Subtype.ext (P.inj h))
      exact ((plane P).unique (A.maps ⟨i.val,rfl⟩) (A.maps ⟨r.val,rfl⟩)
        ⟨r.val,rfl⟩ ⟨i.val,rfl⟩ (fun h => ne (A.inj h))
        (by rw [zero _ i.property,zero _ r.property]; abel)).1
    exact jk (Subtype.ext (P.inj ((swap j ij).symm.trans (swap k ik))))
  · intro small
    rw [Nat.card_eq_fintype_card] at small
    obtain ⟨z,hz,nz⟩ := moved
    have ne : z ≠ 0 := by intro e; rw [e,smul_zero] at nz; contradiction
    obtain ⟨⟨i,j⟩,eq,_⟩ := F.diff ⟨z,hz⟩ (fun e => ne (congrArg Subtype.val e))
    have eq' : d i.val - d j.val = z := congrArg Subtype.val eq
    obtain ⟨x,hx,X,mx⟩ : ∃ x ∈ K, (∃ i, d i = x) ∧ (a+1) • x ≠ x := by
      by_cases h : (a+1) • d i.val = d i.val
      · refine ⟨_,j.property,⟨j.val,rfl⟩,fun f => nz ?_⟩
        rw [← eq',smul_sub,h,f]
      exact ⟨_,i.property,⟨i.val,rfl⟩,h⟩
    have c := counts E
    rw [small] at c
    have many : 1 < Fintype.card {i // d i ∈ L} := by
      by_contra! h
      have l := Nat.mul_le_mul h h
      dsimp [L] at *
      omega
    obtain ⟨u,v,uv⟩ := Fintype.one_lt_card_iff.mp many
    have U : ∃ i, d i = d u.val := ⟨_,rfl⟩
    have V : ∃ i, d i = d v.val := ⟨_,rfl⟩
    have diff : d u.val ≠ d v.val := fun h => uv (Subtype.ext (P.inj h))
    have xu : x ≠ d u.val := fun h => mx (h.symm ▸ fixed _ u.property)
    have xv : x ≠ d v.val := fun h => mx (h.symm ▸ fixed _ v.property)
    let r : L := ⟨d u.val,u.property⟩
    let s : L := ⟨d v.val,v.property⟩
    let w : L := ⟨_,mem x hx⟩
    have rs : r ≠ s := fun h => diff (congrArg Subtype.val h)
    have rr : r+r ≠ s+s := fun e =>
      (sums P U U V V (congrArg Subtype.val e)).elim diff diff
    have wr : w ≠ r+r := fun e =>
      (sums P X (A.maps X) U U (congrArg Subtype.val e)).elim xu xu
    have ws : w ≠ s+s := fun e =>
      (sums P X (A.maps X) V V (congrArg Subtype.val e)).elim xv xv
    have wt : w ≠ r+s := fun e =>
      (sums P X (A.maps X) U V (congrArg Subtype.val e)).elim xu xv
    have low : ({w,r+r,r+s,s+s} : Finset L).card = 4 := by
      simp [wr,ws,wt,rr,rs]
    have bound := Finset.card_le_univ ({w,r+r,r+s,s+s} : Finset L)
    rw [low,show Fintype.card L = 3 from small] at bound
    omega

private theorem primeOther {h : ℕ} (hd : h ∣ n*n+n+1) (h1 : h ≠ 1) (h3 : h ≠ 3) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ h := by
  have nine : ¬ 9 ∣ n*n+n+1 := by
    have m : n ≡ n%9 [MOD 9] := (Nat.mod_mod n 9).symm
    have w := ((m.mul m).add m).add (Nat.ModEq.refl 1)
    have cert : (List.range 9).all (fun i => decide (¬ 9 ∣ i*i+i+1)) = true := by decide
    exact fun d => (of_decide_eq_true (List.all_eq_true.mp cert (n%9)
      (List.mem_range.mpr (Nat.mod_lt n (by decide))))) ((w.dvd_iff (dvd_refl _)).mp d)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd h1
  by_cases e : q = 3
  · subst q
    obtain ⟨k,rfl⟩ := dq
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    exact ⟨r,hr,fun eq => nine ((Nat.mul_dvd_mul_left 3 (eq ▸ dr : 3 ∣ k)).trans hd),
      dr.trans (Nat.dvd_mul_left _ _)⟩
  exact ⟨q,hq,e,dq⟩

/-- If a generated scalar a+1 acts as minus one modulo p>3, some
other prime q different from 3 sees it as plus one, and copies ALL
congruences between generated scalars modulo p. No multiplicity bound. -/
theorem reflectionCompanion (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n)
    (hp : p.Prime) (large : 3 < p) (dv : p ∣ n*n+n+1)
    (g : Generated n (a+1)) (minus : p ∣ a+2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ≠ p ∧ q ∣ n*n+n+1 ∧ q ∣ a ∧
      ∀ m b, Matches n p m b → q ∣ m := by
  classical
  obtain ⟨u,Q,act⟩ := commonCenter P size order pos
  let S := Matches n p
  let T := fun m b => S m b ∨ (m=a ∧ b=1)
  have notA : ¬ p ∣ a := fun h =>
    absurd (Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right h).mpr minus)) (by omega)
  have inv (x : G) (hx : x ∈ joint G S) : (a+1) • ((a+1) • x) = x := by
    have e : (a+1)*(a+1) = (a+2)*a+1 := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.two_mul]
      omega
    have w : S ((a+2)*a) 1 := ⟨e ▸ g.mul g,.one,minus.trans (Nat.dvd_mul_right _ _)⟩
    rw [← mul_smul,e,add_smul,hx _ _ w,one_smul,zero_add]
  have pv : p ∣ Fintype.card G := order.symm ▸ dv
  have big := Nat.le_of_dvd Nat.card_pos ((jointSupport (G := G) S p hp).mpr
    ⟨pv,fun _ _ h => h.2.2⟩)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,ex⟩ := exists_prime_addOrderOf_dvd_card p pv
  have hx : x ∈ joint G S := fun _ _ h =>
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (ex.symm ▸ h.2.2)
  have mx : (a+1) • x ≠ x := by
    rw [add_smul,one_smul,ne_eq,add_eq_right,← addOrderOf_dvd_iff_nsmul_eq_zero,ex]
    exact notA
  have small := move Q S T (fun _ _ h => ⟨act _ h.1,act _ h.2.1⟩)
    (act _ g) (fun _ _ => Iff.rfl) inv (large.trans_le big) ⟨x,hx,mx⟩
  have hd := (joint G T).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G),order] at hd
  obtain ⟨q,hq,ne,dq⟩ := primeOther hd small.1 small.2
  have f := ((jointSupport T q hq).mp dq).2
  have qa := f a 1 (.inr ⟨rfl,rfl⟩)
  exact ⟨q,hq,ne,fun e => notA (e ▸ qa),dq.trans hd,qa,fun m b w => f m b (.inl w)⟩

theorem exclude13 (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n)
    (a : 13 ∣ n) (dv : 7 ∣ n*n+n+1) : False := by
  obtain ⟨q,hq,ne,_,v,w,_⟩ := reflectionCompanion P size order pos
    (by decide : Nat.Prime 7) (by decide) dv (a := 12) (Generated.power a 1) (by decide)
  have odd : (n*n+n+1)%2 = 1 := by
    rw [Nat.add_mod,Nat.add_mod (n*n),Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n with j|j <;> rw [j]
  rcases hq.dvd_mul.mp (show q ∣ 2^2 * 3 from w) with h|h
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    omega
  · exact ne ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h)

/-- Both 223 and 293 reduce to -1 modulo 7. Their shared companion
would divide both 222 and 292, whose gcd is 2. -/
theorem exclude223and293 (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (pos : 0 < n)
    (a : 223 ∣ n) (b : 293 ∣ n) (dv : 7 ∣ n*n+n+1) : False := by
  obtain ⟨q,hq,_,_,v,w,copy⟩ := reflectionCompanion P size order pos
    (by decide : Nat.Prime 7) (by decide) dv (a := 222) (Generated.power a 1) (by decide)
  have d70 := copy 70 223 ⟨Generated.power b 1,Generated.power a 1,by decide⟩
  have db := Nat.dvd_gcd w d70
  rw [show Nat.gcd 222 70 = 2 by decide] at db
  have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp
    (show q ∣ 2 from db)
  subst q
  have odd : (n*n+n+1)%2 = 1 := by
    rw [Nat.add_mod,Nat.add_mod (n*n),Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one n with j|j <;> rw [j]
  omega

#print axioms reflectionCompanion
#print axioms exclude13
#print axioms exclude223and293
end Bridge
