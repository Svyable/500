module
public import PrimeBunch

@[expose] public section

open scoped BigOperators
open Function Finset Erdos460 GreedyBundleConservation

namespace GreedyUnboundedOwner

def product (P : Finset ℕ) : ℕ := ∏ p∈P,p
def cofactor (P : Finset ℕ) (p : ℕ) : ℕ := ∏ r∈P.erase p,r

theorem product_eq_mul_cofactor (P : Finset ℕ) {p : ℕ} (hp : p∈P) :
    product P=p*cofactor P p := by
  unfold product cofactor
  exact (Finset.mul_prod_erase _ _ hp).symm

private theorem near_prime (P : Finset ℕ) {b p : ℕ}
    (hP : P⊆primeShell b) (hp : p∈P) : p.Prime ∧ b<p ∧ p≤2*b := by
  have h := Finset.mem_filter.mp (hP hp)
  exact ⟨h.2,(Finset.mem_Ioc.mp h.1).1,(Finset.mem_Ioc.mp h.1).2⟩

private theorem product_pos {P : Finset ℕ} {b : ℕ} (hP : P⊆primeShell b) :
    0<product P := by
  unfold product
  exact Finset.prod_pos (fun p hp => (near_prime P hP hp).1.pos)

private theorem cofactor_pos {P : Finset ℕ} {b p : ℕ} (hP : P⊆primeShell b) :
    0<cofactor P p := by
  unfold cofactor
  exact Finset.prod_pos (fun r hr => (near_prime P hP (Finset.mem_erase.mp hr).2).1.pos)

private theorem prime_cast_ne_zero {P : Finset ℕ} {b p q : ℕ}
    (hP : P⊆primeShell b) (hp : p∈P) (hq : q.Prime) (hqb : q≤b) :
    (p:ZMod q) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff p q).mp hz
  have hp' := near_prime P hP hp
  have hqp := (hp'.1.dvd_iff_eq hq.ne_one).mp hd
  omega

private theorem cofactor_cast_ne_zero {P : Finset ℕ} {b p q : ℕ}
    (hP : P⊆primeShell b) (hq : q.Prime) (hqb : q≤b) :
    (cofactor P p : ZMod q) ≠ 0 := by
  let : Fact q.Prime := ⟨hq⟩
  unfold cofactor
  push_cast
  exact Finset.prod_ne_zero_iff.mpr fun r hr =>
    prime_cast_ne_zero hP (Finset.mem_erase.mp hr).2 hq hqb

/-- A local residue exists. Small primes see only one coefficient since the
label primes are congruent modulo Nat.factorial (k+1); large primes have enough classes. -/
theorem local_multiplier {b k q : ℕ} {P : Finset ℕ}
    (hb : k+1≤b) (hb2 : 2≤b) (hcard : P.card=k) (hP : P⊆primeShell b)
    (hne : P.Nonempty)
    (hcong : ∀ p∈P, ∀ r∈P, p ≡ r [MOD Nat.factorial (k+1)])
    (hq : q.Prime) :
    ∃ a : ℕ, ¬ q∣a ∧ ∀ p∈P, ¬ (cofactor P p*a ≡ 2 [MOD q]) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let c : ℕ → ZMod q := fun p => cofactor P p
  let F := insert (0:ZMod q) (P.image fun p => (2:ZMod q)/c p)
  have hsame (hqk : q≤k+1) (p : ℕ) (hp : p∈P) (r : ℕ) (hr : r∈P) :
      c p=c r := by
    have hpr : (p:ZMod q)=(r:ZMod q) :=
      (ZMod.natCast_eq_natCast_iff p r q).mpr
        (Nat.ModEq.of_dvd (Nat.dvd_factorial hq.pos hqk) (hcong p hp r hr))
    have h1 := congrArg (fun x : ℕ => (x:ZMod q)) (product_eq_mul_cofactor P hp)
    have h2 := congrArg (fun x : ℕ => (x:ZMod q)) (product_eq_mul_cofactor P hr)
    push_cast at h1 h2
    change (product P:ZMod q)=(p:ZMod q)*c p at h1
    change (product P:ZMod q)=(r:ZMod q)*c r at h2
    apply mul_left_cancel₀ (prime_cast_ne_zero hP hp hq (hqk.trans hb))
    rw [← h1,h2,hpr]
  have hF : F.card<q := by
    by_cases h2 : q=2
    · subst q
      have hsub : F⊆({0}:Finset (ZMod 2)) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp
        · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
          have hz : (2:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl _)
          simp [hz]
      exact (Finset.card_le_card hsub).trans_lt (by simp)
    · by_cases hqk : q≤k+1
      · obtain ⟨r,hr⟩ := hne
        have hsub : F⊆({0, (2:ZMod q)/c r} : Finset (ZMod q)) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with h | hx
          · rw [h]
            exact Finset.mem_insert_self ..
          · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
            rw [hsame hqk p hp r hr]
            simp
        have hle := Finset.card_le_card hsub
        have hc : ({0,(2:ZMod q)/c r}:Finset (ZMod q)).card≤2 := by
          exact (Finset.card_insert_le _ _).trans (by simp)
        exact (hle.trans hc).trans_lt (by have := hq.two_le; omega)
      · have hi : (P.image fun p => (2:ZMod q)/c p).card≤P.card := Finset.card_image_le
        have hcardF := Finset.card_insert_le (0:ZMod q) (P.image fun p => (2:ZMod q)/c p)
        change F.card ≤ _ at hcardF
        omega
  obtain ⟨s,hs⟩ : ∃ s : ZMod q, s∉F := by
    by_contra! h
    have hsub : (Finset.univ : Finset (ZMod q))⊆F := fun x _ => h x
    have hh := Finset.card_le_card hsub
    rw [Finset.card_univ,ZMod.card] at hh
    omega
  have hs0 : s≠0 := by
    intro he
    apply hs
    rw [he]
    exact Finset.mem_insert_self _ _
  refine ⟨s.val, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact hs0
  · intro p hp he
    have hh := (ZMod.natCast_eq_natCast_iff _ _ q).mpr he
    push_cast at hh
    rw [ZMod.natCast_zmod_val] at hh
    change c p*s=2 at hh
    have hc : c p≠0 := by
      intro hz
      by_cases h2 : q=2
      · exact cofactor_cast_ne_zero hP hq (by omega) hz
      · rw [hz,zero_mul] at hh
        have hd : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp hh.symm
        have hh' := Nat.le_of_dvd (by decide : 0<2) hd
        have hq2 := hq.two_le
        omega
    have hbad : s=(2:ZMod q)/c p := (eq_div_iff hc).2 (by rwa [mul_comm])
    exact hs (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,hbad.symm⟩))

/-- Simultaneous CRT residue lift, with all prime factors up to 5b excluded
from t and from every positive cofactor-times-t minus two. -/
theorem simultaneous_multiplier {b k : ℕ} {P : Finset ℕ}
    (hb : k+1≤b) (hb2 : 2≤b) (hcard : P.card=k) (hP : P⊆primeShell b)
    (hne : P.Nonempty)
    (hcong : ∀ p∈P, ∀ r∈P, p ≡ r [MOD Nat.factorial (k+1)]) :
    ∃ t>5*b, (∀ q : ℕ, q.Prime → q≤5*b → ¬q∣t) ∧
      ∀ p∈P, ∀ q : ℕ, q.Prime → q≤5*b → ¬q∣(cofactor P p*t-2) := by
  classical
  let Q := (range (5*b+1)).filter Nat.Prime
  have hq (q : ℕ) (hq : q∈Q) : q.Prime := (Finset.mem_filter.mp hq).2
  have hloc (q : ℕ) (hq' : q∈Q) :=
    local_multiplier hb hb2 hcard hP hne hcong (hq q hq')
  let a (q : ℕ) := if h : q∈Q then Classical.choose (hloc q h) else 0
  have ha (q : ℕ) (hq' : q∈Q) :
      ¬q∣a q ∧ ∀ p∈P, ¬ (cofactor P p*a q ≡ 2 [MOD q]) := by
    simpa only [a,dite_eq_left hq'] using Classical.choose_spec (hloc q hq')
  have hNZ : ∀ q∈Q, q≠0 := fun q h => (hq q h).ne_zero
  have hC : Set.Pairwise (Q:Set ℕ) (Nat.Coprime on id) := by
    intro q hq' r hr' hne'
    exact (hq q hq').coprime_iff_not_dvd.mpr (fun hd =>
      hne' (((hq r hr').dvd_iff_eq (hq q hq').ne_one).mp hd).symm)
  let s := Nat.chineseRemainderOfFinset a id Q hNZ hC
  let L := product Q
  have hL : 0<L := by
    unfold L product
    exact Finset.prod_pos (fun q h => (hq q h).pos)
  let t := s.val+L*(5*b+1)
  have ht : 5*b<t := by
    have hmul : 5*b+1≤L*(5*b+1) := by
      simpa using Nat.mul_le_mul_right (5*b+1) (by omega : 1≤L)
    dsimp [t]
    omega
  have hmod (q : ℕ) (hq' : q∈Q) : t ≡ a q [MOD q] := by
    have hdiv : q∣L := Finset.dvd_prod_of_mem id hq'
    have hd : L*(5*b+1) ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left hdiv _)
    simpa only [t,add_zero,id_eq] using (s.property q hq').add hd
  have hmem (q : ℕ) (hp : q.Prime) (hle : q≤5*b) : q∈Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
  refine ⟨t,ht,?_,?_⟩
  · intro q hp hle hd
    have hh := hmod q (hmem q hp hle)
    exact (ha q (hmem q hp hle)).1
      (Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  · intro p hp q hq' hle hd
    have hco := cofactor_pos (p := p) hP
    have hmul : t≤cofactor P p*t := by
      simpa using Nat.mul_le_mul_right t (by omega : 1≤cofactor P p)
    have hpos : 2≤cofactor P p*t := by omega
    have hm := (Nat.ModEq.refl (cofactor P p)).mul (hmod q (hmem q hq' hle))
    have hd' : cofactor P p*t ≡ 2 [MOD q] := by
      have hh := (Nat.modEq_zero_iff_dvd.mpr hd).add (Nat.ModEq.refl 2)
      simpa only [Nat.sub_add_cancel hpos,zero_add] using hh
    exact (ha q (hmem q hq' hle)).2 p hp (hm.symm.trans hd')

/-- The multiplier data are actual arithmetic, not a free abstract owner
assignment. All target offsets are rejected with first owner b in either
zero convention. -/
theorem multiplier_realizes_first_owners {b t : ℕ} {P : Finset ℕ}
    (hb : 2≤b) (hP : P⊆primeShell b) (ht : 5*b<t)
    (hroughT : ∀ q : ℕ, q.Prime → q≤5*b → ¬q∣t)
    (hroughC : ∀ p∈P, ∀ q : ℕ, q.Prime → q≤5*b → ¬q∣(cofactor P p*t-2)) :
    let n := b+product P*t
    b<n ∧ Rough (n-b) b ∧
      ∀ z A, Greedy z n A → ∀ p∈P,
        FirstOwner z n A (b+2*p) b ∧ n-(b+2*p)∉A := by
  intro n
  have hprod := product_pos hP
  have hmul : t≤product P*t := by
    simpa using Nat.mul_le_mul_right t (by omega : 1≤product P)
  have hn : 5*b<n := by dsimp [n]; omega
  have htrans : n-b=product P*t := by dsimp [n]; omega
  have hr : Rough (n-b) b := by
    right
    intro q hq hdiv
    by_contra hnq
    rw [htrans] at hdiv
    rcases hq.dvd_mul.mp hdiv with hp | ht'
    · let : Fact q.Prime := ⟨hq⟩
      have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hp
      unfold product at hz
      push_cast at hz
      exact (Finset.prod_ne_zero_iff.mpr (fun p hp =>
        prime_cast_ne_zero hP hp hq (by omega))) hz
    · exact hroughT q hq (by omega) ht'
  refine ⟨by omega,hr,?_⟩
  intro z A hG p hp
  have hp' := near_prime P hP hp
  have hsel : n-b ∈ A := by
    apply rough_forced hG
    classical
    unfold roughSet
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr (by omega),?_⟩
    rwa [show n-(n-b)=b by omega]
  let d := b+2*p
  have hbd : b<d := by dsimp [d]; omega
  have hd5 : d≤5*b := by dsimp [d]; omega
  have hdn : d<n := by omega
  have hfact : product P=p*cofactor P p := product_eq_mul_cofactor P hp
  have hdc : n-d=p*(cofactor P p*t-2) := by
    dsimp [n,d]
    rw [hfact, Nat.mul_sub_left_distrib]
    rw [Nat.mul_assoc]
    omega
  have hpD : p∣n-d := by rw [hdc]; exact dvd_mul_right _ _
  have hpB : p∣n-b := by rw [htrans,hfact,Nat.mul_assoc]; exact dvd_mul_right _ _
  have hecop (e : ℕ) (he : e<b) : Nat.Coprime (n-d) (n-e) := by
    by_contra hc
    obtain ⟨q,hq,hqd,hqe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hgap : q∣d-e := by
      have hh := Nat.dvd_sub hqe hqd
      rwa [show (n-e)-(n-d)=d-e by omega] at hh
    have hql : q≤d-e := Nat.le_of_dvd (by omega) hgap
    rw [hdc] at hqd
    rcases hq.dvd_mul.mp hqd with hqp | hqC
    · have heq := (hp'.1.dvd_iff_eq hq.ne_one).mp hqp
      subst q
      have h2p : p∣2*p := dvd_mul_left _ _
      have hh := Nat.dvd_sub hgap h2p
      have hsub : (d-e)-2*p=b-e := by dsimp [d]; omega
      rw [hsub] at hh
      exact (not_le_of_gt (by omega : b-e<p)) (Nat.le_of_dvd (by omega) hh)
    · exact hroughC p hp q hq (by omega) hqC
  have ho : FirstOwner z n A d b := ⟨by omega,hbd,hdn,hsel,
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp'.1,hpD,hpB⟩,
    fun _ => by simpa using hecop 0 (by omega),
    fun e _ he _ => hecop e he⟩
  exact ⟨ho,first_owner_rejected hG ho⟩

/-- Arbitrarily large price ratios for true first-positive owners, even when
all targets lie within 5b and the owner itself is forced rough. -/
theorem unbounded_local_rough_first_owner (K B : ℕ) (hK : 0<K) :
    ∃ n b : ℕ, ∃ D : Finset ℕ, B≤b ∧ b<n ∧ 2≤b ∧ Rough (n-b) b ∧ D.card=K ∧
      (∀ d∈D, d≤5*b) ∧
      (∀ z A, Greedy z n A → ∀ d∈D, FirstOwner z n A d b ∧ n-d∉A) ∧
      (K:ℝ)/5 ≤ (b:ℝ)*(∑ d∈D,(1:ℝ)/d) := by
  obtain ⟨b,hb,P,hcard,hP,hcong⟩ :=
    prime_bunch (max B (max 2 (K+1))) K (Nat.factorial (K+1)) (Nat.factorial_pos _)
  have hB : B≤b := (le_max_left _ _).trans hb
  have hb2 : 2≤b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbK : K+1≤b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hne : P.Nonempty := Finset.card_pos.mp (by simpa only [hcard] using hK)
  obtain ⟨t,ht,hroughT,hroughC⟩ := simultaneous_multiplier hbK hb2 hcard hP hne hcong
  let n := b+product P*t
  let D := P.image fun p => b+2*p
  have hreal := multiplier_realizes_first_owners hb2 hP ht hroughT hroughC
  change b<n ∧ Rough (n-b) b ∧ _ at hreal
  have hinj : Function.Injective (fun p : ℕ => b+2*p) := fun a c h => by change b+2*a=b+2*c at h; omega
  have hD : D.card=K := by rw [show D.card=P.card by exact Finset.card_image_of_injective _ hinj,hcard]
  have hd (d : ℕ) (hd : d∈D) : d≤5*b := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    have hh := (near_prime P hP hp).2.2
    omega
  have hpos (d : ℕ) (hd : d∈D) : 0<d := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    omega
  refine ⟨n,b,D,hB,hreal.1,hb2,hreal.2.1,hD,hd,?_,?_⟩
  · intro z A hG d hd'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd'
    exact hreal.2.2 z A hG p hp
  · have hsum : (∑ d∈D,(1:ℝ)/(5*(b:ℝ))) ≤ ∑ d∈D,(1:ℝ)/d := by
      apply Finset.sum_le_sum
      intro d hd'
      exact one_div_le_one_div_of_le (by exact_mod_cast hpos d hd')
        (by exact_mod_cast hd d hd')
    rw [Finset.sum_const, nsmul_eq_mul,hD] at hsum
    have hbr : 0<(b:ℝ) := by exact_mod_cast (by omega : 0<b)
    calc
      _ = (b:ℝ)*((K:ℝ)*(1/(5*(b:ℝ)))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hbr.le

#print axioms simultaneous_multiplier
#print axioms multiplier_realizes_first_owners
#print axioms unbounded_local_rough_first_owner

#print axioms local_multiplier

end GreedyUnboundedOwner
