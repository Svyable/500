import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Basic

namespace Atlas426.Triples

def Binary (c : ℤ → ℤ) : Prop := ∀ t, c t = 0 ∨ c t = 1

def TripleEquation (c : ℤ → ℤ) (a b : ℤ) : Prop :=
  ∀ t, c t + c (t-a) + c (t-b) = 1

def Period (c : ℤ → ℤ) (p : ℤ) : Prop := ∀ t, c (t-p) = c t

/-- Characteristic-three Frobenius on a binary exact three-point tiling.
The six equations are the coefficients of the second convolution. -/
theorem triple_periods (c : ℤ → ℤ) (a b : ℤ)
    (hc : Binary c) (ht : TripleEquation c a b) :
    Period c (3*a) ∧ Period c (3*b) := by
  have h : ∀ t : ℤ, c t = c (t-3*a) ∧ c t = c (t-3*b) := by
    intro t
    let f (i j : ℤ) := c (t-i*a-j*b)
    have hgrid (i j : ℤ) : f i j + f (i+1) j + f i (j+1) = 1 := by
      dsimp [f]
      rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
      have ha : t-(i*a+a)-j*b = t-i*a-j*b-a := by omega
      have hb : t-i*a-(j*b+b) = t-i*a-j*b-b := by omega
      rw [ha,hb]
      exact ht _
    have h00 := hgrid 0 0
    have h10 := hgrid 1 0
    have h01 := hgrid 0 1
    have h20 := hgrid 2 0
    have h11 := hgrid 1 1
    have h02 := hgrid 0 2
    have h0 : f 0 0 = 0 ∨ f 0 0 = 1 := hc _
    have h3a : f 3 0 = 0 ∨ f 3 0 = 1 := hc _
    have h3b : f 0 3 = 0 ∨ f 0 3 = 1 := hc _
    change f 0 0+f 1 0+f 0 1=1 at h00
    change f 1 0+f 2 0+f 1 1=1 at h10
    change f 0 1+f 1 1+f 0 2=1 at h01
    change f 2 0+f 3 0+f 2 1=1 at h20
    change f 1 1+f 2 1+f 1 2=1 at h11
    change f 0 2+f 1 2+f 0 3=1 at h02
    have hm : (f 0 0+f 3 0+f 0 3)%3=0 := by omega
    have he : f 0 0=f 3 0 ∧ f 0 0=f 0 3 := by omega
    simpa [f] using he
  exact ⟨fun t => (h t).1.symm,fun t => (h t).2.symm⟩

theorem period_zero (c : ℤ → ℤ) : Period c 0 := by
  intro t
  simp

theorem period_add (c : ℤ → ℤ) (p q : ℤ) (hp : Period c p) (hq : Period c q) :
    Period c (p+q) := by
  intro t
  have he : t-(p+q)=t-p-q := by omega
  rw [he,hq (t-p),hp t]

theorem period_neg (c : ℤ → ℤ) (p : ℤ) (hp : Period c p) : Period c (-p) := by
  intro t
  have h := hp (t+p)
  have he : t+p-p=t := by omega
  rw [he] at h
  have he' : t-(-p)=t+p := by omega
  rw [he']
  exact h.symm

theorem period_nat_mul (c : ℤ → ℤ) (p : ℤ) (hp : Period c p) (n : ℕ) :
    Period c (p*(n:ℤ)) := by
  induction n with
  | zero => simpa using period_zero c
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    exact period_add c _ _ ih hp

theorem period_int_mul (c : ℤ → ℤ) (p : ℤ) (hp : Period c p) (n : ℤ) :
    Period c (p*n) := by
  cases n with
  | ofNat n => exact period_nat_mul c p hp n
  | negSucc n =>
    have h := period_neg c (p*((n+1:ℕ):ℤ)) (period_nat_mul c p hp (n+1))
    have he : p * Int.negSucc n = -(p*((n+1:ℕ):ℤ)) := by simp [Int.negSucc_eq, Int.mul_add, Int.mul_neg, Int.natCast_add, Int.add_comm]
    rwa [he]

/-- Euclidean descent in the period group. -/
theorem period_gcd_scaled (c : ℤ → ℤ) (s : ℤ) (a b : ℕ)
    (ha : Period c (s*(a:ℤ))) (hb : Period c (s*(b:ℤ))) :
    Period c (s*((a.gcd b:ℕ):ℤ)) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb0 : b=0
    · subst b
      simpa using ha
    · have hbp : 0<b := by omega
      have hmod : Period c (s*((a%b:ℕ):ℤ)) := by
        have h := period_nat_mul c (s*(b:ℤ)) hb (a/b)
        have hneg := period_neg c _ h
        have hdiff := period_add c _ _ ha hneg
        have he : s*(a:ℤ)+ -(s*(b:ℤ)*( (a/b:ℕ):ℤ)) = s*((a%b:ℕ):ℤ) := by
          have hnat := Nat.mod_add_div a b
          have hc : ((a%b:ℕ):ℤ)+(b:ℤ)*((a/b:ℕ):ℤ)=(a:ℤ) := by exact_mod_cast hnat
          rw [← hc,Int.mul_add,Int.mul_assoc]
          omega
        rwa [he] at hdiff
      have h := ih (a%b) (Nat.mod_lt a hbp) b hb hmod
      rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm (a%b) b]
      exact h

end Atlas426.Triples

#print axioms Atlas426.Triples.triple_periods
#print axioms Atlas426.Triples.period_gcd_scaled

namespace Atlas426.Triples

/-- Reduce a shift at stride g to its three residue classes. -/
theorem shift_reduce (c : ℤ → ℤ) (g : ℕ)
    (hp : Period c (3*(g:ℤ))) (n : ℕ) (t : ℤ) :
    c (t-(g:ℤ)*(n:ℤ)) = c (t-(g:ℤ)*((n%3:ℕ):ℤ)) := by
  have hnat := Nat.mod_add_div n 3
  have hcast : ((n%3:ℕ):ℤ) + 3*((n/3:ℕ):ℤ) = (n:ℤ) := by exact_mod_cast hnat
  have h : t-(g:ℤ)*(n:ℤ) =
      (t-(g:ℤ)*((n%3:ℕ):ℤ))-(3*(g:ℤ))*((n/3:ℕ):ℤ) := by
    rw [← hcast,Int.mul_add]
    have he : (g:ℤ)*(3*((n/3:ℕ):ℤ)) = (3*(g:ℤ))*((n/3:ℕ):ℤ) := by ac_rfl
    rw [he]
    omega
  rw [h]
  exact period_nat_mul c _ hp (n/3) _

/-- Three terms of a Boolean translate sum cannot have two identical
translate functions: that forces the repeated term to vanish everywhere. -/
theorem distinct_shifts (c : ℤ → ℤ) (a b : ℤ)
    (hc : Binary c) (ht : TripleEquation c a b) :
    (¬ ∀ t, c t = c (t-a)) ∧
    (¬ ∀ t, c t = c (t-b)) ∧
    (¬ ∀ t, c (t-a) = c (t-b)) := by
  have nz : ¬ ∀ t, c t=0 := by
    intro hz
    have h := ht 0
    rw [hz,hz,hz] at h
    omega
  refine ⟨?_,?_,?_⟩
  · intro he
    apply nz
    intro t
    have h := ht t
    have h0 := hc t
    have h1 := hc (t-b)
    rw [← he t] at h
    omega
  · intro he
    apply nz
    intro t
    have h := ht t
    have h0 := hc t
    have h1 := hc (t-a)
    rw [← he t] at h
    omega
  · intro he
    apply nz
    intro t
    have h := ht (t+a)
    have h0 := hc (t+a)
    have h1 := hc ((t+a)-a)
    rw [← he (t+a)] at h
    have e : t+a-a=t := by omega
    rw [e] at h h1
    omega

/-- Necessity: modulo three, the normalized gaps occupy the two nonzero
residues. No prior periodicity or cyclotomic hypothesis is imposed. -/
theorem triple_gcd_residues (a b : ℕ) (c : ℤ → ℤ)
    (hc : Binary c) (ht : TripleEquation c (a:ℤ) (b:ℤ)) :
    ((a/a.gcd b)%3=1 ∧ (b/a.gcd b)%3=2) ∨
    ((a/a.gcd b)%3=2 ∧ (b/a.gcd b)%3=1) := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have ha : g*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb : g*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ha' : (g:ℤ)*(u:ℤ)=(a:ℤ) := by exact_mod_cast ha
  have hb' : (g:ℤ)*(v:ℤ)=(b:ℤ) := by exact_mod_cast hb
  have hperiod := triple_periods c (a:ℤ) (b:ℤ) hc ht
  have hp : Period c (3*(g:ℤ)) := period_gcd_scaled c 3 a b hperiod.1 hperiod.2
  have hA (t : ℤ) : c (t-(a:ℤ))=c (t-(g:ℤ)*((u%3:ℕ):ℤ)) := by
    rw [← ha']
    exact shift_reduce c g hp u t
  have hB (t : ℤ) : c (t-(b:ℤ))=c (t-(g:ℤ)*((v%3:ℕ):ℤ)) := by
    rw [← hb']
    exact shift_reduce c g hp v t
  have hn := distinct_shifts c (a:ℤ) (b:ℤ) hc ht
  have hu : u%3≠0 := by
    intro hz
    apply hn.1
    intro t
    rw [hA,hz]
    simp
  have hv : v%3≠0 := by
    intro hz
    apply hn.2.1
    intro t
    rw [hB,hz]
    simp
  have huv : u%3≠v%3 := by
    intro he
    apply hn.2.2
    intro t
    rw [hA,hB,he]
  change (u%3=1 ∧ v%3=2) ∨ (u%3=2 ∧ v%3=1)
  omega

/-- Explicit periodic complement for a complete residue triple at stride g. -/
noncomputable def blockMask (g : ℕ) (t : ℤ) : ℤ :=
  if (t/(g:ℤ))%3=0 then 1 else 0

theorem blockMask_binary (g : ℕ) : Binary (blockMask g) := by
  intro t
  unfold blockMask
  split <;> simp

theorem triple_block_cover (g u v : ℕ) (hg : 0<g)
    (hres : (u%3=1 ∧ v%3=2) ∨ (u%3=2 ∧ v%3=1)) :
    TripleEquation (blockMask g) ((g:ℤ)*(u:ℤ)) ((g:ℤ)*(v:ℤ)) := by
  intro t
  unfold blockMask
  rw [Int.sub_mul_ediv_left _ _ (by omega),Int.sub_mul_ediv_left _ _ (by omega)]
  have hu : (u:ℤ)%3=1 ∧ (v:ℤ)%3=2 ∨ (u:ℤ)%3=2 ∧ (v:ℤ)%3=1 := by omega
  split <;> split <;> split <;> omega

/-- Exact existence classification for arbitrary normalized three-point
tiles. The hypotheses on gaps (positive, distinct) follow from necessity. -/
theorem triple_cover_iff (a b : ℕ) :
    (∃ c : ℤ → ℤ, Binary c ∧ TripleEquation c (a:ℤ) (b:ℤ)) ↔
      (((a/a.gcd b)%3=1 ∧ (b/a.gcd b)%3=2) ∨
       ((a/a.gcd b)%3=2 ∧ (b/a.gcd b)%3=1)) := by
  constructor
  · rintro ⟨c,hc,ht⟩
    exact triple_gcd_residues a b c hc ht
  · intro h
    have ha : 0<a := by
      by_contra hn
      have hz : a=0 := by omega
      subst a
      simp at h
    let g := a.gcd b
    have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
    have hA : (g:ℤ)*((a/g:ℕ):ℤ)=(a:ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hB : (g:ℤ)*((b/g:ℕ):ℤ)=(b:ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    refine ⟨blockMask g,blockMask_binary g,?_⟩
    rw [← hA,← hB]
    exact triple_block_cover g (a/g) (b/g) hg h

end Atlas426.Triples

#print axioms Atlas426.Triples.shift_reduce
#print axioms Atlas426.Triples.distinct_shifts
#print axioms Atlas426.Triples.triple_gcd_residues
#print axioms Atlas426.Triples.triple_block_cover
#print axioms Atlas426.Triples.triple_cover_iff

namespace Atlas426.Triples

/-- Literal set version: exactly one of the three possible offsets occurs.
The nonzero, distinct gap conditions are consequences of the theorem. -/
def TripleSetCover (a b : ℤ) (C : Set ℤ) : Prop :=
  ∀ t, (t ∈ C ∧ t-a ∉ C ∧ t-b ∉ C) ∨
    (t ∉ C ∧ t-a ∈ C ∧ t-b ∉ C) ∨
    (t ∉ C ∧ t-a ∉ C ∧ t-b ∈ C)

theorem mask_to_set (c : ℤ → ℤ) (hc : Binary c) (a b : ℤ)
    (ht : TripleEquation c a b) : TripleSetCover a b {t | c t=1} := by
  intro t
  change (c t=1 ∧ ¬ c (t-a)=1 ∧ ¬ c (t-b)=1) ∨
    (¬ c t=1 ∧ c (t-a)=1 ∧ ¬ c (t-b)=1) ∨
    (¬ c t=1 ∧ ¬ c (t-a)=1 ∧ c (t-b)=1)
  have h := ht t
  rcases hc t with h0 | h0 <;> rcases hc (t-a) with h1 | h1 <;>
    rcases hc (t-b) with h2 | h2 <;> omega

theorem set_to_mask (C : Set ℤ) (a b : ℤ) (ht : TripleSetCover a b C) :
    ∃ c : ℤ → ℤ, Binary c ∧ TripleEquation c a b := by
  classical
  refine ⟨fun t => if t ∈ C then 1 else 0, ?_, ?_⟩
  · intro t
    by_cases h : t ∈ C <;> simp [h]
  · intro t
    rcases ht t with h | h | h <;> simp [h.1,h.2.1,h.2.2]

theorem triple_set_cover_iff (a b : ℕ) :
    (∃ C : Set ℤ, TripleSetCover (a:ℤ) (b:ℤ) C) ↔
      (((a/a.gcd b)%3=1 ∧ (b/a.gcd b)%3=2) ∨
       ((a/a.gcd b)%3=2 ∧ (b/a.gcd b)%3=1)) := by
  rw [← triple_cover_iff]
  constructor
  · rintro ⟨C,hC⟩
    exact set_to_mask C _ _ hC
  · rintro ⟨c,hc,ht⟩
    exact ⟨_,mask_to_set c hc _ _ ht⟩

/-- Decompose a positive integer into a power of three and an integer
not divisible by three, via Euclidean strong induction. -/
theorem positive_power_three (d : ℕ) (hd : 0<d) :
    ∃ k u : ℕ, u%3≠0 ∧ d=3^k*u := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d%3≠0
    · exact ⟨0,d,h,by simp⟩
    · obtain ⟨k,u,hu,he⟩ := ih (d/3) (Nat.div_lt_self hd (by decide)) (by omega)
      refine ⟨k+1,u,hu,?_⟩
      calc
        d=(d/3)*3 := by omega
        _=3^(k+1)*u := by rw [he,pow_succ]; ac_rfl

/-- If periods at 3g and 3h coexist and h/gcd(g,h) is divisible by 3,
then h itself is a period. -/
theorem period_collapse_three (c : ℤ → ℤ) (g h : ℕ)
    (hp : Period c (3*(g:ℤ))) (hq : Period c (3*(h:ℤ)))
    (hm : (h/g.gcd h)%3=0) : Period c (h:ℤ) := by
  let d := g.gcd h
  let n := h/d
  have he : d*n=h := Nat.mul_div_cancel' (Nat.gcd_dvd_right g h)
  have hn0 : n%3=0 := hm
  have hn : 3*(n/3)=n := by omega
  have hper := period_gcd_scaled c 3 g h hp hq
  have hnew := period_nat_mul c _ hper (n/3)
  have heq : (3*(d:ℤ))*((n/3:ℕ):ℤ)=(h:ℤ) := by
    have hn' : (3:ℤ)*((n/3:ℕ):ℤ)=(n:ℤ) := by exact_mod_cast hn
    calc
      _=(d:ℤ)*(3*((n/3:ℕ):ℤ)) := by ac_rfl
      _=(d:ℤ)*(n:ℤ) := by rw [hn']
      _=_ := by exact_mod_cast he
  exact heq ▸ hnew

/-- If the first stride has a smaller 3-adic exponent than the second,
the latter's reduced gcd quotient is divisible by three. -/
theorem larger_three_power_quotient (g h k l u v : ℕ)
    (hu : u%3≠0) (hk : k<l)
    (hg : g=3^k*u) (hh : h=3^l*v) :
    (h/g.gcd h)%3=0 := by
  let r := l-k
  let w := 3^r*v
  have hl : l=k+r := by omega
  have hwr : h=3^k*w := by
    rw [hh,hl,pow_add]
    dsimp [w]
    ac_rfl
  have hw : w%3=0 := by
    obtain ⟨s,hs⟩ : ∃ s : ℕ, r=s+1 := ⟨r-1,by omega⟩
    dsimp [w]
    rw [hs,pow_succ,Nat.mul_assoc,Nat.mul_mod]
    have hm : (3*v)%3=0 := by rw [Nat.mul_mod]; simp
    rw [hm]
    simp
  let d := u.gcd w
  have hd : d∣u := Nat.gcd_dvd_left u w
  have hdw : d∣w := Nat.gcd_dvd_right u w
  have hdn : d%3≠0 := by
    intro hd0
    have hd3 : 3∣d := Nat.dvd_of_mod_eq_zero hd0
    exact hu (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hd3 hd))
  have hp : d*(w/d)=w := Nat.mul_div_cancel' hdw
  have hm : (d%3)*((w/d)%3)%3=0 := by
    rw [← Nat.mul_mod,hp,hw]
  have hq : (w/d)%3=0 := by
    have hd12 : d%3=1 ∨ d%3=2 := by omega
    rcases hd12 with h1 | h2
    · rw [h1] at hm
      omega
    · rw [h2] at hm
      omega
  have hdpos : 0<d := by omega
  have hgcd : g.gcd h=3^k*d := by rw [hg,hwr,Nat.gcd_mul_left]
  have hqeq : h/(g.gcd h)=w/d := by
    rw [hgcd,hwr]
    -- direct quotient cancellation using exact factorization
    have heq : 3^k*w=(3^k*d)*(w/d) := by rw [Nat.mul_assoc,hp]
    rw [heq,Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) hdpos)]
  rw [hqeq,hq]

end Atlas426.Triples

#print axioms Atlas426.Triples.triple_set_cover_iff
#print axioms Atlas426.Triples.positive_power_three
#print axioms Atlas426.Triples.period_collapse_three
#print axioms Atlas426.Triples.larger_three_power_quotient

namespace Atlas426.Triples

def Level (a b k : ℕ) : Prop :=
  ∃ w : ℕ, w%3≠0 ∧ a.gcd b=3^k*w ∧
    (((a/a.gcd b)%3=1 ∧ (b/a.gcd b)%3=2) ∨
     ((a/a.gcd b)%3=2 ∧ (b/a.gcd b)%3=1))

theorem triple_has_level (a b : ℕ) (c : ℤ → ℤ)
    (hc : Binary c) (ht : TripleEquation c (a:ℤ) (b:ℤ)) :
    ∃ k, Level a b k := by
  have hres := triple_gcd_residues a b c hc ht
  have ha : 0<a := by
    by_contra hn
    have hz : a=0 := by omega
    subst a
    simp at hres
  obtain ⟨k,w,hw,hg⟩ := positive_power_three (a.gcd b)
    (Nat.gcd_pos_of_pos_left b ha)
  exact ⟨k,w,hw,hg,hres⟩

theorem nonperiod_gap (c : ℤ → ℤ) (a b : ℕ)
    (hc : Binary c) (ht : TripleEquation c (a:ℤ) (b:ℤ)) :
    ¬ Period c ((a.gcd b:ℕ):ℤ) := by
  intro h
  obtain ⟨n,hn⟩ := Nat.gcd_dvd_left a b
  have he : ((a.gcd b:ℕ):ℤ)*(n:ℤ)=(a:ℤ) := by exact_mod_cast hn.symm
  have hp := period_nat_mul c _ h n
  rw [he] at hp
  exact (distinct_shifts c _ _ hc ht).1 (fun t => (hp t).symm)

/-- Common complement forces the two 3-adic levels to agree. -/
theorem common_triple_level_eq (a b d e k l : ℕ) (c : ℤ → ℤ)
    (hc : Binary c)
    (h1 : TripleEquation c (a:ℤ) (b:ℤ))
    (h2 : TripleEquation c (d:ℤ) (e:ℤ))
    (hk : Level a b k) (hl : Level d e l) : k=l := by
  obtain ⟨u,hu,hg,_⟩ := hk
  obtain ⟨v,hv,hh,_⟩ := hl
  have hP := triple_periods c (a:ℤ) (b:ℤ) hc h1
  have hQ := triple_periods c (d:ℤ) (e:ℤ) hc h2
  have hp := period_gcd_scaled c 3 a b hP.1 hP.2
  have hq := period_gcd_scaled c 3 d e hQ.1 hQ.2
  have hkl : ¬ k<l := by
    intro hlt
    have hm := larger_three_power_quotient (a.gcd b) (d.gcd e) k l u v hu hlt hg hh
    exact nonperiod_gap c d e hc h2 (period_collapse_three c _ _ hp hq hm)
  have hlk : ¬ l<k := by
    intro hlt
    have hm := larger_three_power_quotient (d.gcd e) (a.gcd b) l k v u hv hlt hh hg
    exact nonperiod_gap c a b hc h1 (period_collapse_three c _ _ hq hp hm)
  omega

/-- A complete residue triple at any 3-adic level tiles by the SAME canonical
block complement, independently of its odd-to-three gcd factor. -/
theorem level_block_cover (a b k : ℕ) (hl : Level a b k) :
    TripleEquation (blockMask (3^k)) (a:ℤ) (b:ℤ) := by
  obtain ⟨w,hw,hg,hres⟩ := hl
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have ha : g*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb : g*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hA : 3^k*(w*u)=a := by
    rw [← Nat.mul_assoc,← hg]
    exact ha
  have hB : 3^k*(w*v)=b := by
    rw [← Nat.mul_assoc,← hg]
    exact hb
  have hw12 : w%3=1 ∨ w%3=2 := by omega
  have huv : (u%3=1 ∧ v%3=2) ∨ (u%3=2 ∧ v%3=1) := hres
  have hR : ((w*u)%3=1 ∧ (w*v)%3=2) ∨ ((w*u)%3=2 ∧ (w*v)%3=1) := by
    rw [Nat.mul_mod w u 3,Nat.mul_mod w v 3]
    rcases hw12 with hw1|hw2
    · rcases huv with ⟨hu,hv⟩|⟨hu,hv⟩
      · rw [hw1,hu,hv]; decide
      · rw [hw1,hu,hv]; decide
    · rcases huv with ⟨hu,hv⟩|⟨hu,hv⟩
      · rw [hw2,hu,hv]; decide
      · rw [hw2,hu,hv]; decide
  have hA' : ((3^k:ℕ):ℤ)*((w*u:ℕ):ℤ)=(a:ℤ) := by exact_mod_cast hA
  have hB' : ((3^k:ℕ):ℤ)*((w*v:ℕ):ℤ)=(b:ℤ) := by exact_mod_cast hB
  rw [← hA',← hB']
  exact triple_block_cover (3^k) (w*u) (w*v) (Nat.pow_pos (by decide)) hR

/-- Complete classification of arbitrary nonempty families of normalized
three-point tiles. A single power-of-three level is necessary and sufficient. -/
theorem common_triple_family_iff (D : Set (ℕ × ℕ)) (hD : D.Nonempty) :
    (∃ c : ℤ → ℤ, Binary c ∧ ∀ x ∈ D, TripleEquation c (x.1:ℤ) (x.2:ℤ)) ↔
      ∃ k : ℕ, ∀ x ∈ D, Level x.1 x.2 k := by
  constructor
  · rintro ⟨c,hc,ht⟩
    obtain ⟨x,hx⟩ := hD
    obtain ⟨k,hk⟩ := triple_has_level x.1 x.2 c hc (ht x hx)
    refine ⟨k,?_⟩
    intro y hy
    obtain ⟨l,hl⟩ := triple_has_level y.1 y.2 c hc (ht y hy)
    have he := common_triple_level_eq x.1 x.2 y.1 y.2 k l c hc
      (ht x hx) (ht y hy) hk hl
    rwa [he]
  · rintro ⟨k,hk⟩
    exact ⟨blockMask (3^k),blockMask_binary _,fun x hx => level_block_cover _ _ _ (hk x hx)⟩

/-- Pairwise compatibility implies a shared complement for the whole
(possibly infinite) family of normalized three-point tiles. -/
theorem pairwise_triple_family_iff (D : Set (ℕ × ℕ)) (hD : D.Nonempty) :
    (∀ x ∈ D, ∀ y ∈ D, ∃ c : ℤ → ℤ, Binary c ∧
      TripleEquation c (x.1:ℤ) (x.2:ℤ) ∧ TripleEquation c (y.1:ℤ) (y.2:ℤ)) ↔
    ∃ c : ℤ → ℤ, Binary c ∧ ∀ x ∈ D, TripleEquation c (x.1:ℤ) (x.2:ℤ) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hD
    obtain ⟨c,hc,h1,_⟩ := h x hx x hx
    obtain ⟨k,hk⟩ := triple_has_level x.1 x.2 c hc h1
    apply (common_triple_family_iff D ⟨x,hx⟩).mpr
    refine ⟨k,?_⟩
    intro y hy
    obtain ⟨c',hc',h1',h2'⟩ := h x hx y hy
    obtain ⟨l,hl⟩ := triple_has_level y.1 y.2 c' hc' h2'
    have he := common_triple_level_eq x.1 x.2 y.1 y.2 k l c' hc' h1' h2' hk hl
    rwa [he]
  · rintro ⟨c,hc,ht⟩ x hx y hy
    exact ⟨c,hc,ht x hx,ht y hy⟩

/-- Translate the entire family theorem to literal subset complements,
using ONE indicator function for all tiles. -/
theorem common_triple_set_family_iff (D : Set (ℕ × ℕ)) (hD : D.Nonempty) :
    (∃ C : Set ℤ, ∀ x ∈ D, TripleSetCover (x.1:ℤ) (x.2:ℤ) C) ↔
    ∃ k : ℕ, ∀ x ∈ D, Level x.1 x.2 k := by
  rw [← common_triple_family_iff D hD]
  constructor
  · rintro ⟨C,hC⟩
    classical
    refine ⟨fun t => if t ∈ C then 1 else 0, ?_, ?_⟩
    · intro t
      by_cases h : t ∈ C <;> simp [h]
    · intro x hx t
      rcases hC x hx t with h|h|h <;> simp [h.1,h.2.1,h.2.2]
  · rintro ⟨c,hc,ht⟩
    exact ⟨_,fun x hx => mask_to_set c hc _ _ (ht x hx)⟩

end Atlas426.Triples

#print axioms Atlas426.Triples.triple_has_level
#print axioms Atlas426.Triples.nonperiod_gap
#print axioms Atlas426.Triples.common_triple_level_eq
#print axioms Atlas426.Triples.level_block_cover
#print axioms Atlas426.Triples.common_triple_family_iff
#print axioms Atlas426.Triples.pairwise_triple_family_iff
#print axioms Atlas426.Triples.common_triple_set_family_iff

namespace Atlas426.Triples

/-- Pairwise to global, with literal set complements at both endpoints. -/
theorem pairwise_triple_set_family_iff (D : Set (ℕ × ℕ)) (hD : D.Nonempty) :
    (∀ x ∈ D, ∀ y ∈ D, ∃ C : Set ℤ,
      TripleSetCover (x.1:ℤ) (x.2:ℤ) C ∧ TripleSetCover (y.1:ℤ) (y.2:ℤ) C) ↔
      ∃ C : Set ℤ, ∀ x ∈ D, TripleSetCover (x.1:ℤ) (x.2:ℤ) C := by
  constructor
  · intro h
    have hmask : ∀ x ∈ D, ∀ y ∈ D, ∃ c : ℤ → ℤ, Binary c ∧
      TripleEquation c (x.1:ℤ) (x.2:ℤ) ∧ TripleEquation c (y.1:ℤ) (y.2:ℤ) := by
      intro x hx y hy
      obtain ⟨C,h1,h2⟩ := h x hx y hy
      classical
      refine ⟨fun t => if t ∈ C then 1 else 0, ?_, ?_, ?_⟩
      · intro t
        by_cases h : t ∈ C <;> simp [h]
      · intro t
        rcases h1 t with h|h|h <;> simp [h.1,h.2.1,h.2.2]
      · intro t
        rcases h2 t with h|h|h <;> simp [h.1,h.2.1,h.2.2]
    obtain ⟨c,hc,ht⟩ := (pairwise_triple_family_iff D hD).mp hmask
    exact ⟨_,fun x hx => mask_to_set c hc _ _ (ht x hx)⟩
  · rintro ⟨C,hC⟩ x hx y hy
    exact ⟨C,hC x hx,hC y hy⟩

/-- Boundary probes: a complete residue triple, a missing residue, and two
individually tileable triples with incompatible 3-adic levels. -/
theorem complete_residue_example :
    ∃ C : Set ℤ, TripleSetCover 1 2 C :=
  (triple_set_cover_iff 1 2).mpr (by decide)

theorem missing_residue_example :
    ¬ ∃ C : Set ℤ, TripleSetCover 1 3 C := by
  intro h
  have he := (triple_set_cover_iff 1 3).mp h
  exact (by decide : ¬ (((1/((1:ℕ).gcd 3))%3=1 ∧ (3/((1:ℕ).gcd 3))%3=2) ∨
    ((1/((1:ℕ).gcd 3))%3=2 ∧ (3/((1:ℕ).gcd 3))%3=1))) he

theorem incompatible_level_example :
    ¬ ∃ c : ℤ → ℤ, Binary c ∧ TripleEquation c 1 2 ∧ TripleEquation c 3 6 := by
  rintro ⟨c,hc,h1,h2⟩
  have h0 : Level 1 2 0 := ⟨1,by decide,by decide,by decide⟩
  have h3 : Level 3 6 1 := ⟨1,by decide,by decide,by decide⟩
  have he := common_triple_level_eq 1 2 3 6 0 1 c hc h1 h2 h0 h3
  omega

end Atlas426.Triples

#print axioms Atlas426.Triples.pairwise_triple_set_family_iff
#print axioms Atlas426.Triples.complete_residue_example
#print axioms Atlas426.Triples.missing_residue_example
#print axioms Atlas426.Triples.incompatible_level_example
