import OwnerPrefix

/-! # Upper-half blocker girth from parity and short products

For prime labels p with 2p>X, two distinct offsets in the same shell
that have label p are separated by exactly p. As p is odd, cycles
alternate parity. The alternating cofactor products of an even cycle
therefore cannot be equal. Exact product telescoping versus the product
of all prime labels gives a growing girth bound in the square-scale band.
The graph is the actual divisibility graph (native Edge), not a graph
assumed to be acyclic or a claim about all high labels.
-/

namespace HighBlockerCycle
namespace Upper

open Finset
open scoped BigOperators

/-- A cycle in the actual native Edge relation, indexed by its distinct
labels with the final index wrapping to zero. -/
def RawUpperCycle (X n m : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, p m=p 0 ∧
    (∀ i j : ℕ, i<m → j<m → i≠j → p i≠p j) ∧
    (∀ i<m, High X (p i) ∧ X<2*p i) ∧
    ∀ i<m, Edge X n (p i) (p (i+1))

/-- Extracted actual offset witnesses and integral cofactors. -/
structure Packet (X n m : ℕ) where
  p : ℕ → ℕ
  a : ℕ → ℕ
  k : ℕ → ℕ
  p_closed : p m=p 0
  a_closed : a m=a 0
  distinct : ∀ i j : ℕ, i<m → j<m → i≠j → p i≠p j
  high : ∀ i<m, High X (p i) ∧ X<2*p i
  shell : ∀ i<m, Shell X (a i)
  factor : ∀ i<m, n-a i=k i*p i*p (i+1)

/-- Actual Edge witnesses supply the product packet; no graph geometry
or arbitrary labels are postulated. -/
theorem packet_of_cycle {X n m : ℕ} (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hm : 3≤m) (hc : RawUpperCycle X n m) : Nonempty (Packet X n m) := by
  classical
  obtain ⟨p,hpclosed,hdis,hhigh,he⟩ := hc
  have hex : ∀ i : ℕ, ∃ a k : ℕ, i<m → Shell X a ∧ n-a=k*p i*p (i+1) := by
    intro i
    by_cases hi : i<m
    · obtain ⟨hne,a,ha,d₁,d₂⟩ := he i hi
      have hpnext : High X (p (i+1)) := by
        by_cases h : i+1<m
        · exact (hhigh _ h).1
        · rw [show i+1=m by omega,hpclosed]
          exact (hhigh 0 (by omega)).1
      obtain ⟨k,_,_,hk⟩ := small_cofactor hx hn ha (hhigh i hi).1 hpnext hne d₁ d₂
      exact ⟨a,k,fun _ => ⟨ha,hk⟩⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose a k h using hex
  let a' (i : ℕ) := if i<m then a i else a 0
  refine ⟨⟨p,a',k,hpclosed,?_,hdis,hhigh,?_,?_⟩⟩
  · simp [a',show 0<m by omega]
  · intro i hi
    simpa [a',hi] using (h i hi).1
  · intro i hi
    simpa [a',hi] using (h i hi).2

theorem Packet.left_dvd {X n m : ℕ} (C : Packet X n m) {i : ℕ} (hi : i<m) :
    C.p i ∣ n-C.a i := by
  rw [C.factor i hi]
  exact ⟨C.k i*C.p (i+1),by ring⟩

theorem Packet.right_dvd {X n m : ℕ} (C : Packet X n m) {i : ℕ} (hi : i<m) :
    C.p (i+1) ∣ n-C.a i := by
  rw [C.factor i hi]
  exact ⟨C.k i*C.p i,by ring⟩

/-- Adjacent actual edge witnesses cannot be the same output: that would
give three distinct high prime divisors of one translate. -/
theorem Packet.adjacent_distinct {X n m : ℕ} (C : Packet X n m)
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X) (hm : 3≤m)
    {i : ℕ} (hi : i<m) : C.a i≠C.a (i+1) := by
  intro h
  have hL := C.left_dvd hi
  have hR := C.right_dvd hi
  by_cases hnext : i+1<m
  · have hthird := C.right_dvd hnext
    rw [← h] at hthird
    by_cases hlast : i+2<m
    · exact triple_labels_impossible hx hn (C.shell i hi)
        (C.high i hi).1 (C.high (i+1) hnext).1 (C.high (i+2) hlast).1
        (C.distinct i (i+1) hi hnext (by omega))
        (C.distinct i (i+2) hi hlast (by omega))
        (C.distinct (i+1) (i+2) hnext hlast (by omega))
        hL hR hthird
    · have hm' : i+1+1=m := by omega
      rw [hm',C.p_closed] at hthird
      exact triple_labels_impossible hx hn (C.shell i hi)
        (C.high i hi).1 (C.high (i+1) hnext).1 (C.high 0 (by omega)).1
        (C.distinct i (i+1) hi hnext (by omega))
        (C.distinct i 0 hi (by omega) (by omega))
        (C.distinct (i+1) 0 hnext (by omega) (by omega))
        hL hR hthird
  · have hm' : i+1=m := by omega
    rw [hm',C.p_closed] at hR
    rw [hm',C.a_closed] at h
    have hthird := C.right_dvd (show 0<m by omega)
    rw [← h] at hthird
    exact triple_labels_impossible hx hn (C.shell i hi)
      (C.high i hi).1 (C.high 0 (by omega)).1 (C.high 1 (by omega)).1
      (C.distinct i 0 hi (by omega) (by omega))
      (C.distinct i 1 hi (by omega) (by omega))
      (C.distinct 0 1 (by omega) (by omega) (by omega))
      hL hR hthird

/-- The upper-half threshold is what forces a gap to be exactly a single
prime rather than two or more multiples of it. -/
theorem gap_eq_label {X n a b p : ℕ} (hp : 0<p) (hupper : X<2*p)
    (ha : Shell X a) (hb : Shell X b) (hn : b≤n) (hab : a<b)
    (hda : p∣n-a) (hdb : p∣n-b) : b-a=p := by
  have hd := Nat.dvd_sub hda hdb
  rw [show n-a-(n-b)=b-a by omega] at hd
  obtain ⟨k,hk⟩ := hd
  have hk0 : 1≤k := by
    by_contra! h
    have hz : k=0 := by omega
    simp [hz] at hk
    omega
  have hk1 : k≤1 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p (show 2≤k by omega)
    unfold Shell at ha hb
    omega
  have : k=1 := by omega
  simpa [this] using hk

/-- Opposite parity at adjacent cycle edges. -/
theorem shell_hit_parity {X n a b p : ℕ} (hx : 1300≤X)
    (hn : 2*X*X≤n) (hp : p.Prime) (hupper : X<2*p)
    (ha : Shell X a) (hb : Shell X b) (hne : a≠b)
    (hda : p∣n-a) (hdb : p∣n-b) : (n-a)%2≠(n-b)%2 := by
  have hna : a≤n := by
    have := Nat.mul_le_mul_left (2*X) (show 1≤X by omega)
    unfold Shell at ha
    omega
  have hnb : b≤n := by
    have := Nat.mul_le_mul_left (2*X) (show 1≤X by omega)
    unfold Shell at hb
    omega
  obtain ⟨j,hodd⟩ := hp.odd_of_ne_two (by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · have hgap := gap_eq_label hp.pos hupper ha hb hnb h hda hdb
    omega
  · have hgap := gap_eq_label hp.pos hupper hb ha hna h hdb hda
    omega

theorem Packet.step_parity {X n m : ℕ} (C : Packet X n m) (hx : 1300≤X)
    (hn : 2*X*X≤n ∧ n≤4*X*X) (hm : 3≤m) {i : ℕ} (hi : i<m) :
    (n-C.a i)%2≠(n-C.a (i+1))%2 := by
  have hne := C.adjacent_distinct hx hn hm hi
  have hR := C.right_dvd hi
  by_cases hnext : i+1<m
  · exact shell_hit_parity hx hn.1 (C.high (i+1) hnext).1.1 (C.high (i+1) hnext).2
      (C.shell i hi) (C.shell (i+1) hnext) hne hR (C.left_dvd hnext)
  · have hm' : i+1=m := by omega
    rw [hm',C.a_closed] at hne ⊢
    rw [hm',C.p_closed] at hR
    exact shell_hit_parity hx hn.1 (C.high 0 (by omega)).1.1 (C.high 0 (by omega)).2
      (C.shell i hi) (C.shell 0 (by omega)) hne hR (C.left_dvd (show 0<m by omega))

/-- Walk parity is determined by its starting parity and the index. -/
theorem parity_walk (z : ℕ→ℕ) (m : ℕ)
    (h : ∀ i<m, z i%2≠z (i+1)%2) :
    ∀ i≤m, z i%2=(z 0+i)%2 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hstep := h i (by omega)
    have hold := ih (by omega)
    omega

/-- No odd cycle at all in the actual upper-half label graph. -/
theorem upper_cycle_even {X n m : ℕ} (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X)
    (hm : 3≤m) (hc : RawUpperCycle X n m) : m%2=0 := by
  obtain ⟨C⟩ := packet_of_cycle hx hn hm hc
  have h := parity_walk (fun i => n-C.a i) m (fun i hi => C.step_parity hx hn hm hi) m (by omega)
  dsimp at h
  rw [C.a_closed] at h
  omega


/-- A finite product of positive length whose factors share a parity has
that parity. -/
theorem prod_mod_two (r : ℕ) (f : ℕ→ℕ) (b : ℕ) (hr : 0<r) (hb : b<2)
    (h : ∀ i<r, f i%2=b) : (∏ i∈range r, f i)%2=b := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [prod_range_succ,Nat.mul_mod,h r (by omega)]
    by_cases hr0 : r=0
    · subst r
      simp [Nat.mod_eq_of_lt hb]
    · rw [ih (by omega) (fun i hi => h i (by omega))]
      have : b=0 ∨ b=1 := by omega
      rcases this with rfl | rfl <;> decide

/-- One-sided telescoping for short-interval products of equal length.
Swapping the two lists supplies the other direction. -/
theorem prod_short_difference (s X n : ℕ) (f g : ℕ→ℕ)
    (h : ∀ i<s+1, f i≤n ∧ g i≤n ∧ f i≤g i+X) :
    (∏ i∈range (s+1), f i) ≤ (∏ i∈range (s+1), g i)+(s+1)*X*n^s := by
  induction s with
  | zero => simpa using (h 0 (by omega)).2.2
  | succ s ih =>
    let F := ∏ i∈range (s+1), f i
    let G := ∏ i∈range (s+1), g i
    let E := (s+1)*X*n^s
    have hprev : F≤G+E := ih (fun i hi => h i (by omega))
    have hG : G≤n^(s+1) := by
      calc
        G ≤ ∏ _i∈range (s+1), n :=
          prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi => (h i (by have := mem_range.mp hi; omega)).2.1)
        _ = _ := by simp
    have hlast := h (s+1) (by omega)
    rw [prod_range_succ f (s+1),prod_range_succ g (s+1)]
    change F*f (s+1) ≤ G*g (s+1)+(s+2)*X*n^(s+1)
    calc
      F*f (s+1) ≤ (G+E)*f (s+1) := Nat.mul_le_mul_right _ hprev
      _ ≤ G*(g (s+1)+X)+E*n := by
        have h₁ := Nat.mul_le_mul_left G hlast.2.2
        have h₂ := Nat.mul_le_mul_left E hlast.1
        nlinarith only [h₁,h₂]
      _ ≤ G*g (s+1)+n^(s+1)*X+E*n := by
        have h₁ := Nat.mul_le_mul_right X hG
        nlinarith only [h₁]
      _ = _ := by dsimp [E]; rw [pow_succ n s]; ring

/-- For upper-half prime pairs, the full alternating prime product is larger
than the corresponding X-scaled product. The strict inequality matters. -/
theorem upper_prime_product {X r : ℕ} (p : ℕ→ℕ) (hx : 0<X) (hr : 0<r)
    (h : ∀ i<2*r, X<2*p i) :
    (X*X)^r < 4^r*((∏ i∈range r, p (2*i))*(∏ i∈range r, p (2*i+1))) := by
  have hpair (i : ℕ) (hi : i<r) : X*X<4*(p (2*i)*p (2*i+1)) := by
    have h₁ := h (2*i) (by omega)
    have h₂ := h (2*i+1) (by omega)
    have hp := Nat.mul_lt_mul_of_pos_right h₁ (show 0<2*p (2*i+1) by omega)
    have hq := Nat.mul_le_mul_left X (Nat.le_of_lt h₂)
    nlinarith only [hp,hq]
  calc
    (X*X)^r = ∏ _i∈range r, X*X := by simp
    _ < ∏ i∈range r, 4*(p (2*i)*p (2*i+1)) :=
      prod_lt_prod_of_nonempty₀ (fun _ _ => Nat.mul_pos hx hx)
        (fun i hi => hpair i (mem_range.mp hi)) ⟨0,mem_range.mpr hr⟩
    _ = _ := by rw [prod_mul_distrib,prod_mul_distrib]; simp

/-- Exact equality of the shifted even-index product on a cyclic list. -/
theorem even_product_shift {r : ℕ} (p : ℕ→ℕ) (h0 : 0<p 0) (hc : p (2*r)=p 0) :
    (∏ i∈range r, p (2*(i+1))) = ∏ i∈range r, p (2*i) := by
  let f := fun i : ℕ => p (2*i)
  have h₁ := prod_range_succ f r
  have h₂ := prod_range_succ' f r
  have he := h₂.symm.trans h₁
  dsimp [f] at he
  rw [hc] at he
  simp only [Nat.mul_zero] at he
  exact mul_right_cancel₀ (show p 0≠0 by omega) he

/-- Exact parity of each cofactor: the two incident high primes are odd. -/
theorem Packet.cofactor_parity {X n m : ℕ} (C : Packet X n m)
    (hx : 1300≤X) (hm : 3≤m) {i : ℕ} (hi : i<m) :
    C.k i%2=(n-C.a i)%2 := by
  have odd_label (j : ℕ) (hj : j≤m) : C.p j%2=1 := by
    by_cases h : j<m
    · obtain ⟨v,hv⟩ := (C.high j h).1.1.odd_of_ne_two (by have := (C.high j h).2; omega)
      omega
    · rw [show j=m by omega,C.p_closed]
      obtain ⟨v,hv⟩ := (C.high 0 (by omega)).1.1.odd_of_ne_two (by have := (C.high 0 (by omega)).2; omega)
      omega
  rw [C.factor i hi,Nat.mul_mod,odd_label (i+1) (by omega),mul_one,Nat.mod_mod,
    Nat.mul_mod,odd_label i (by omega),mul_one,Nat.mod_mod]

/-- The alternating cofactor products of an even upper-half cycle are
necessarily different because they have opposite parities. -/
theorem Packet.alternating_cofactors_ne {X n r : ℕ} (C : Packet X n (2*r))
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X) (hm : 3≤2*r) :
    (∏ i∈range r, C.k (2*i)) ≠ ∏ i∈range r, C.k (2*i+1) := by
  have hw := parity_walk (fun i => n-C.a i) (2*r) (fun i hi => C.step_parity hx hn hm hi)
  have heven (i : ℕ) (hi : i<r) : C.k (2*i)%2=(n-C.a 0)%2 := by
    rw [C.cofactor_parity hx hm (show 2*i<2*r by omega),hw (2*i) (by omega)]
    omega
  have hodd (i : ℕ) (hi : i<r) : C.k (2*i+1)%2=(n-C.a 0+1)%2 := by
    rw [C.cofactor_parity hx hm (show 2*i+1<2*r by omega),hw (2*i+1) (by omega)]
    omega
  have h₁ := prod_mod_two r (fun i => C.k (2*i)) ((n-C.a 0)%2) (by omega) (by omega) heven
  have h₂ := prod_mod_two r (fun i => C.k (2*i+1)) ((n-C.a 0+1)%2) (by omega) (by omega) hodd
  intro heq
  rw [heq] at h₁
  omega

/-- Actual even cycle products differ by at least the product of all
distinct prime labels. -/
theorem Packet.prime_product_le_difference {X n s : ℕ} (C : Packet X n (2*(s+1)))
    (hx : 1300≤X) (hn : 2*X*X≤n ∧ n≤4*X*X) (hm : 3≤2*(s+1)) :
    (∏ i∈range (s+1), C.p (2*i))*(∏ i∈range (s+1), C.p (2*i+1)) ≤
      (s+1)*X*n^s := by
  let r := s+1
  let E := ∏ i∈range r, C.p (2*i)
  let O := ∏ i∈range r, C.p (2*i+1)
  let Q := E*O
  let A := ∏ i∈range r, C.k (2*i)
  let B := ∏ i∈range r, C.k (2*i+1)
  let F := ∏ i∈range r, n-C.a (2*i)
  let G := ∏ i∈range r, n-C.a (2*i+1)
  have hne : A≠B := C.alternating_cofactors_ne hx hn hm
  have hshift := even_product_shift C.p (C.high 0 (by omega)).1.1.pos C.p_closed
  have he : F=A*Q := by
    dsimp [F,A,Q,E,O]
    calc
      _ = ∏ i∈range r, C.k (2*i)*C.p (2*i)*C.p (2*i+1) := by
        apply prod_congr rfl
        intro i hi
        exact C.factor _ (by have := mem_range.mp hi; omega)
      _ = _ := by rw [prod_mul_distrib,prod_mul_distrib]; ring
  have ho : G=B*Q := by
    dsimp [G,B,Q,E,O]
    calc
      _ = ∏ i∈range r, C.k (2*i+1)*C.p (2*i+1)*C.p (2*(i+1)) := by
        apply prod_congr rfl
        intro i hi
        rw [show 2*(i+1)=2*i+1+1 by omega]
        exact C.factor _ (by have := mem_range.mp hi; omega)
      _ = _ := by rw [prod_mul_distrib,prod_mul_distrib,hshift]; ring
  have hdiff (i : ℕ) (hi : i<r) :
      n-C.a (2*i)≤n-C.a (2*i+1)+X ∧ n-C.a (2*i+1)≤n-C.a (2*i)+X := by
    have h₁ := C.shell (2*i) (by omega)
    have h₂ := C.shell (2*i+1) (by omega)
    unfold Shell at h₁ h₂
    omega
  have hFG : F≤G+r*X*n^s :=
    prod_short_difference s X n (fun i => n-C.a (2*i)) (fun i => n-C.a (2*i+1))
      (fun i hi => ⟨Nat.sub_le ..,Nat.sub_le ..,(hdiff i hi).1⟩)
  have hGF : G≤F+r*X*n^s :=
    prod_short_difference s X n (fun i => n-C.a (2*i+1)) (fun i => n-C.a (2*i))
      (fun i hi => ⟨Nat.sub_le ..,Nat.sub_le ..,(hdiff i hi).2⟩)
  change Q≤r*X*n^s
  rw [he,ho] at hFG hGF
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hm' := Nat.mul_le_mul_right Q (show A+1≤B by omega)
    nlinarith only [hm',hGF]
  · have hm' := Nat.mul_le_mul_right Q (show B+1≤A by omega)
    nlinarith only [hm',hFG]

/-- Actual upper-half cycles of length 2(s+1) force this strict bound
on X; equivalently an even cycle of size 2r needs 4X<r·16^r. -/
theorem upper_even_cycle_bound {X n s : ℕ} (hx : 1300≤X)
    (hn : 2*X*X≤n ∧ n≤4*X*X) (hm : 3≤2*(s+1))
    (hc : RawUpperCycle X n (2*(s+1))) : X<(s+1)*4*16^s := by
  obtain ⟨C⟩ := packet_of_cycle hx hn hm hc
  let r := s+1
  let Q := (∏ i∈range r, C.p (2*i))*(∏ i∈range r, C.p (2*i+1))
  have hQ : Q≤r*X*n^s := C.prime_product_le_difference hx hn hm
  have hlo : (X*X)^r < 4^r*Q :=
    upper_prime_product C.p (by omega) (by omega) (fun i hi => (C.high i hi).2)
  have hpow : n^s≤(4*X*X)^s := Nat.pow_le_pow_left hn.2 s
  have hhi : (X*X)^(s+1) < 4^(s+1)*((s+1)*X*(4*X*X)^s) := by
    calc
      _ < 4^r*Q := hlo
      _ ≤ 4^r*(r*X*n^s) := Nat.mul_le_mul_left _ hQ
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (r*X) hpow)
  have hleft : (X*X)^(s+1)=X*(X*(X*X)^s) := by rw [pow_succ]; ring
  have hright : 4^(s+1)*((s+1)*X*(4*X*X)^s) =
      ((s+1)*4*16^s)*(X*(X*X)^s) := by
    rw [pow_succ (4:ℕ) s,show 4*X*X=4*(X*X) by ring,mul_pow]
    have h16 : (16:ℕ)^s=4^s*4^s := by rw [←mul_pow]; norm_num
    rw [h16]
    ring
  rw [hleft,hright] at hhi
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_right (X*(X*X)^s) h)) hhi

/-- In particular, no actual upper-half six-cycle in a sufficiently
wide square-scale shell. -/
theorem upper_half_no_six {X n : ℕ} (hx : 3072≤X) (hn : 2*X*X≤n ∧ n≤4*X*X) :
    ¬ RawUpperCycle X n 6 := by
  intro h
  have hb := upper_even_cycle_bound (s := 2) (by omega) hn (by decide) h
  norm_num at hb
  omega

end Upper
end HighBlockerCycle

#print axioms HighBlockerCycle.Upper.packet_of_cycle
#print axioms HighBlockerCycle.Upper.Packet.left_dvd
#print axioms HighBlockerCycle.Upper.Packet.right_dvd
#print axioms HighBlockerCycle.Upper.Packet.adjacent_distinct
#print axioms HighBlockerCycle.Upper.gap_eq_label
#print axioms HighBlockerCycle.Upper.shell_hit_parity
#print axioms HighBlockerCycle.Upper.Packet.step_parity
#print axioms HighBlockerCycle.Upper.parity_walk
#print axioms HighBlockerCycle.Upper.upper_cycle_even
#print axioms HighBlockerCycle.Upper.prod_mod_two
#print axioms HighBlockerCycle.Upper.prod_short_difference
#print axioms HighBlockerCycle.Upper.upper_prime_product
#print axioms HighBlockerCycle.Upper.even_product_shift
#print axioms HighBlockerCycle.Upper.Packet.cofactor_parity
#print axioms HighBlockerCycle.Upper.Packet.alternating_cofactors_ne
#print axioms HighBlockerCycle.Upper.Packet.prime_product_le_difference
#print axioms HighBlockerCycle.Upper.upper_even_cycle_bound
#print axioms HighBlockerCycle.Upper.upper_half_no_six
