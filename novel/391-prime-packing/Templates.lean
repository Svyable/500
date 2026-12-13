import Square

/-!
Templates that tolerate a positive fraction of deletions for every fixed
admissible pattern. Neither the templates nor their property refers to a
particular target set of integers.
-/
namespace PrimePatterns.Selection
open Finset
open scoped Classical

noncomputable def toll (A : Finset ℕ) (bad : ℕ → Prop) : ℕ :=
  (A.filter bad).card

def BlocksAll (H : Finset ℕ) (bad : ℕ → Prop) : Prop :=
  ∀ z : ℕ, ∃ a ∈ H, bad (z+a)

def Positive (A : Finset ℕ) : Prop := Admissible A ∧ ∀ a ∈ A, 1 ≤ a

private theorem empty_positive : Positive ∅ := by
  exact ⟨fun _ hp => ⟨0,hp.pos,by simp⟩,by simp⟩

private theorem residues {A : Finset ℕ} (ha : Admissible A) :
    ∃ r : ℕ → ℕ, ∀ p : ℕ, p.Prime → Avoids A p (r p) := by
  have h (p : ℕ) : ∃ a, p.Prime → Avoids A p a := by
    by_cases hp : p.Prime
    · obtain ⟨a,hh⟩ := ha p hp
      exact ⟨a,fun _ => hh⟩
    · exact ⟨0,fun h => False.elim (hp h)⟩
  exact Classical.axiomOfChoice h

/-- Append a translated block, aligning the two systems of omitted residues. -/
theorem append_block {A B : Finset ℕ} (ha : Positive A) (hb : Admissible B) :
    ∃ (C : Finset ℕ) (v : ℕ), Positive C ∧ C.card = A.card+B.card ∧
      ∀ bad, toll C bad = toll A bad + toll B (fun a => bad (v+a)) := by
  obtain ⟨a,ha'⟩ := residues ha.1
  obtain ⟨b,hb'⟩ := residues hb
  let k := A.card+B.card
  let P := primes k
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  let f := fun p => a p + p - b p
  let z := Nat.chineseRemainderOfFinset f id P (fun p h => (hp p h).ne_zero)
    (fun p h q hq hn => (Nat.coprime_primes (hp p h) (hp q hq)).mpr hn)
  let v := z.val + (A.sup id + 1)*k.factorial
  have hv : A.sup id < v := by
    have := Nat.le_mul_of_pos_right (A.sup id + 1) (Nat.factorial_pos k)
    unfold v
    omega
  let D := B.image (v + ·)
  have hd (y) (h : y ∈ D) : A.sup id < y := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    omega
  have dis : Disjoint A D := by
    apply disjoint_left.mpr
    exact fun y hy h => (hd y h).not_ge (le_sup (f := id) hy)
  have inj : Function.Injective (v + ·) := fun _ _ => Nat.add_left_cancel
  have hc : (A ∪ D).card = k := by rw [card_union_of_disjoint dis, card_image_of_injective _ inj]
  refine ⟨A ∪ D,v,⟨?_,?_⟩,hc,?_⟩
  · intro p hpr
    by_cases hle : p ≤ k
    · have h : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hpr⟩
      have hm : v ≡ f p [MOD p] := by
        have h0 : (A.sup id + 1)*k.factorial ≡ 0 [MOD p] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_factorial hpr.pos hle) _)
        exact (show z.val ≡ f p [MOD p] from z.property p h).add h0
      have he : v + b p ≡ a p [MOD p] := by
        refine (hm.add_right (b p)).trans ?_
        have ht := (hb' p hpr).1
        rw [show f p + b p = a p + p by unfold f; omega]
        exact Nat.add_mod_right _ _
      refine ⟨a p,(ha' p hpr).1,?_⟩
      intro u hu
      rcases mem_union.mp hu with h1 | h2
      · exact (ha' p hpr).2 u h1
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
      intro hhit
      have hh : v+y ≡ a p [MOD p] := Eq.trans hhit (Nat.mod_eq_of_lt (ha' p hpr).1).symm
      have hy' : y ≡ b p [MOD p] := Nat.ModEq.add_left_cancel' v (hh.trans he.symm)
      exact (hb' p hpr).2 y hy (Eq.trans hy' (Nat.mod_eq_of_lt (hb' p hpr).1))
    · exact large_prime (by omega)
  · intro u hu
    rcases mem_union.mp hu with h | h
    · exact ha.2 u h
    have := hd u h
    omega
  · intro bad
    have he : D.filter bad = (B.filter (fun u => bad (v+u))).image (v + ·) := by
      ext u
      simp only [mem_filter, mem_image, D]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,h⟩
        exact ⟨y,⟨hy,h⟩,rfl⟩
      · rintro ⟨y,⟨hy,h⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩,h⟩
    unfold toll
    rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
      he,card_image_of_injective _ inj]


private theorem repeat_block {A : Finset ℕ} (ha : Admissible A) (m : ℕ) :
    ∃ C : Finset ℕ, Positive C ∧ C.card = m*A.card ∧
      ∀ H q, (∀ bad, BlocksAll H bad → q ≤ toll A bad) →
        ∀ bad, BlocksAll H bad → m*q ≤ toll C bad := by
  induction m with
  | zero => exact ⟨∅,empty_positive,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨B,hB,hc,hits⟩ := ih
    obtain ⟨C,v,hC,hc',he⟩ := append_block hB ha
    refine ⟨C,hC,by rw [hc',hc,Nat.succ_mul],?_⟩
    intro H q hq bad hb
    rw [he,Nat.succ_mul]
    refine Nat.add_le_add (hits H q hq bad hb) (hq _ ?_)
    intro z
    simpa only [Nat.add_assoc] using hb (v+z)

private theorem catalogue (n : ℕ) (F : Finset (Finset ℕ))
    (hf : ∀ H ∈ F, Admissible H ∧ H ⊆ range n) :
    ∃ C : Finset ℕ, Positive C ∧ C.card ≤ F.card*n ∧
      ∀ H ∈ F, ∀ bad, BlocksAll H bad → 1 ≤ toll C bad := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,empty_positive,by simp,by simp⟩
  | @insert H F h ih =>
    obtain ⟨A,ha,hc,hits⟩ := ih (fun _ h => hf _ (mem_insert_of_mem h))
    obtain ⟨hH,hsub⟩ := hf H (mem_insert_self _ _)
    obtain ⟨C,v,hC,hc',he⟩ := append_block ha hH
    refine ⟨C,hC,?_,?_⟩
    · rw [hc',card_insert_of_notMem h,Nat.succ_mul]
      exact Nat.add_le_add hc ((card_le_card hsub).trans (card_range _).le)
    intro J hj bad hb
    rw [he]
    rcases mem_insert.mp hj with rfl | hj
    · obtain ⟨a,ham,hbad⟩ := hb v
      apply le_trans _ (Nat.le_add_left _ _)
      exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ham,hbad⟩⟩
    · exact (hits _ hj bad hb).trans (Nat.le_add_right _ _)

def Template (n : ℕ) (A : Finset ℕ) : Prop :=
  Positive A ∧ 0 < A.card ∧ A.card + 4^n ≤ 2*8^n ∧
    ∀ r ≤ n, ∀ H ⊆ range r, Admissible H →
      ∀ bad, BlocksAll H bad → 8^(n-r) ≤ toll A bad

/-- At level n every pattern in the first r positions, r ≤ n, still
requires at least 8^(n-r) deletions to destroy all of its translates. -/
theorem templates (n : ℕ) : ∃ A, Template n A := by
  induction n with
  | zero =>
    refine ⟨{1},⟨fun p hp => large_prime (by simpa using hp.one_lt),by simp⟩,
      by simp,by simp,?_⟩
    intro r hr H hsub _ bad hb
    obtain ⟨a,ham,_⟩ := hb 0
    have := mem_range.mp (hsub ham)
    omega
  | succ n ih =>
    obtain ⟨A,hA,hpos,hc,hits⟩ := ih
    obtain ⟨B,hB,hb,hb'⟩ := repeat_block hA.1 8
    let F := (range (n+1)).powerset.filter Admissible
    obtain ⟨D,hD,hd,hd'⟩ := catalogue (n+1) F (fun _ h =>
      ⟨(mem_filter.mp h).2,mem_powerset.mp (mem_filter.mp h).1⟩)
    obtain ⟨C,v,hC,he,hv⟩ := append_block hB hD.1
    refine ⟨C,hC,by omega,?_,?_⟩
    · have hf : F.card ≤ 2^(n+1) := by
        exact (card_le_card (filter_subset Admissible (range (n+1)).powerset)).trans
          (by rw [card_powerset,card_range])
      have hd2 : D.card ≤ 4^(n+1) := by
        refine hd.trans ((Nat.mul_le_mul hf Nat.lt_two_pow_self.le).trans ?_)
        rw [← Nat.mul_pow]
      rw [Nat.pow_succ] at hd2
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
    intro r hr H hsub ha bad hbad
    rw [hv]
    by_cases hr' : r ≤ n
    · rw [show n+1-r = n-r+1 by omega,Nat.pow_succ,Nat.mul_comm]
      exact (hb' H _ (hits r hr' H hsub ha) bad hbad).trans (Nat.le_add_right _ _)
    · have hr'' : r = n+1 := by omega
      subst r
      rw [Nat.sub_self,Nat.pow_zero]
      refine le_trans (hd' H (mem_filter.mpr ⟨mem_powerset.mpr hsub,ha⟩) _ ?_)
        (Nat.le_add_left _ _)
      intro z
      simpa only [Nat.add_assoc] using hbad (v+z)

end PrimePatterns.Selection
