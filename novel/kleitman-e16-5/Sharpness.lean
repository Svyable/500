/- Copyright (c) 2026 Svyable. Released under Apache-2.0. -/
import StabilityBridge

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace KleitmanE165Cert

def star (B h m : Nat) : Bool :=
  decide (wt m = 4) && decide (m &&& B = 0) && m.testBit h

def repair (B h : Nat) : List Nat := B :: P.filter (fun m => !(star B h m))

theorem star_repair_no5 (B h : Nat) (hB : wt B = 3) (hh : h < 16)
    (hbit : B.testBit h = false) : No5 (repair B h) := by
  intro a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde
    nab nac nad nae nbc nbd nbe ncd nce nde
  have hsum : wt (a ||| b ||| c ||| d ||| e) =
      wt a + wt b + wt c + wt d + wt e := by
    rw [wt_or_of_disj
        (disj_or_left (disj_or_left (disj_or_left hae hbe) hce) hde),
      wt_or_of_disj (disj_or_left (disj_or_left had hbd) hcd),
      wt_or_of_disj (disj_or_left hac hbc), wt_or_of_disj hab]
  have hle := wt_le_19 (a ||| b ||| c ||| d ||| e)
  have bounds : ∀ x ∈ repair B h, 3 ≤ wt x ∧ (x ≠ B → 4 ≤ wt x) := by
    intro x hx
    simp only [repair,List.mem_cons,List.mem_filter] at hx
    rcases hx with rfl | ⟨hm,_⟩
    · exact ⟨by omega,fun hn => False.elim (hn rfl)⟩
    · have hw := (mem_P hm).2
      exact ⟨by omega,fun _ => hw⟩
  have hA := bounds a ha
  have hC := bounds b hb
  have hD := bounds c hc
  have hE := bounds d hd
  have hF := bounds e he
  have hthere : a = B ∨ b = B ∨ c = B ∨ d = B ∨ e = B := by
    by_cases h1 : a = B
    · exact Or.inl h1
    by_cases h2 : b = B
    · exact Or.inr (Or.inl h2)
    by_cases h3 : c = B
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : d = B
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    by_cases h5 : e = B
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    have := hA.2 h1
    have := hC.2 h2
    have := hD.2 h3
    have := hE.2 h4
    have := hF.2 h5
    omega
  have no_bit : ∀ x ∈ repair B h, x ≠ B → Disj x B → wt x = 4 →
      x.testBit h = false := by
    intro x hx hn hdis hw
    simp only [repair,List.mem_cons,List.mem_filter] at hx
    rcases hx with he | ⟨hm,hstar⟩
    · exact False.elim (hn he)
    · unfold Disj at hdis
      simp [star,hw,hdis] at hstar
      exact hstar
  have symm : ∀ x y, Disj x y → Disj y x := by
    intro x y hh
    unfold Disj at hh ⊢
    rwa [Nat.and_comm]
  have all_bit : a.testBit h = false ∧ b.testBit h = false ∧ c.testBit h = false ∧
      d.testBit h = false ∧ e.testBit h = false := by
    rcases hthere with h1 | h2 | h3 | h4 | h5
    · subst a
      have w1 := hC.2 (Ne.symm nab)
      have w2 := hD.2 (Ne.symm nac)
      have w3 := hE.2 (Ne.symm nad)
      have w4 := hF.2 (Ne.symm nae)
      exact ⟨hbit,no_bit b hb (Ne.symm nab) (symm _ _ hab) (by omega),
        no_bit c hc (Ne.symm nac) (symm _ _ hac) (by omega),
        no_bit d hd (Ne.symm nad) (symm _ _ had) (by omega),
        no_bit e he (Ne.symm nae) (symm _ _ hae) (by omega)⟩
    · subst b
      have w1 := hA.2 nab
      have w2 := hD.2 (Ne.symm nbc)
      have w3 := hE.2 (Ne.symm nbd)
      have w4 := hF.2 (Ne.symm nbe)
      exact ⟨no_bit a ha nab hab (by omega), hbit,
        no_bit c hc (Ne.symm nbc) (symm _ _ hbc) (by omega),
        no_bit d hd (Ne.symm nbd) (symm _ _ hbd) (by omega),
        no_bit e he (Ne.symm nbe) (symm _ _ hbe) (by omega)⟩
    · subst c
      have w1 := hA.2 nac
      have w2 := hC.2 nbc
      have w3 := hE.2 (Ne.symm ncd)
      have w4 := hF.2 (Ne.symm nce)
      exact ⟨no_bit a ha nac hac (by omega),no_bit b hb nbc hbc (by omega),hbit,
        no_bit d hd (Ne.symm ncd) (symm _ _ hcd) (by omega),
        no_bit e he (Ne.symm nce) (symm _ _ hce) (by omega)⟩
    · subst d
      have w1 := hA.2 nad
      have w2 := hC.2 nbd
      have w3 := hD.2 ncd
      have w4 := hF.2 (Ne.symm nde)
      exact ⟨no_bit a ha nad had (by omega),no_bit b hb nbd hbd (by omega),
        no_bit c hc ncd hcd (by omega),hbit,
        no_bit e he (Ne.symm nde) (symm _ _ hde) (by omega)⟩
    · subst e
      have w1 := hA.2 nae
      have w2 := hC.2 nbe
      have w3 := hD.2 nce
      have w4 := hE.2 nde
      exact ⟨no_bit a ha nae hae (by omega),no_bit b hb nbe hbe (by omega),
        no_bit c hc nce hce (by omega),no_bit d hd nde hde (by omega),hbit⟩
  let u := a ||| b ||| c ||| d ||| e
  have hu : u.testBit h = false := by simp [u,Nat.testBit_or,all_bit.1,all_bit.2.1,all_bit.2.2.1,all_bit.2.2.2.1,all_bit.2.2.2.2]
  have hdis : Disj u (2^h) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
    by_cases heq : h = j
    · subst j
      simp [hu]
    · simp [heq]
  have hwt : 0 < wt (2^h) := by
    unfold wt
    have hm : h ∈ (List.range 16).filter (fun k => Nat.testBit (2^h) k) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hh,Nat.testBit_two_pow_self⟩
    have hp := List.length_pos_of_mem hm
    change 0 < pc (2^h) at hp
    omega
  have hupper := wt_le_19 (u ||| 2^h)
  rw [wt_or_of_disj hdis] at hupper
  have hlow : 19 ≤ wt u := by
    change 19 ≤ wt (a ||| b ||| c ||| d ||| e)
    rw [hsum]
    rcases hthere with h1|h2|h3|h4|h5
    · subst a
      have := hC.2 (Ne.symm nab)
      have := hD.2 (Ne.symm nac)
      have := hE.2 (Ne.symm nad)
      have := hF.2 (Ne.symm nae)
      omega
    · subst b
      have := hA.2 nab
      have := hD.2 (Ne.symm nbc)
      have := hE.2 (Ne.symm nbd)
      have := hF.2 (Ne.symm nbe)
      omega
    · subst c
      have := hA.2 nac
      have := hC.2 nbc
      have := hE.2 (Ne.symm ncd)
      have := hF.2 (Ne.symm nce)
      omega
    · subst d
      have := hA.2 nad
      have := hC.2 nbd
      have := hD.2 ncd
      have := hF.2 (Ne.symm nde)
      omega
    · subst e
      have := hA.2 nae
      have := hC.2 nbe
      have := hD.2 nce
      have := hE.2 nde
      omega
  omega

#print axioms star_repair_no5
end KleitmanE165Cert

