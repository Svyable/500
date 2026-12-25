import Mixed12ActualReplay

namespace Tyler650.Mixed12
open Finset

theorem natDoubleAt_real {x : ℝ} {N d : ℕ} {S Pool : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈Pool ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (hd : d∈S) (h : Tyler650.Mixed13.NatDoubleAt x N Pool d) :
    Tyler650.Mixed13.ActualDouble x N (Pool.image (fun n : ℕ => (n:ℝ))) (d:ℝ) := by
  obtain ⟨a,ha,b,hb,hda,hdb,hgap,hlo,hhi,hsize⟩ := h
  refine ⟨0,Tyler650.castNatRow Pool d,(a:ℝ),(b:ℝ),Tyler650.castNatRow_full hx hd steps marks,?_,?_,?_,hlo,hhi,?_,
    Tyler650.castNatRow_subset Pool d⟩
  · rw [Tyler650.castNatRow_card]; exact hsize
  · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hda⟩,rfl⟩
  · exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hdb⟩,rfl⟩
  · have h' : (a:ℝ)+d=b := by exact_mod_cast hgap
    linarith

theorem nat_window_12_single_three_double_no_profile (HT : ClosedTable)
    {x : ℝ} {N d1 d2 d3 : ℕ} {S Pool T : Finset ℕ}
    (hx : 1≤x) (steps : ∀ f∈S, 0<f ∧ f≤N)
    (marks : ∀ m : ℕ, m∈Pool ↔ x<(m:ℝ) ∧ (m:ℝ)<x+3*(N:ℝ) ∧ ∃ f∈S, f∣m)
    (hL : (Pool.filter fun a : ℕ => (a:ℝ)≤x+N).card=4)
    (hM : (Pool.filter fun b : ℕ => x+N<(b:ℝ) ∧ (b:ℝ)≤x+2*N).card=7)
    (hR : (Pool.filter fun c : ℕ => x+2*N<(c:ℝ)).card=4)
    (h12 : T.card=12) (hSingle : ∀ d∈T, Tyler650.Mixed13.NatSingleAt x N Pool d)
    (hdS1 : d1∈S) (hdS2 : d2∈S) (hdS3 : d3∈S)
    (hD1 : Tyler650.Mixed13.NatDoubleAt x N Pool d1)
    (hD2 : Tyler650.Mixed13.NatDoubleAt x N Pool d2)
    (hD3 : Tyler650.Mixed13.NatDoubleAt x N Pool d3)
    (h12d : d1≠d2) (h13d : d1≠d3) (h23d : d2≠d3)
    (hd1 : d1∉T) (hd2 : d2∉T) (hd3 : d3∉T) : False := by
  classical
  let A := Pool.image (fun n : ℕ => (n:ℝ))
  let B := T.image (fun n : ℕ => (n:ℝ))
  have hL' : (A.filter fun a => a≤x+N).card=4 := by
    change ((Pool.image (fun n : ℕ => (n:ℝ))).filter _).card=4
    rw [Tyler650.Mixed13.nat_cast_filter_card]
    exact hL
  have hM' : (A.filter fun b => x+N<b ∧ b≤x+2*N).card=7 := by
    change ((Pool.image (fun n : ℕ => (n:ℝ))).filter _).card=7
    rw [Tyler650.Mixed13.nat_cast_filter_card]
    exact hM
  have hR' : (A.filter fun c => x+2*N<c).card=4 := by
    change ((Pool.image (fun n : ℕ => (n:ℝ))).filter _).card=4
    rw [Tyler650.Mixed13.nat_cast_filter_card]
    exact hR
  have hB : B.card=12 := by
    have he : B.card=T.card := card_image_of_injective _ (by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h)
    omega
  have hmem (a : ℕ) (ha : a∈Pool) : (a:ℝ)∈A := mem_image.mpr ⟨a,ha,rfl⟩
  have hSingle' : ∀ d∈B, ∃ b∈A, x+N<b ∧ b≤x+2*N ∧
      b-d∈A ∧ b-d≤x+N ∧ b+d∈A ∧ x+2*N<b+d := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    obtain ⟨b,hb,hjle,hlo,hhi,hLmem,hLhi,hRmem,hRlo⟩ := hSingle j hj
    have hc : ((b-j:ℕ):ℝ)=(b:ℝ)-j := Nat.cast_sub hjle
    have hc' : ((b+j:ℕ):ℝ)=(b:ℝ)+j := Nat.cast_add _ _
    refine ⟨(b:ℝ),hmem b hb,hlo,hhi,?_,?_,?_,?_⟩
    · rw [←hc]; exact hmem _ hLmem
    · rw [←hc]; exact hLhi
    · rw [←hc']; exact hmem _ hRmem
    · rw [←hc']; exact hRlo
  have hnot (d : ℕ) (hd : d∉T) : (d:ℝ)∉B := by
    intro h
    obtain ⟨e,he,hee⟩ := mem_image.mp h
    have h' : e=d := by exact_mod_cast hee
    exact hd (h' ▸ he)
  exact actual_12_single_three_double_no_profile HT hL' hM' hR' hB hSingle'
    (natDoubleAt_real hx steps marks hdS1 hD1)
    (natDoubleAt_real hx steps marks hdS2 hD2)
    (natDoubleAt_real hx steps marks hdS3 hD3)
    (by exact_mod_cast h12d) (by exact_mod_cast h13d) (by exact_mod_cast h23d)
    (hnot d1 hd1) (hnot d2 hd2) (hnot d3 hd3)

#print axioms natDoubleAt_real
#print axioms nat_window_12_single_three_double_no_profile
end Tyler650.Mixed12
