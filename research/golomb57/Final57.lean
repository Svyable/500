import DisjointGolombRulersRefutation.Witness57Half
import DisjointGolombRulersRefutation.CertifiedHalf.M0L52
import DisjointGolombRulersRefutation.CertifiedHalf.M0L53
import DisjointGolombRulersRefutation.CertifiedHalf.M0L54
import DisjointGolombRulersRefutation.CertifiedHalf.M11L55
import DisjointGolombRulersRefutation.CertifiedHalf.M11L56
import DisjointGolombRulersRefutation.CertifiedHalf.M11L57
import DisjointGolombRulersRefutation.CertifiedHalf.M11L60
namespace DisjointGolombRulersRefutation
open Finset

theorem witness57_no_ten : ¬ HasDGRIn 1 10 witness57 :=
  not_hasDGRIn_witness57_half M0L52_ok M0L53_ok M0L54_ok M11L55_ok M11L56_ok M11L57_ok M11L60_ok

/-- If N has the universal 10-mark property, it is at least 58.
This gives the stronger lower bound on Y(1,10), without assuming its existence. -/
theorem universal_golomb_ten_ge58 (N : ℕ)
    (h : ∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn 1 10 A) :
    58 ≤ N := by
  by_contra hn
  have hN : N ≤ witness57.card := by rw [witness57_card]; omega
  obtain ⟨A,hsub,hcard⟩ := exists_subset_card_eq hN
  apply witness57_no_ten
  exact hasDGRIn_mono hsub (h A hcard (fun a ha => (witness57_mem (hsub ha)).1))

#print axioms witness57_no_ten
#print axioms universal_golomb_ten_ge58
end DisjointGolombRulersRefutation
