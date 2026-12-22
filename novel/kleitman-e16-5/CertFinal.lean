import CertMain
import CertValid
import CertCoeff0
import CertCoeff1
import CertCoeff2
import CertCoeff3
import CertCoeff4
import CertCoeff5
import CertCoeff6
import CertCoeff7
import CertCoeff8
import CertCoeff9
import CertCoeff10
import CertCoeff11
import CertCoeff12
import CertCoeff13
import CertCoeff14
import CertCoeff15

namespace KleitmanE165Cert

theorem coeff_ok : coeffCheck 10000 = true := by
  simp only [coeffCheck, coeffCheckRange]
  have h0 : coeffCheckAux 10000 coeffTree 0 4096 = true :=
    coeff_range_0
  have h1 : coeffCheckAux 10000 coeffTree 4096 4096 = true :=
    coeff_range_1
  have h2 : coeffCheckAux 10000 coeffTree 8192 4096 = true :=
    coeff_range_2
  have h3 : coeffCheckAux 10000 coeffTree 12288 4096 = true :=
    coeff_range_3
  have h4 : coeffCheckAux 10000 coeffTree 16384 4096 = true :=
    coeff_range_4
  have h5 : coeffCheckAux 10000 coeffTree 20480 4096 = true :=
    coeff_range_5
  have h6 : coeffCheckAux 10000 coeffTree 24576 4096 = true :=
    coeff_range_6
  have h7 : coeffCheckAux 10000 coeffTree 28672 4096 = true :=
    coeff_range_7
  have h8 : coeffCheckAux 10000 coeffTree 32768 4096 = true :=
    coeff_range_8
  have h9 : coeffCheckAux 10000 coeffTree 36864 4096 = true :=
    coeff_range_9
  have h10 : coeffCheckAux 10000 coeffTree 40960 4096 = true :=
    coeff_range_10
  have h11 : coeffCheckAux 10000 coeffTree 45056 4096 = true :=
    coeff_range_11
  have h12 : coeffCheckAux 10000 coeffTree 49152 4096 = true :=
    coeff_range_12
  have h13 : coeffCheckAux 10000 coeffTree 53248 4096 = true :=
    coeff_range_13
  have h14 : coeffCheckAux 10000 coeffTree 57344 4096 = true :=
    coeff_range_14
  have h15 : coeffCheckAux 10000 coeffTree 61440 4096 = true :=
    coeff_range_15
  rw [show (65536 : Nat) = 4096 + 61440 from rfl,
    coeffCheckAux_append 10000 coeffTree 0 4096 61440,
    h0]
  simp only [Bool.true_and]
  rw [show (61440 : Nat) = 4096 + 57344 from rfl,
    coeffCheckAux_append 10000 coeffTree 4096 4096 57344,
    h1]
  simp only [Bool.true_and]
  rw [show (57344 : Nat) = 4096 + 53248 from rfl,
    coeffCheckAux_append 10000 coeffTree 8192 4096 53248,
    h2]
  simp only [Bool.true_and]
  rw [show (53248 : Nat) = 4096 + 49152 from rfl,
    coeffCheckAux_append 10000 coeffTree 12288 4096 49152,
    h3]
  simp only [Bool.true_and]
  rw [show (49152 : Nat) = 4096 + 45056 from rfl,
    coeffCheckAux_append 10000 coeffTree 16384 4096 45056,
    h4]
  simp only [Bool.true_and]
  rw [show (45056 : Nat) = 4096 + 40960 from rfl,
    coeffCheckAux_append 10000 coeffTree 20480 4096 40960,
    h5]
  simp only [Bool.true_and]
  rw [show (40960 : Nat) = 4096 + 36864 from rfl,
    coeffCheckAux_append 10000 coeffTree 24576 4096 36864,
    h6]
  simp only [Bool.true_and]
  rw [show (36864 : Nat) = 4096 + 32768 from rfl,
    coeffCheckAux_append 10000 coeffTree 28672 4096 32768,
    h7]
  simp only [Bool.true_and]
  rw [show (32768 : Nat) = 4096 + 28672 from rfl,
    coeffCheckAux_append 10000 coeffTree 32768 4096 28672,
    h8]
  simp only [Bool.true_and]
  rw [show (28672 : Nat) = 4096 + 24576 from rfl,
    coeffCheckAux_append 10000 coeffTree 36864 4096 24576,
    h9]
  simp only [Bool.true_and]
  rw [show (24576 : Nat) = 4096 + 20480 from rfl,
    coeffCheckAux_append 10000 coeffTree 40960 4096 20480,
    h10]
  simp only [Bool.true_and]
  rw [show (20480 : Nat) = 4096 + 16384 from rfl,
    coeffCheckAux_append 10000 coeffTree 45056 4096 16384,
    h11]
  simp only [Bool.true_and]
  rw [show (16384 : Nat) = 4096 + 12288 from rfl,
    coeffCheckAux_append 10000 coeffTree 49152 4096 12288,
    h12]
  simp only [Bool.true_and]
  rw [show (12288 : Nat) = 4096 + 8192 from rfl,
    coeffCheckAux_append 10000 coeffTree 53248 4096 8192,
    h13]
  simp only [Bool.true_and]
  rw [show (8192 : Nat) = 4096 + 4096 from rfl,
    coeffCheckAux_append 10000 coeffTree 57344 4096 4096,
    h14]
  simp only [Bool.true_and]
  exact h15

/-- e(16,5) = 65116: every family of subsets of a 16-set with no 5
pairwise disjoint members has at most 65116 members, and P attains it.
Certificate: cert.json (6755 rows, D = 10000), checked exactly by
check_cert.py and by kernel decide in CertValid/CertCoeff0-15. -/
theorem e16_5 : (∀ F : List Nat, F.Nodup → (∀ m ∈ F, m < 65536) →
      No5 F → F.length ≤ 65116) ∧
    ∃ F : List Nat, F.Nodup ∧ (∀ m ∈ F, m < 65536) ∧ No5 F ∧
      F.length = 65116 :=
  e16_5_of_checks (by decide) valid_ok coeff_ok rhs_ok

end KleitmanE165Cert

#print axioms KleitmanE165Cert.e16_5
