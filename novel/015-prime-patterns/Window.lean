import Patterns

/-!
A kernel-checked dense admissible tuple. Numerical input from equation (4)
of https://www.erdosproblemaday.com/report/855, reproduced by build_window.py.
No primality or residue computation from Python is assumed in a theorem.
-/
namespace PrimePatterns.Window
open Finset

def pi (n : ℕ) := ((range (n+1)).filter Nat.Prime).card

/-- Trial division is used in only one direction. -/
def passes (n : ℕ) : Bool :=
  decide (2 ≤ n) && [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53].all
    (fun d => decide (d ≤ 1 ∨ n ≤ d ∨ n % d ≠ 0))

theorem passes_of_prime {n : ℕ} (hp : n.Prime) : passes n = true := by
  unfold passes
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro d _
  simp only [decide_eq_true_eq]
  by_cases hd : n % d = 0
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  exact .inr (.inr hd)

private def upper : ℕ → ℕ
  | 0 => 0
  | n+1 => upper n + (if passes n then 1 else 0)

private theorem upper_bound (n : ℕ) : ((range n).filter Nat.Prime).card ≤ upper n := by
  induction n with
  | zero => simp [upper]
  | succ n ih =>
    rw [range_add_one, filter_insert, upper]
    by_cases hp : n.Prime
    · rw [ite_eq_left hp, card_insert_of_notMem, ite_eq_left (passes_of_prime hp)]
      · omega
      · exact fun h => notMem_range_self (mem_filter.mp h).1
    · rw [ite_eq_right hp]
      exact le_trans ih (Nat.le_add_right _ _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pi_le : pi 3159 ≤ 446 := by
  exact le_trans (upper_bound 3160) (by decide +kernel)

-- BEGIN GENERATED DATA
def offsets : List ℕ := [
  1, 3, 7, 9, 13, 21, 31, 33, 43, 49, 51, 57, 69, 73, 79, 91,
  93, 97, 99, 103, 111, 117, 129, 133, 139, 147, 153, 157, 159, 163, 177, 187,
  201, 211, 213, 217, 229, 231, 241, 243, 247, 253, 261, 267, 273, 279, 283, 289,
  301, 307, 309, 313, 321, 327, 337, 339, 343, 351, 367, 373, 379, 381, 387, 397,
  399, 421, 423, 429, 433, 439, 441, 451, 463, 471, 477, 483, 489, 493, 499, 507,
  511, 513, 517, 519, 537, 547, 549, 559, 573, 577, 591, 601, 603, 607, 619, 621,
  639, 649, 651, 657, 663, 673, 691, 693, 703, 709, 717, 723, 727, 741, 747, 757,
  763, 769, 777, 783, 793, 799, 807, 811, 813, 819, 829, 841, 847, 859, 861, 867,
  871, 873, 877, 883, 889, 891, 901, 913, 927, 931, 939, 943, 951, 957, 961, 967,
  969, 981, 987, 993, 1009, 1021, 1023, 1027, 1041, 1053, 1057, 1059, 1063, 1069, 1081, 1083,
  1087, 1099, 1111, 1113, 1119, 1123, 1143, 1147, 1149, 1167, 1171, 1177, 1179, 1189, 1191, 1197,
  1203, 1213, 1221, 1237, 1239, 1251, 1261, 1263, 1267, 1273, 1279, 1291, 1297, 1303, 1309, 1329,
  1333, 1347, 1351, 1353, 1357, 1371, 1377, 1393, 1401, 1407, 1417, 1419, 1429, 1431, 1437, 1443,
  1449, 1459, 1471, 1477, 1479, 1489, 1497, 1501, 1503, 1521, 1531, 1533, 1539, 1543, 1561, 1567,
  1569, 1581, 1591, 1603, 1609, 1611, 1627, 1633, 1639, 1641, 1647, 1653, 1657, 1671, 1681, 1683,
  1693, 1707, 1713, 1717, 1723, 1729, 1731, 1749, 1759, 1767, 1771, 1773, 1791, 1797, 1801, 1807,
  1813, 1819, 1827, 1833, 1837, 1839, 1849, 1851, 1863, 1867, 1869, 1879, 1881, 1893, 1897, 1899,
  1903, 1911, 1917, 1927, 1933, 1939, 1941, 1947, 1963, 1981, 1983, 1989, 1993, 2001, 2007, 2017,
  2023, 2029, 2037, 2047, 2049, 2053, 2061, 2067, 2071, 2073, 2077, 2079, 2089, 2103, 2109, 2113,
  2121, 2131, 2133, 2149, 2163, 2179, 2187, 2191, 2193, 2199, 2203, 2211, 2227, 2241, 2253, 2257,
  2259, 2269, 2281, 2287, 2311, 2313, 2317, 2319, 2323, 2337, 2343, 2353, 2359, 2361, 2367, 2373,
  2389, 2397, 2401, 2407, 2409, 2413, 2431, 2439, 2443, 2451, 2457, 2463, 2469, 2479, 2487, 2491,
  2493, 2497, 2509, 2511, 2523, 2529, 2539, 2541, 2553, 2563, 2571, 2577, 2581, 2583, 2593, 2599,
  2607, 2617, 2619, 2623, 2631, 2641, 2649, 2653, 2659, 2661, 2667, 2677, 2683, 2691, 2697, 2707,
  2709, 2719, 2733, 2737, 2743, 2751, 2757, 2761, 2763, 2779, 2787, 2791, 2799, 2809, 2821, 2823,
  2827, 2829, 2851, 2857, 2859, 2863, 2869, 2883, 2889, 2893, 2901, 2911, 2913, 2919, 2929, 2931,
  2941, 2953, 2959, 2967, 2971, 2973, 2983, 2991, 2997, 3003, 3019, 3037, 3043, 3051, 3057, 3061,
  3067, 3073, 3081, 3087, 3093, 3099, 3103, 3111, 3123, 3127, 3129, 3139, 3151, 3153, 3159]

def omissions : List ℕ := [
  0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 6, 0, 11, 0, 0,
  0, 2, 0, 10, 0, 0, 0, 12, 0, 0, 0, 0, 0, 5, 0, 16,
  0, 0, 0, 0, 0, 35, 0, 0, 0, 5, 0, 22, 0, 0, 0, 24,
  0, 0, 0, 0, 0, 45, 0, 0, 0, 0, 0, 30, 0, 27, 0, 0,
  0, 0, 0, 34, 0, 0, 0, 36, 0, 40, 0, 0, 0, 0, 0, 40,
  0, 0, 0, 42, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0,
  0, 5, 0, 0, 0, 26, 0, 52, 0, 0, 0, 54, 0, 90, 0, 0,
  0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64,
  0, 0, 0, 66, 0, 0, 0, 0, 0, 41, 0, 70, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 65, 0, 76, 0, 0, 0, 0, 0, 10, 0, 0,
  0, 0, 0, 82, 0, 0, 0, 27, 0, 0, 0, 0, 0, 16, 0, 0,
  0, 0, 0, 2, 0, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42,
  0, 29, 0, 0, 0, 6, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36,
  0, 0, 0, 25, 0, 56, 0, 0, 0, 65, 0, 0, 0, 0, 0, 47,
  0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0,
  0, 78, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 15, 0, 26,
  0, 0, 0, 0, 0, 27, 0, 0, 0, 6, 0, 32, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 12, 0, 0, 0, 4, 0, 17, 0, 0, 0, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0,
  0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 42, 0, 0,
  0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15,
  0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 26, 0, 0, 0, 5,
  0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0,
  0, 4, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0]
-- END GENERATED DATA

def H := offsets.toFinset

private def certificate (l : List ℕ) (p : ℕ) : List ℕ → Bool
  | [] => true
  | a :: tail =>
    ((!passes p) || (decide (a < p) && l.all (fun x => decide (x % p ≠ a)))) &&
      certificate l (p+1) tail

private theorem sound (l : List ℕ) (p : ℕ) (cs : List ℕ)
    (h : certificate l p cs = true) :
    ∀ z ≥ p, z < p + cs.length → Nat.Prime z → ∃ a, Avoids l.toFinset z a := by
  induction cs generalizing p with
  | nil => simp only [List.length_nil, Nat.add_zero]; intro z hz hz'; omega
  | cons a tail ih =>
    simp only [certificate, Bool.and_eq_true] at h
    intro z hz hlen hp
    by_cases he : z = p
    · subst z
      have hcheck := h.1
      simp only [passes_of_prime hp, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true] at hcheck
      exact ⟨a, hcheck.1, fun x hx => hcheck.2 x (List.mem_toFinset.mp hx)⟩
    · rw [List.length_cons] at hlen
      exact ih (p+1) h.2 z (by omega) (by omega) hp

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem size : H.card = 447 := by
  have hc : List.IsChain (· < ·) offsets := by decide +kernel
  have hn : offsets.Nodup := hc.pairwise.imp (fun h => Nat.ne_of_lt h)
  rw [H, List.toFinset_card_of_nodup hn]
  decide +kernel

theorem inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ 3159 := by
  have h : offsets.all (fun a => decide (1 ≤ a ∧ a ≤ 3159)) = true := by decide +kernel
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_toFinset.mp ha))

theorem admissible : Admissible H := by
  intro p hp
  by_cases h : p ≤ 447
  · have hc : certificate offsets 0 omissions = true := by decide +kernel
    have hl : omissions.length = 448 := by decide +kernel
    exact sound offsets 0 omissions hc p (Nat.zero_le _) (by rw [hl]; omega) hp
  · exact large_prime (by rw [size]; omega)

end PrimePatterns.Window
