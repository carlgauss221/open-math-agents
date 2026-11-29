import Erdos1052H2IndexRefinement32768
import Erdos1052H2Index91929Exclusion
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex32768

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement32768
  (candidatePrimeIndicesBelow32768 prime_index_eq_three_or_candidate_or_ge_32768)
open OMA.Erdos1052H2ThreeDivisibilityIndex14336
  (sixth_prime_below_12979_square)
open OMA.Erdos1052H2Index91929Exclusion
  (refinedSixthPrimeIndicesBelow30720 prime_factor_of_sixth_mem_or_ge_30720)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- Excluded triples of prime indices in the interval from 30720 to 32768. -/
def excludedTripledPrimeIndices : List ℕ :=
  [92643, 92931, 93459, 93579, 93963, 94011, 94179, 94803, 95163, 95187, 96267, 96753,
   97089, 97683, 97833, 98139]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 17)
    (h : (squarePower p 4 17 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 17 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_111533 : (111533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 2, 27883] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_116797 : (116797 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 2, 3, 9733] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_374317 : (374317 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 3, 31193] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_385069 : (385069 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 3, 32089] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_389629 : (389629 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 3, 79, 137] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1121509 : (1121509 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 21) (by decide)
    [2, 2, 3, 3, 31153] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1558517 : (1558517 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 389629] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_389629 | norm_num

private theorem prime_witness_2169631 : (2169631 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 3, 3, 5, 24107] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3188089 : (3188089 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 26) (fuel := 22) (by decide)
    [2, 2, 2, 3, 3, 44279] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3792121 : (3792121 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 22) (by decide)
    [2, 2, 2, 3, 5, 31601] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_31974769 : (31974769 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 37) (fuel := 25) (by decide)
    [2, 2, 2, 2, 3, 3, 7, 31721] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_42116929 : (42116929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 26) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 7, 31337] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_242998673 : (242998673 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide)
    [2, 2, 2, 2, 7, 2169631] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_2169631 | norm_num

private theorem prime_witness_686225053 : (686225053 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 3, 3, 19, 31, 32363] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1035251341 : (1035251341 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 30) (by decide)
    [2, 2, 3, 5, 557, 30977] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3887978767 : (3887978767 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide)
    [2, 3, 7, 2843, 32561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7775957533 : (7775957533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 18) (fuel := 33) (by decide)
    [2, 2, 3, 7, 2843, 32561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8835493897 : (8835493897 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 2, 3, 3, 53, 71, 32611] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_23434415533 : (23434415533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 35) (by decide)
    [2, 2, 3, 3, 3, 3, 3, 11, 67, 32713] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_211688866849 : (211688866849 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 38) (by decide)
    [2, 2, 2, 2, 2, 3, 23, 3061, 31321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_316412883949 : (316412883949 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 39) (by decide)
    [2, 2, 3, 7, 32251, 116797] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_116797 | norm_num

private theorem prime_witness_1181416516909 : (1181416516909 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 41) (by decide)
    [2, 2, 3, 30881, 3188089] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_3188089 | norm_num

private theorem prime_witness_1934812622569 : (1934812622569 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 41) (by decide)
    [2, 2, 2, 3, 7, 71, 5167, 31393] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3714104979733 : (3714104979733 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide)
    [2, 2, 3, 7, 29, 29, 1657, 31729] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3869625245137 : (3869625245137 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 42) (by decide)
    [2, 2, 2, 2, 3, 7, 71, 5167, 31393] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

end Arithmetic

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
theorem certificates_exclude {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ excludedTripledPrimeIndices → ¬ d ∣ m / 2 := by
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E hm4
  have outside (p : ℕ) (hp : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) : p ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    rcases hZ with rfl | rfl | rfl
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  have root (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hpo : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) (hpd : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 (outside p hpo) (hpd.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have next (q : ℕ) {p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hqo : q ≠ 23 ∧ q ≠ 41 ∧ q ≠ 53) (hp : p ∈ P) (hqd : q ∣ p + 1) : q ∈ P :=
    F1 q hq hq2 (outside q hqo) p hp hqd
  have impossible {p : ℕ} (hp : p ∈ P) (hp5 : p ≠ 5) (hd : 3 ∣ p + 1 ∨ 5 ∣ p + 1) : False :=
    hd.elim (fun h => hp5 (h3source p hp h)) (h5no p hp)
  intro d hd
  simp only [excludedTripledPrimeIndices, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 92643 1181416516909 prime_witness_1181416516909 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 92931 1035251341 prime_witness_1035251341 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 397 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 199 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 93459 1121509 prime_witness_1121509 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 93579 374317 prime_witness_374317 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 26737 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 461 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 93963 211688866849 prime_witness_211688866849 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 94011 42116929 prime_witness_42116929 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 94179 3869625245137 prime_witness_3869625245137 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1934812622569 prime_witness_1934812622569 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 94803 3792121 prime_witness_3792121 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 111533 prime_witness_111533 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 95163 31974769 prime_witness_31974769 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 95187 3714104979733 prime_witness_3714104979733 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1558517 prime_witness_1558517 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 96267 385069 prime_witness_385069 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 96753 316412883949 prime_witness_316412883949 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 97089 686225053 prime_witness_686225053 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 3389 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 97683 7775957533 prime_witness_7775957533 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 3887978767 prime_witness_3887978767 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 242998673 prime_witness_242998673 (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 97833 8835493897 prime_witness_8835493897 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 9769 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 98139 23434415533 prime_witness_23434415533 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 30707 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)

/-- Possible small prime factors of the sixth of m. -/
def possibleSixthPrimeIndicesBelow32768 : List ℕ := [12979, 13873, 17827, 20051, 20563, 21617, 25097, 26041, 29179, 30931, 31513, 32003, 32057, 32497]

set_option maxRecDepth 65536 in
private theorem new_tripled_cases {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow32768) (hlo : 30720 ≤ p) :
    p ∈ possibleSixthPrimeIndicesBelow32768 ∨ 3*p ∈ excludedTripledPrimeIndices := by
  have test : ∀ q ∈ candidatePrimeIndicesBelow32768, 30720 ≤ q →
      q ∈ possibleSixthPrimeIndicesBelow32768 ∨ 3*q ∈ excludedTripledPrimeIndices := by decide
  exact test p hp hlo

/-- Every prime factor of the sixth below 32768 is in the candidate list. -/
theorem prime_factor_of_sixth_mem_or_ge_32768 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * z ^ e * ∏ q ∈ P, q)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) :
    p ∈ possibleSixthPrimeIndicesBelow32768 ∨ 32768 ≤ p := by
  have hm6 : m / 2 = 3*(m/6) := by obtain ⟨j,hj⟩ := h3; omega
  have hD : 3*p ∣ m / 2 := by rw [hm6]; exact Nat.mul_dvd_mul_left 3 hpd
  rcases prime_factor_of_sixth_mem_or_ge_30720 hZ hP E h4 h3 hp hpd with h | hlo
  · left
    simp only [refinedSixthPrimeIndicesBelow30720, possibleSixthPrimeIndicesBelow32768,
      List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  have hpdHalf : p ∣ m / 2 := (show p ∣ 3*p from ⟨3, Nat.mul_comm 3 p⟩).trans hD
  rcases prime_index_eq_three_or_candidate_or_ge_32768 hZ hP E h4 hp hpdHalf with h | h | h
  · omega
  · rcases new_tripled_cases h hlo with h | h
    · exact Or.inl h
    · exact (certificates_exclude hZ hP E h4 (3*p) h hD).elim
  · exact Or.inr h

/-- Possible valuations divisible by three, greater than six and below 196608. -/
theorem valuation_choices_below_196608_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 196608) :
    padicValNat 2 n ∈ ([77874, 83238, 106962, 120306, 123378, 129702, 150582, 156246, 175074, 185586, 189078, 192018, 192342, 194982] : List ℕ) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hp := sixth_prime_below_12979_square hZ hP E h4 h3 hm (by omega)
  rcases prime_factor_of_sixth_mem_or_ge_32768 hZ hP E h4 h3 hp dvd_rfl with h | h
  · simp only [possibleSixthPrimeIndicesBelow32768, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    obtain ⟨j,hj⟩ := h3
    omega
  · omega

end OMA.Erdos1052H2ThreeDivisibilityIndex32768
