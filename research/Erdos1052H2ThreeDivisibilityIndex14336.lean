import Erdos1052H2IndexRefinement14336
import Erdos1052H2ThreeDivisibilityIndex12288
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex14336

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement14336
  (candidatePrimeIndicesBelow14336 prime_index_eq_three_or_candidate_or_ge_14336)
open OMA.Erdos1052H2ThreeDivisibilityIndex12288
  (prime_factor_of_sixth_ge_12288 sixth_prime_below_12288_square)
open OMA.Erdos1052H2ValuationPrimeFactors (divisor_is_prime_or_product_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

/-- The triples excluded in the next prime-index interval. -/
def excludedTripledPrimeIndices : List ℕ :=
  [37227, 37371, 37617, 37659, 37707, 38139, 38289, 39009, 39099, 39147, 39363, 39489,
   39777, 40857, 40899, 41169, 41289, 41523, 41721, 42171, 42747]

/-- Remaining possible prime factors of the sixth of m below 14336. -/
def possibleSixthPrimeIndicesBelow14336 : List ℕ := [12979, 13873]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 16)
    (h : (squarePower p 4 16 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 16 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_100403 : (100403 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 17, 2953] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_108011 : (108011 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide)
    [2, 5, 7, 1543] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_156589 : (156589 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 2, 3, 13049] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_170509 : (170509 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide)
    [2, 2, 3, 13, 1093] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_333769 : (333769 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 19) (by decide)
    [2, 2, 2, 3, 13907] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_372409 : (372409 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 19) (by decide)
    [2, 2, 2, 3, 59, 263] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_457669 : (457669 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 3, 12713] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_459469 : (459469 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 3, 12763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_494029 : (494029 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 3, 13723] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_875269 : (875269 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 3, 3, 41, 593] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1046389 : (1046389 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 20) (by decide)
    [2, 2, 3, 7, 12457] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1245691 : (1245691 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 3, 3, 5, 13841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1389139 : (1389139 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 3, 17, 13619] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2491381 : (2491381 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 22) (by decide)
    [2, 2, 3, 3, 5, 13841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2778277 : (2778277 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide)
    [2, 2, 3, 17, 13619] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8192999 : (8192999 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 23) (by decide)
    [2, 11, 372409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_372409 | norm_num

private theorem prime_witness_9663853 : (9663853 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide)
    [2, 2, 3, 11, 179, 409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_13832089 : (13832089 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide)
    [2, 2, 2, 3, 41, 14057] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_24301009 : (24301009 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide)
    [2, 2, 2, 2, 3, 3, 37, 4561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_38004229 : (38004229 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide)
    [2, 2, 3, 3, 3, 3, 3, 3, 13033] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_65223049 : (65223049 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide)
    [2, 2, 2, 3, 11, 19, 13003] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_143355409 : (143355409 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 22) (fuel := 28) (by decide)
    [2, 2, 2, 2, 3, 7, 31, 13763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_214978117 : (214978117 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 28) (by decide)
    [2, 2, 3, 1361, 13163] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_262898773 : (262898773 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide)
    [2, 2, 3, 1607, 13633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_390599149 : (390599149 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 29) (by decide)
    [2, 2, 3, 2593, 12553] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1894696009 : (1894696009 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 2, 2, 3, 463, 170509] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_170509 | norm_num

private theorem prime_witness_24625809409 : (24625809409 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 35) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 19, 12409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_168792165397 : (168792165397 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide)
    [2, 2, 3, 3, 47, 7603, 13121] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_337584330793 : (337584330793 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide)
    [2, 2, 2, 3, 3, 47, 7603, 13121] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_18451155877489 : (18451155877489 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 45) (by decide)
    [2, 2, 2, 2, 3, 3, 13259, 9663853] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_9663853 | norm_num

private theorem prime_witness_157230541555117 : (157230541555117 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 48) (by decide)
    [2, 2, 3, 43, 12539, 24301009] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_24301009 | norm_num

private theorem prime_witness_2815002912059551 : (2815002912059551 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 52) (by decide)
    [2, 3, 3, 5, 5, 4957, 12569, 100403] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_100403 | norm_num

private theorem prime_witness_5630005824119101 : (5630005824119101 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 53) (by decide)
    [2, 2, 3, 3, 5, 5, 4957, 12569, 100403] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_100403 | norm_num

private theorem prime_witness_321137158705004717 : (321137158705004717 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 59) (by decide)
    [2, 2, 211, 223, 9431, 12697, 14249] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 37227 24625809409 prime_witness_24625809409 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 37371 1046389 prime_witness_1046389 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 37617 157230541555117 prime_witness_157230541555117 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 875269 prime_witness_875269 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 37659 390599149 prime_witness_390599149 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 37707 5630005824119101 prime_witness_5630005824119101 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 2815002912059551 prime_witness_2815002912059551 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 1894696009 prime_witness_1894696009 (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 38139 457669 prime_witness_457669 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 38289 459469 prime_witness_459469 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 39009 65223049 prime_witness_65223049 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 39099 38004229 prime_witness_38004229 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 39147 156589 prime_witness_156589 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 39363 337584330793 prime_witness_337584330793 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 168792165397 prime_witness_168792165397 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 8192999 prime_witness_8192999 (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 39489 214978117 prime_witness_214978117 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 43891 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 10973 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 39777 18451155877489 prime_witness_18451155877489 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 40857 2778277 prime_witness_2778277 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1389139 prime_witness_1389139 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 40899 262898773 prime_witness_262898773 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 108011 prime_witness_108011 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 41169 494029 prime_witness_494029 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 41289 143355409 prime_witness_143355409 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 41523 2491381 prime_witness_2491381 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1245691 prime_witness_1245691 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 2617 (by norm_num) (by decide) (by decide) hp1 (by decide)
    have hp3 := next 17 (by norm_num) (by decide) (by decide) hp2 (by decide)
    exact impossible hp3 (by decide) (by decide)
  · intro hd
    have hp0 := root 41721 333769 prime_witness_333769 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 42171 13832089 prime_witness_13832089 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 42747 321137158705004717 prime_witness_321137158705004717 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)

private theorem candidate_ge_12288_check {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow14336) (hlo : 12288 ≤ p) :
    3 * p ∈ excludedTripledPrimeIndices ∨ p ∈ possibleSixthPrimeIndicesBelow14336 := by
  have rows : ∀ q ∈ candidatePrimeIndicesBelow14336, 12288 ≤ q →
      3 * q ∈ excludedTripledPrimeIndices ∨ q ∈ possibleSixthPrimeIndicesBelow14336 := by decide
  exact rows p hp hlo

/-- A prime factor of the sixth of a valuation divisible by three is one
of two candidates or at least 14336. -/
theorem prime_factor_of_sixth_mem_or_ge_14336 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) :
    p ∈ possibleSixthPrimeIndicesBelow14336 ∨ 14336 ≤ p := by
  have hlo := prime_factor_of_sixth_ge_12288 hZ hP E h4 h3 hp hpd
  have hm6 : m / 2 = 3 * (m / 6) := by
    obtain ⟨j, hj⟩ := h3
    omega
  have hd : 3 * p ∣ m / 2 := by
    rw [hm6]
    exact Nat.mul_dvd_mul_left 3 hpd
  have hpHalf : p ∣ m / 2 := (show p ∣ 3 * p from ⟨3, Nat.mul_comm 3 p⟩).trans hd
  rcases prime_index_eq_three_or_candidate_or_ge_14336 hZ hP E h4 hp hpHalf with h | h | h
  · omega
  · rcases candidate_ge_12288_check h hlo with h | h
    · exact (certificates_exclude hZ hP E h4 (3 * p) h hd).elim
    · exact Or.inl h
  · exact Or.inr h

/-- The smallest remaining prime factor of the sixth is 12979. -/
theorem prime_factor_of_sixth_ge_12979 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) : 12979 ≤ p := by
  rcases prime_factor_of_sixth_mem_or_ge_14336 hZ hP E h4 h3 hp hpd with h | h
  · exact (by decide : ∀ q ∈ possibleSixthPrimeIndicesBelow14336, 12979 ≤ q) p h
  · omega

/-- If the valuation exceeds six and is divisible by three, its sixth is
prime whenever it is less than 12979 squared. -/
theorem sixth_prime_below_12979_square {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hm : 6 < m) (hlt : m / 6 < 12979 ^ 2) :
    (m / 6).Prime := by
  have hm6 : m / 2 = 3 * (m / 6) := by obtain ⟨j, hj⟩ := h3; omega
  have hk1 : 1 < m / 6 := by obtain ⟨j, hj⟩ := h3; omega
  have hkD : m / 6 ∣ m / 2 := ⟨3, hm6.trans (Nat.mul_comm 3 (m / 6))⟩
  have hk3 : ¬ 3 ∣ m / 6 := fun hd =>
    nine_not_dvd_half hZ hP E h4 (hm6 ▸ Nat.mul_dvd_mul_left 3 hd)
  rcases divisor_is_prime_or_product_of_two hZ hP E h4 hk1 hkD hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, _, _, heq, _, _⟩
  · exact hp
  have hpLo := prime_factor_of_sixth_ge_12979 hZ hP E h4 h3 hp ⟨q, heq⟩
  have hqLo := prime_factor_of_sixth_ge_12979 hZ hP E h4 h3 hq
    ⟨p, heq.trans (Nat.mul_comm p q)⟩
  have hlo := Nat.mul_le_mul hpLo hqLo
  rw [← heq] at hlo
  exact ((not_le_of_gt hlt) (by simpa only [pow_two] using hlo)).elim


/-- If three divides the valuation and it exceeds six, it is at least 77874. -/
theorem valuation_ge_77874_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) : 77874 ≤ padicValNat 2 n := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let k := padicValNat 2 n / 6
  have hk : 1 < k := by
    dsimp [k]
    obtain ⟨j, hj⟩ := h3
    omega
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : k.minFac ∣ k := Nat.minFac_dvd k
  have hlo := prime_factor_of_sixth_ge_12979 hZ hP E h4 h3 hp hd
  have hle := Nat.le_of_dvd (show 0 < k by omega) hd
  have hBound : 12979 ≤ k := hlo.trans hle
  dsimp [k] at hBound
  omega

/-- Below 86016, the only remaining valuations divisible by three above
six are 77874 and 83238. -/
theorem valuation_choices_below_86016_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 86016) :
    padicValNat 2 n = 77874 ∨ padicValNat 2 n = 83238 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hp := sixth_prime_below_12288_square hZ hP E h4 h3 hm (by omega)
  rcases prime_factor_of_sixth_mem_or_ge_14336 hZ hP E h4 h3 hp dvd_rfl with h | h
  · simp only [possibleSixthPrimeIndicesBelow14336, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨j, hj⟩ := h3
    omega
  · omega

end OMA.Erdos1052H2ThreeDivisibilityIndex14336
