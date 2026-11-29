import Erdos1052H2IndexRefinement10240
import Erdos1052H2ValuationPrimeFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeTimesPrimeIndex

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement10240
  (candidatePrimeIndicesBelow10240 prime_index_eq_three_or_candidate_or_ge_10240
    valuation_choices_below_20480_or_61440)
open OMA.Erdos1052H2ValuationPrimeFactors (divisor_is_prime_or_product_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

/-- Triples of fifteen surviving prime indices carry a further obstruction. -/
def excludedTripledPrimeIndices : List ℕ :=
  [7971, 7977, 11283, 13683, 15681, 15969, 17817, 21633, 21729, 21963, 22683, 23451,
   28491, 28617, 29577]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 15)
    (h : (squarePower p 4 15 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 15 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_55457 : (55457 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 2, 2, 2, 2, 1733] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_86533 : (86533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 2, 3, 7211] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_87853 : (87853 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 2, 3, 7321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_136993 : (136993 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 2, 2, 2, 2, 3, 1427] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_159421 : (159421 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide)
    [2, 2, 3, 5, 2657] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_191449 : (191449 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide)
    [2, 2, 2, 3, 3, 2659] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_887311 : (887311 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide)
    [2, 3, 3, 5, 9859] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1270249 : (1270249 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 21) (by decide)
    [2, 2, 2, 3, 7, 7561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1774621 : (1774621 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 3, 5, 9859] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3048631 : (3048631 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 3, 5, 13, 7817] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3136201 : (3136201 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 22) (by decide)
    [2, 2, 2, 3, 5, 5, 5227] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6097261 : (6097261 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide)
    [2, 2, 3, 5, 13, 7817] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6272401 : (6272401 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 59) (fuel := 23) (by decide)
    [2, 2, 2, 2, 3, 5, 5, 5227] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_21176581 : (21176581 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 25) (by decide)
    [2, 2, 3, 5, 37, 9539] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_52879297 : (52879297 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 26) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 29, 9497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_79354309 : (79354309 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide)
    [2, 2, 3, 11, 83, 7243] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_324506029 : (324506029 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide)
    [2, 2, 3, 7, 7, 11, 11, 4561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_641055661 : (641055661 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 30) (by decide)
    [2, 2, 3, 5, 7, 257, 5939] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_649012057 : (649012057 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 30) (by decide)
    [2, 2, 2, 3, 7, 7, 11, 11, 4561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_781505713 : (781505713 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 2, 2, 3, 3, 3, 13, 37, 3761] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2726419309 : (2726419309 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 32) (by decide)
    [2, 2, 3, 5323, 42683] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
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
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 7971 159421 prime_witness_159421 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1009 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 7977 191449 prime_witness_191449 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 11283 781505713 prime_witness_781505713 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 12539 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 13683 649012057 prime_witness_649012057 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 324506029 prime_witness_324506029 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 15681 6272401 prime_witness_6272401 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 3136201 prime_witness_3136201 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 13877 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 15969 2726419309 prime_witness_2726419309 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 17817 641055661 prime_witness_641055661 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 389 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 21633 86533 prime_witness_86533 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 883 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 17 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 21729 79354309 prime_witness_79354309 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 21963 87853 prime_witness_87853 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 109 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 22683 1270249 prime_witness_1270249 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 23451 6097261 prime_witness_6097261 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 3048631 prime_witness_3048631 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 2909 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 28491 52879297 prime_witness_52879297 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 136993 prime_witness_136993 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 479 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 28617 21176581 prime_witness_21176581 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 467 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 29577 1774621 prime_witness_1774621 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 887311 prime_witness_887311 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 55457 prime_witness_55457 (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)

private theorem candidate_eq_6529_of_no_tripled_certificate {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow10240)
    (hc : 3 * p ∉ excludedTripledPrimeIndices) : p = 6529 := by
  have cases : ∀ q ∈ candidatePrimeIndicesBelow10240,
      3 * q ∉ excludedTripledPrimeIndices → q = 6529 := by decide
  exact cases p hp hc

/-- When three divides the valuation, the only prime divisor of its sixth
below 10240 is 6529. -/
theorem prime_factor_of_sixth_eq_6529_or_ge_10240 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) :
    p = 6529 ∨ 10240 ≤ p := by
  have hm6 : m / 2 = 3 * (m / 6) := by
    obtain ⟨j, hj⟩ := h3
    omega
  have hd : 3 * p ∣ m / 2 := by
    rw [hm6]
    exact Nat.mul_dvd_mul_left 3 hpd
  have hpHalf : p ∣ m / 2 := (show p ∣ 3 * p from ⟨3, Nat.mul_comm 3 p⟩).trans hd
  rcases prime_index_eq_three_or_candidate_or_ge_10240 hZ hP E h4 hp hpHalf with h | h | h
  · subst p
    exact (nine_not_dvd_half hZ hP E h4 hd).elim
  · exact Or.inl (candidate_eq_6529_of_no_tripled_certificate h
      (fun hc => certificates_exclude hZ hP E h4 (3 * p) hc hd))
  · exact Or.inr h

/-- If m > 6 and three divides m, its sixth is prime below 6529 squared. -/
theorem sixth_prime_of_lt_square {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hm : 6 < m) (hlt : m / 6 < 6529 ^ 2) :
    (m / 6).Prime := by
  have hm6 : m / 2 = 3 * (m / 6) := by
    obtain ⟨j, hj⟩ := h3
    omega
  have hk1 : 1 < m / 6 := by
    obtain ⟨j, hj⟩ := h3
    omega
  have hkD : m / 6 ∣ m / 2 := ⟨3, hm6.trans (Nat.mul_comm 3 (m / 6))⟩
  have hk3 : ¬ 3 ∣ m / 6 := fun hd =>
    nine_not_dvd_half hZ hP E h4 (hm6 ▸ Nat.mul_dvd_mul_left 3 hd)
  rcases divisor_is_prime_or_product_of_two hZ hP E h4 hk1 hkD hk3
    (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, _, _, heq, _, _⟩
  · exact hp
  have hpD : p ∣ m / 6 := ⟨q, heq⟩
  have hqD : q ∣ m / 6 := ⟨p, heq.trans (Nat.mul_comm p q)⟩
  have hpLo : 6529 ≤ p := by
    rcases prime_factor_of_sixth_eq_6529_or_ge_10240 hZ hP E h4 h3 hp hpD with hp | hp <;> omega
  have hqLo : 6529 ≤ q := by
    rcases prime_factor_of_sixth_eq_6529_or_ge_10240 hZ hP E h4 h3 hq hqD with hq | hq <;> omega
  have hlo := Nat.mul_le_mul hpLo hqLo
  rw [← heq] at hlo
  exact ((not_le_of_gt hlt) (by simpa only [pow_two] using hlo)).elim

/-- For a valuation above six, divisible by three and below 61440, only
the value 39174 is left by the geometric factor sieve. -/
theorem valuation_eq_39174_of_three_dvd_lt_61440 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 61440) :
    padicValNat 2 n = 39174 := by
  obtain ⟨p, hp, heq⟩ := (valuation_choices_below_20480_or_61440 h hZ hS h4 hm).2 h3 hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hpEq : p = 6529 := candidate_eq_6529_of_no_tripled_certificate hp (fun hc =>
    certificates_exclude hZ hP E h4 (3 * p) hc ⟨1, by omega⟩)
  omega

end OMA.Erdos1052H2ThreeTimesPrimeIndex
