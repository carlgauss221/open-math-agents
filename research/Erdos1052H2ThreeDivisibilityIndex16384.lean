import Erdos1052H2IndexRefinement16384
import Erdos1052H2ThreeDivisibilityIndex14336
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex16384

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement16384
  (candidatePrimeIndicesBelow16384 prime_index_eq_three_or_candidate_or_ge_16384)
open OMA.Erdos1052H2ThreeDivisibilityIndex14336
  (possibleSixthPrimeIndicesBelow14336 prime_factor_of_sixth_mem_or_ge_14336
    sixth_prime_below_12979_square)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- Triples of the five survivors in the interval from 14336 to 16384. -/
def excludedTripledPrimeIndices : List ℕ :=
  [43689, 43971, 44337, 46491, 47811]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 16)
    (h : (squarePower p 4 16 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 16 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_371929 : (371929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 19) (by decide)
    [2, 2, 2, 3, 15497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4433701 : (4433701 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide)
    [2, 2, 3, 5, 5, 14779] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5628289 : (5628289 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 23) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 3, 14657] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_18646343 : (18646343 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide)
    [2, 11, 11, 13, 5927] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3080367109 : (3080367109 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 32) (by decide)
    [2, 2, 3, 3, 7, 13, 59, 15937] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5332854097 : (5332854097 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide)
    [2, 2, 2, 2, 3, 3, 2543, 14563] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 43689 5332854097 prime_witness_5332854097 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 18646343 prime_witness_18646343 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 43971 5628289 prime_witness_5628289 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 44337 4433701 prime_witness_4433701 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1433 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 46491 371929 prime_witness_371929 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 47811 3080367109 prime_witness_3080367109 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)

private theorem candidate_ge_14336_tripled_mem {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow16384) (hlo : 14336 ≤ p) :
    3 * p ∈ excludedTripledPrimeIndices := by
  have rows : ∀ q ∈ candidatePrimeIndicesBelow16384, 14336 ≤ q →
      3 * q ∈ excludedTripledPrimeIndices := by decide
  exact rows p hp hlo

/-- The two remaining prime-factor options for the sixth below 16384. -/
theorem prime_factor_of_sixth_mem_or_ge_16384 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) :
    p ∈ possibleSixthPrimeIndicesBelow14336 ∨ 16384 ≤ p := by
  rcases prime_factor_of_sixth_mem_or_ge_14336 hZ hP E h4 h3 hp hpd with h | hlo
  · exact Or.inl h
  have hm6 : m / 2 = 3 * (m / 6) := by
    obtain ⟨j, hj⟩ := h3
    omega
  have hd : 3 * p ∣ m / 2 := by
    rw [hm6]
    exact Nat.mul_dvd_mul_left 3 hpd
  have hpHalf : p ∣ m / 2 := (show p ∣ 3 * p from ⟨3, Nat.mul_comm 3 p⟩).trans hd
  rcases prime_index_eq_three_or_candidate_or_ge_16384 hZ hP E h4 hp hpHalf with h | h | h
  · omega
  · exact (certificates_exclude hZ hP E h4 (3 * p)
      (candidate_ge_14336_tripled_mem h hlo) hd).elim
  · exact Or.inr h

/-- Below 98304, the only still possible valuations divisible by three
above six are 77874 and 83238. -/
theorem valuation_choices_below_98304_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 98304) :
    padicValNat 2 n = 77874 ∨ padicValNat 2 n = 83238 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hp := sixth_prime_below_12979_square hZ hP E h4 h3 hm (by omega)
  rcases prime_factor_of_sixth_mem_or_ge_16384 hZ hP E h4 h3 hp dvd_rfl with h | h
  · simp only [possibleSixthPrimeIndicesBelow14336, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨j, hj⟩ := h3
    omega
  · omega

end OMA.Erdos1052H2ThreeDivisibilityIndex16384
