import Erdos1052H2IndexRefinement24576
import Erdos1052H2ThreeDivisibilityIndex22528
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex24576

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement24576
  (candidatePrimeIndicesBelow24576 prime_index_eq_three_or_candidate_or_ge_24576)
open OMA.Erdos1052H2ThreeDivisibilityIndex14336
  (sixth_prime_below_12979_square)
open OMA.Erdos1052H2ThreeDivisibilityIndex22528
  (possibleSixthPrimeIndicesBelow22528 prime_factor_of_sixth_mem_or_ge_22528)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- Excluded triples of prime indices in the interval from 22528 to 24576. -/
def excludedTripledPrimeIndices : List ℕ :=
  [67929, 68217, 69891, 70809]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 17)
    (h : (squarePower p 4 17 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 17 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_74489 : (74489 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide)
    [2, 2, 2, 9311] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_815149 : (815149 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide)
    [2, 2, 3, 3, 22643] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_12179149 : (12179149 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide)
    [2, 2, 3, 43, 23603] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_527726713 : (527726713 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 29) (by decide)
    [2, 2, 2, 3, 967, 22739] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3557743619 : (3557743619 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide)
    [2, 11, 13, 167, 74489] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_74489 | norm_num

private theorem prime_witness_163656206473 : (163656206473 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide)
    [2, 2, 2, 3, 11, 11, 41, 59, 23297] (by decide) _ (by decide) (by decide)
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
  rcases hd with rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 67929 815149 prime_witness_815149 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 68217 527726713 prime_witness_527726713 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 19469 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 69891 163656206473 prime_witness_163656206473 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 3557743619 prime_witness_3557743619 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 70809 12179149 prime_witness_12179149 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)

/-- Possible small prime factors of the sixth of m. -/
def possibleSixthPrimeIndicesBelow24576 : List ℕ := [12979, 13873, 17827, 20051, 20563, 21617]

private theorem new_tripled_cases {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow24576) (hlo : 22528 ≤ p) :
    p ∈ possibleSixthPrimeIndicesBelow24576 ∨ 3*p ∈ excludedTripledPrimeIndices := by
  have test : ∀ q ∈ candidatePrimeIndicesBelow24576, 22528 ≤ q →
      q ∈ possibleSixthPrimeIndicesBelow24576 ∨ 3*q ∈ excludedTripledPrimeIndices := by decide
  exact test p hp hlo

/-- Every prime factor of the sixth below 24576 is in the candidate list. -/
theorem prime_factor_of_sixth_mem_or_ge_24576 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * z ^ e * ∏ q ∈ P, q)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) :
    p ∈ possibleSixthPrimeIndicesBelow24576 ∨ 24576 ≤ p := by
  have hm6 : m / 2 = 3*(m/6) := by obtain ⟨j,hj⟩ := h3; omega
  have hD : 3*p ∣ m / 2 := by rw [hm6]; exact Nat.mul_dvd_mul_left 3 hpd
  rcases prime_factor_of_sixth_mem_or_ge_22528 hZ hP E h4 h3 hp hpd with h | hlo
  · exact Or.inl (by
      simpa only [possibleSixthPrimeIndicesBelow22528, possibleSixthPrimeIndicesBelow24576] using h)
  have hpdHalf : p ∣ m / 2 := (show p ∣ 3*p from ⟨3, Nat.mul_comm 3 p⟩).trans hD
  rcases prime_index_eq_three_or_candidate_or_ge_24576 hZ hP E h4 hp hpdHalf with h | h | h
  · omega
  · rcases new_tripled_cases h hlo with h | h
    · exact Or.inl h
    · exact (certificates_exclude hZ hP E h4 (3*p) h hD).elim
  · exact Or.inr h

/-- Possible valuations divisible by three, greater than six and below 147456. -/
theorem valuation_choices_below_147456_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 147456) :
    padicValNat 2 n ∈ ([77874, 83238, 106962, 120306, 123378, 129702] : List ℕ) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hp := sixth_prime_below_12979_square hZ hP E h4 h3 hm (by omega)
  rcases prime_factor_of_sixth_mem_or_ge_24576 hZ hP E h4 h3 hp dvd_rfl with h | h
  · simp only [possibleSixthPrimeIndicesBelow24576, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    obtain ⟨j,hj⟩ := h3
    omega
  · omega

end OMA.Erdos1052H2ThreeDivisibilityIndex24576
