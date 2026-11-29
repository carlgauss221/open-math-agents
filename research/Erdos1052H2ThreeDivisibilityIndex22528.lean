import Erdos1052H2IndexRefinement22528
import Erdos1052H2Index61041SourceCollision
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex22528

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement22528
  (candidatePrimeIndicesBelow22528 prime_index_eq_three_or_candidate_or_ge_22528)
open OMA.Erdos1052H2ThreeDivisibilityIndex14336
  (sixth_prime_below_12979_square)
open OMA.Erdos1052H2ThreeDivisibilityIndex20480
  (possibleSixthPrimeIndicesBelow20480 prime_factor_of_sixth_mem_or_ge_20480)
open OMA.Erdos1052H2Index61041SourceCollision (index_61041_not_dvd_half)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- Excluded triples of prime indices in the interval from 20480 to 22528. -/
def excludedTripledPrimeIndices : List ℕ :=
  [63201, 63537, 64731, 65451, 65523, 66819, 66873]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 17)
    (h : (squarePower p 4 17 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 17 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_2184323 : (2184323 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 7, 7, 31, 719] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4550473 : (4550473 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 3, 3, 3, 21067] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_31538569 : (31538569 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 25) (by decide)
    [2, 2, 2, 3, 59, 22273] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_105916973 : (105916973 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide)
    [2, 2, 7, 223, 16963] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_121610689 : (121610689 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 27) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 29, 21841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7990253533 : (7990253533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide)
    [2, 2, 3, 3, 3, 3319, 22291] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_395626032889 : (395626032889 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 39) (by decide)
    [2, 2, 2, 3, 43, 109, 163, 21577] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_639115124929 : (639115124929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 40) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 7, 21179, 22453] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1433480312581 : (1433480312581 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 41) (by decide)
    [2, 2, 3, 5, 761, 1439, 21817] (by decide) _ (by decide) (by decide)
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
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 63201 4550473 prime_witness_4550473 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 42929 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 63537 639115124929 prime_witness_639115124929 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 64731 395626032889 prime_witness_395626032889 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 65451 1433480312581 prime_witness_1433480312581 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 105916973 prime_witness_105916973 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 65523 121610689 prime_witness_121610689 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 66819 31538569 prime_witness_31538569 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 66873 7990253533 prime_witness_7990253533 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 2184323 prime_witness_2184323 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)

/-- Possible small prime factors of the sixth of m. -/
def possibleSixthPrimeIndicesBelow22528 : List ℕ := [12979, 13873, 17827, 20051, 20563, 21617]

private theorem new_tripled_cases {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow22528) (hlo : 20480 ≤ p) :
    p ∈ possibleSixthPrimeIndicesBelow22528 ∨ 3*p ∈ excludedTripledPrimeIndices := by
  have test : ∀ q ∈ candidatePrimeIndicesBelow22528, 20480 ≤ q →
      q ∈ possibleSixthPrimeIndicesBelow22528 ∨ 3*q ∈ excludedTripledPrimeIndices := by decide
  exact test p hp hlo

/-- Every prime factor of the sixth below 22528 is in the candidate list. -/
theorem prime_factor_of_sixth_mem_or_ge_22528 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * z ^ e * ∏ q ∈ P, q)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) :
    p ∈ possibleSixthPrimeIndicesBelow22528 ∨ 22528 ≤ p := by
  have hm6 : m / 2 = 3*(m/6) := by obtain ⟨j,hj⟩ := h3; omega
  have hD : 3*p ∣ m / 2 := by rw [hm6]; exact Nat.mul_dvd_mul_left 3 hpd
  have h20347 : p ≠ 20347 := by
    intro hpEq
    subst p
    exact index_61041_not_dvd_half hZ hP E h4 hD
  rcases prime_factor_of_sixth_mem_or_ge_20480 hZ hP E h4 h3 hp hpd with h | hlo
  · left
    simp only [possibleSixthPrimeIndicesBelow20480, possibleSixthPrimeIndicesBelow22528,
      List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  have hpdHalf : p ∣ m / 2 := (show p ∣ 3*p from ⟨3, Nat.mul_comm 3 p⟩).trans hD
  rcases prime_index_eq_three_or_candidate_or_ge_22528 hZ hP E h4 hp hpdHalf with h | h | h
  · omega
  · rcases new_tripled_cases h hlo with h | h
    · exact Or.inl h
    · exact (certificates_exclude hZ hP E h4 (3*p) h hD).elim
  · exact Or.inr h

/-- Possible valuations divisible by three, greater than six and below 135168. -/
theorem valuation_choices_below_135168_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 135168) :
    padicValNat 2 n ∈ ([77874, 83238, 106962, 120306, 123378, 129702] : List ℕ) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hp := sixth_prime_below_12979_square hZ hP E h4 h3 hm (by omega)
  rcases prime_factor_of_sixth_mem_or_ge_22528 hZ hP E h4 h3 hp dvd_rfl with h | h
  · simp only [possibleSixthPrimeIndicesBelow22528, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    obtain ⟨j,hj⟩ := h3
    omega
  · omega

end OMA.Erdos1052H2ThreeDivisibilityIndex22528
