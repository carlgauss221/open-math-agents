import Erdos1052H2IndexRefinement28672
import Erdos1052H2ThreeDivisibilityIndex26624
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex28672

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement28672
  (candidatePrimeIndicesBelow28672 prime_index_eq_three_or_candidate_or_ge_28672)
open OMA.Erdos1052H2ThreeDivisibilityIndex14336
  (sixth_prime_below_12979_square)
open OMA.Erdos1052H2ThreeDivisibilityIndex26624
  (possibleSixthPrimeIndicesBelow26624 prime_factor_of_sixth_mem_or_ge_26624)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- Excluded triples of prime indices in the interval from 26624 to 28672. -/
def excludedTripledPrimeIndices : List ℕ :=
  [79881, 80763, 81033, 81843, 82083, 82347, 82587, 83019, 84849, 85161, 85737, 85881]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 17)
    (h : (squarePower p 4 17 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 17 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_50053 : (50053 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide)
    [2, 2, 3, 43, 97] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_224759 : (224759 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 18) (by decide)
    [2, 109, 1031] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_328333 : (328333 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 3, 27361] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_342949 : (342949 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 3, 28579] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_473257 : (473257 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 2, 3, 3, 3, 7, 313] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_491059 : (491059 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide)
    [2, 3, 3, 27281] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_982117 : (982117 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 3, 3, 27281] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1893029 : (1893029 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 473257] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_473257 | norm_num

private theorem prime_witness_2219323 : (2219323 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide)
    [2, 3, 7, 53, 997] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2419229 : (2419229 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 2, 7, 7, 12343] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3503711 : (3503711 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide)
    [2, 5, 7, 50053] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_50053 | norm_num

private theorem prime_witness_5615917 : (5615917 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide)
    [2, 2, 3, 17, 27529] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_43652789 : (43652789 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide)
    [2, 2, 71, 281, 547] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_43757821 : (43757821 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 26) (by decide)
    [2, 2, 3, 3, 3, 3, 5, 27011] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_200661073 : (200661073 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 2, 2, 2, 3, 157, 26627] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_203215237 : (203215237 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide)
    [2, 2, 3, 7, 2419229] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_2419229 | norm_num

private theorem prime_witness_324021157 : (324021157 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 29) (by decide)
    [2, 2, 3, 17, 59, 26921] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_692707237 : (692707237 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 30) (by decide)
    [2, 2, 3, 13, 157, 28283] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1731263329 : (1731263329 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 3, 73, 27449] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1920722717 : (1920722717 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 2, 11, 43652789] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_43652789 | norm_num

private theorem prime_witness_2411867989 : (2411867989 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 32) (by decide)
    [2, 2, 3, 3, 3, 3, 269, 27673] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_295474954597 : (295474954597 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide)
    [2, 2, 3, 43, 83, 241, 28627] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2577609886213 : (2577609886213 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide)
    [2, 2, 3, 3, 97, 26003, 28387] (by decide) _ (by decide) (by decide)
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
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro hd
    have hp0 := root 79881 200661073 prime_witness_200661073 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1893029 prime_witness_1893029 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 80763 324021157 prime_witness_324021157 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 2219323 prime_witness_2219323 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 2003 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 81033 43757821 prime_witness_43757821 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 701 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 81843 982117 prime_witness_982117 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 491059 prime_witness_491059 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 82083 328333 prime_witness_328333 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 907 (by norm_num) (by decide) (by decide) hp0 (by decide)
    have hp2 := next 227 (by norm_num) (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)
  · intro hd
    have hp0 := root 82347 1731263329 prime_witness_1731263329 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 82587 5615917 prime_witness_5615917 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 36467 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 83019 2411867989 prime_witness_2411867989 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 84849 692707237 prime_witness_692707237 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 224759 prime_witness_224759 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 85161 2577609886213 prime_witness_2577609886213 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1920722717 prime_witness_1920722717 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 85737 342949 prime_witness_342949 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 85881 295474954597 prime_witness_295474954597 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 203215237 prime_witness_203215237 (by decide) (by decide) hp0 (by decide)
    have hp2 := next 3503711 prime_witness_3503711 (by decide) (by decide) hp1 (by decide)
    exact impossible hp2 (by decide) (by decide)

/-- Possible small prime factors of the sixth of m. -/
def possibleSixthPrimeIndicesBelow28672 : List ℕ := [12979, 13873, 17827, 20051, 20563, 21617, 25097, 26041]

private theorem new_tripled_cases {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow28672) (hlo : 26624 ≤ p) :
    p ∈ possibleSixthPrimeIndicesBelow28672 ∨ 3*p ∈ excludedTripledPrimeIndices := by
  have test : ∀ q ∈ candidatePrimeIndicesBelow28672, 26624 ≤ q →
      q ∈ possibleSixthPrimeIndicesBelow28672 ∨ 3*q ∈ excludedTripledPrimeIndices := by decide
  exact test p hp hlo

/-- Every prime factor of the sixth below 28672 is in the candidate list. -/
theorem prime_factor_of_sixth_mem_or_ge_28672 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * z ^ e * ∏ q ∈ P, q)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) :
    p ∈ possibleSixthPrimeIndicesBelow28672 ∨ 28672 ≤ p := by
  have hm6 : m / 2 = 3*(m/6) := by obtain ⟨j,hj⟩ := h3; omega
  have hD : 3*p ∣ m / 2 := by rw [hm6]; exact Nat.mul_dvd_mul_left 3 hpd
  rcases prime_factor_of_sixth_mem_or_ge_26624 hZ hP E h4 h3 hp hpd with h | hlo
  · left
    simp only [possibleSixthPrimeIndicesBelow26624, possibleSixthPrimeIndicesBelow28672,
      List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  have hpdHalf : p ∣ m / 2 := (show p ∣ 3*p from ⟨3, Nat.mul_comm 3 p⟩).trans hD
  rcases prime_index_eq_three_or_candidate_or_ge_28672 hZ hP E h4 hp hpdHalf with h | h | h
  · omega
  · rcases new_tripled_cases h hlo with h | h
    · exact Or.inl h
    · exact (certificates_exclude hZ hP E h4 (3*p) h hD).elim
  · exact Or.inr h

/-- Possible valuations divisible by three, greater than six and below 172032. -/
theorem valuation_choices_below_172032_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 172032) :
    padicValNat 2 n ∈ ([77874, 83238, 106962, 120306, 123378, 129702, 150582, 156246] : List ℕ) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hp := sixth_prime_below_12979_square hZ hP E h4 h3 hm (by omega)
  rcases prime_factor_of_sixth_mem_or_ge_28672 hZ hP E h4 h3 hp dvd_rfl with h | h
  · simp only [possibleSixthPrimeIndicesBelow28672, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    obtain ⟨j,hj⟩ := h3
    omega
  · omega

end OMA.Erdos1052H2ThreeDivisibilityIndex28672
