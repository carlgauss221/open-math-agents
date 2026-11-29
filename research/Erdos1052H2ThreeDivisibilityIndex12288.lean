import Erdos1052H2IndexRefinement12288
import Erdos1052H2ThreeDivisibilityIndex10240
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ThreeDivisibilityIndex12288

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement12288
  (candidatePrimeIndicesBelow12288 prime_index_eq_three_or_candidate_or_ge_12288)
open OMA.Erdos1052H2ThreeDivisibilityIndex10240 (prime_factor_of_sixth_ge_10240)
open OMA.Erdos1052H2ValuationPrimeFactors (divisor_is_prime_or_product_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

/-- The triples of the seven candidates in the new prime-index interval. -/
def excludedTripledPrimeIndices : List ℕ :=
  [31953, 32001, 32937, 33081, 33963, 35907, 35913]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 16)
    (h : (squarePower p 4 16 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 16 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_131749 : (131749 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 2, 3, 10979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_143629 : (143629 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 2, 3, 11969] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2089727 : (2089727 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide)
    [2, 139, 7517] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_188834281 : (188834281 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 28) (by decide)
    [2, 2, 2, 3, 5, 139, 11321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4441576189 : (4441576189 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide)
    [2, 2, 3, 7, 7, 631, 11971] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_40411140727 : (40411140727 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 3, 11, 293, 2089727] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_2089727 | norm_num

private theorem prime_witness_116764947109 : (116764947109 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 37) (by decide)
    [2, 2, 3, 3, 19, 113, 137, 11027] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6086044006579 : (6086044006579 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 43) (by decide)
    [2, 3, 3, 4783, 6637, 10651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_12172088013157 : (12172088013157 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide)
    [2, 2, 3, 3, 4783, 6637, 10651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_108628540809997069 : (108628540809997069 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 57) (by decide)
    [2, 2, 3, 3, 7, 10667, 40411140727] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_40411140727 | norm_num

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
    have hp0 := root 31953 12172088013157 prime_witness_12172088013157 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 6086044006579 prime_witness_6086044006579 (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 32001 108628540809997069 prime_witness_108628540809997069 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 32937 131749 prime_witness_131749 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 33081 116764947109 prime_witness_116764947109 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 33963 188834281 prime_witness_188834281 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    have hp1 := next 1129 (by norm_num) (by decide) (by decide) hp0 (by decide)
    exact impossible hp1 (by decide) (by decide)
  · intro hd
    have hp0 := root 35907 143629 prime_witness_143629 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)
  · intro hd
    have hp0 := root 35913 4441576189 prime_witness_4441576189 (by decide) (by decide)
      (geometric_dvd (by decide) (by decide)) hd
    exact impossible hp0 (by decide) (by decide)

private theorem candidate_ge_10240_tripled_mem {p : ℕ}
    (hp : p ∈ candidatePrimeIndicesBelow12288) (hlo : 10240 ≤ p) :
    3 * p ∈ excludedTripledPrimeIndices := by
  have rows : ∀ q ∈ candidatePrimeIndicesBelow12288, 10240 ≤ q →
      3 * q ∈ excludedTripledPrimeIndices := by decide
  exact rows p hp hlo

/-- Every prime divisor of the sixth of a valuation divisible by three is at least 12288. -/
theorem prime_factor_of_sixth_ge_12288 {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hp : p.Prime) (hpd : p ∣ m / 6) : 12288 ≤ p := by
  have hlo := prime_factor_of_sixth_ge_10240 hZ hP E h4 h3 hp hpd
  have hm6 : m / 2 = 3 * (m / 6) := by
    obtain ⟨j, hj⟩ := h3
    omega
  have hd : 3 * p ∣ m / 2 := by
    rw [hm6]
    exact Nat.mul_dvd_mul_left 3 hpd
  have hpHalf : p ∣ m / 2 := (show p ∣ 3 * p from ⟨3, Nat.mul_comm 3 p⟩).trans hd
  rcases prime_index_eq_three_or_candidate_or_ge_12288 hZ hP E h4 hp hpHalf with h | h | h
  · omega
  · exact (certificates_exclude hZ hP E h4 (3 * p)
      (candidate_ge_10240_tripled_mem h hlo) hd).elim
  · exact h

/-- If the valuation exceeds six and is divisible by three, its sixth is
prime whenever it is less than 12288 squared. -/
theorem sixth_prime_below_12288_square {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (h3 : 3 ∣ m) (hm : 6 < m) (hlt : m / 6 < 12288 ^ 2) :
    (m / 6).Prime := by
  have hm6 : m / 2 = 3 * (m / 6) := by obtain ⟨j, hj⟩ := h3; omega
  have hk1 : 1 < m / 6 := by obtain ⟨j, hj⟩ := h3; omega
  have hkD : m / 6 ∣ m / 2 := ⟨3, hm6.trans (Nat.mul_comm 3 (m / 6))⟩
  have hk3 : ¬ 3 ∣ m / 6 := fun hd =>
    nine_not_dvd_half hZ hP E h4 (hm6 ▸ Nat.mul_dvd_mul_left 3 hd)
  rcases divisor_is_prime_or_product_of_two hZ hP E h4 hk1 hkD hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, _, _, heq, _, _⟩
  · exact hp
  have hpLo := prime_factor_of_sixth_ge_12288 hZ hP E h4 h3 hp ⟨q, heq⟩
  have hqLo := prime_factor_of_sixth_ge_12288 hZ hP E h4 h3 hq
    ⟨p, heq.trans (Nat.mul_comm p q)⟩
  have hlo := Nat.mul_le_mul hpLo hqLo
  rw [← heq] at hlo
  exact ((not_le_of_gt hlt) (by simpa only [pow_two] using hlo)).elim


/-- If three divides the valuation and it exceeds six, it is at least 73728. -/
theorem valuation_ge_73728_of_three_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) : 73728 ≤ padicValNat 2 n := by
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
  have hlo := prime_factor_of_sixth_ge_12288 hZ hP E h4 h3 hp hd
  have hle := Nat.le_of_dvd (show 0 < k by omega) hd
  have hBound : 12288 ≤ k := hlo.trans hle
  dsimp [k] at hBound
  omega

end OMA.Erdos1052H2ThreeDivisibilityIndex12288
