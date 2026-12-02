import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11NearTwentyUpperBinaryDivisorCertificate

namespace OMA.Erdos1052Z11NearTwentyBinaryHalfCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices near_eighteen_binary_half_index_count
    near_eighteen_binary_half_index_bound core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11NearTwentyUpperBinaryDivisorCertificate
  (nearTwentyUpperBinarySurvivors near_twenty_upper_binary_survivor_count
    near_twenty_upper_binary_survivor_le near_twenty_upper_binary_half_index_cases)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

/-- The previous catalog extended by the checked window through half-index 65267. -/
def nearTwentyBinaryHalfIndices : List ℕ :=
  nearEighteenBinaryHalfIndices ++ nearTwentyUpperBinarySurvivors

theorem near_twenty_binary_half_index_count : nearTwentyBinaryHalfIndices.length = 981 := by
  simp only [nearTwentyBinaryHalfIndices, List.length_append, near_eighteen_binary_half_index_count,
    near_twenty_upper_binary_survivor_count]

theorem near_twenty_binary_half_index_bound {s : ℕ} (hs : s ∈ nearTwentyBinaryHalfIndices) :
    s ≤ 65033 := by
  simp only [nearTwentyBinaryHalfIndices, List.mem_append] at hs
  rcases hs with hOld | hUpper
  · exact (near_eighteen_binary_half_index_bound hOld).trans (by decide)
  · exact near_twenty_upper_binary_survivor_le hUpper

/-- The enlarged exponent bound gives membership in the extended catalog in both cores. -/
theorem core45_binary_half_mem_below_130535 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHi : padicValNat 2 n ≤ 130534) :
    padicValNat 2 n / 2 ∈ nearTwentyBinaryHalfIndices ∧ padicValNat 2 n ≤ 130066 := by
  let m := padicValNat 2 n
  let s := m / 2
  change m % 4 = 2 at hm4
  change m ≤ 130534 at hmHi
  change s ∈ nearTwentyBinaryHalfIndices ∧ m ≤ 130066
  by_cases hOld : m ≤ 109630
  · obtain ⟨hMem, hBound⟩ := core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore hOld
    exact ⟨List.mem_append.mpr (Or.inl hMem), hBound.trans (by decide)⟩
  obtain ⟨_, hmCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  change s.Prime ∨ 12530018 ≤ m at hmCases
  have hs : s.Prime := hmCases.resolve_right (by omega)
  have hMod : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hLo : 54816 ≤ s := by dsimp only [s]; omega
  have hHi : s < 65268 := by dsimp only [s]; omega
  have hEven : 2 * s = m := by dsimp only [s]; omega
  have noDivisor : ¬ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
    rintro ⟨d, hd, hdHi, hdDvd⟩
    rw [hEven] at hdDvd
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans (by decide +kernel))).1 hdDvd
  have hKeep := (near_twenty_upper_binary_half_index_cases hs hLo hHi hMod).resolve_right noDivisor
  exact ⟨List.mem_append.mpr (Or.inr hKeep), by
    have := near_twenty_upper_binary_survivor_le hKeep
    omega⟩

#print axioms near_twenty_binary_half_index_count
#print axioms near_twenty_binary_half_index_bound
#print axioms core45_binary_half_mem_below_130535

end OMA.Erdos1052Z11NearTwentyBinaryHalfCatalog
