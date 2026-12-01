import Erdos1052Z11NearUpperBinaryDivisorCertificate
import Erdos1052Z11FarHighBinaryDivisorCertificate
import Erdos1052Z11FarMiddleBinaryDivisorCertificate
import Erdos1052Z11SixLargeBinaryHalfIndexSieve
import Erdos1052Z11BinaryHalfModEight

namespace OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (binarySurvivors14203 binary_half_index_cases_below_14203)
open OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate
  (farMiddleBinarySurvivors far_middle_binary_half_index_cases)
open OMA.Erdos1052Z11FarHighBinaryDivisorCertificate
  (farHighBinarySurvivors far_high_binary_half_index_cases)
open OMA.Erdos1052Z11NearUpperBinaryDivisorCertificate
  (nearUpperBinarySurvivors near_upper_binary_half_index_cases)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

private def earlyBinaryHalfIndices : List ℕ :=
  [2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217,
   3251, 3761, 4019, 4153, 4243, 4339, 4561, 5081,
   5147, 5227, 5323, 5419, 5827, 5939, 6067, 6163,
   6299, 6323, 6529, 6553, 6563, 6569, 6619, 6691,
   6961, 7211, 7219, 7243, 7321, 7433, 7529, 7561,
   7691, 7699, 7817, 7873, 8089, 8171, 8377, 8707,
   8803, 8923, 8929, 9041, 9049, 9403, 9419, 9473,
   9497, 9539, 9697, 9769, 9817, 9851, 9859, 9907,
   10193, 10513, 10529, 10651, 10667, 10889, 10891, 10979,
   11027, 11321, 11939, 11969, 11971, 12043, 12161, 12203,
   12409, 12457, 12539, 12553, 12569, 12713, 12763, 12953,
   12979, 13003, 13009, 13033, 13049, 13121, 13163, 13259,
   13337, 13457, 13619, 13633, 13723, 13763, 13841, 13873,
   13907, 14057]

private theorem early_binary_half_indices_eq :
    earlyBinaryHalfIndices.toFinset = binarySurvivors14203.filter (fun s => s % 8 = 1 ∨ s % 8 = 3) := by
  decide +kernel

/-- The binary half-indices retained by the small-divisor and residue
checks up to the enlarged exponent bound. -/
def nearEighteenBinaryHalfIndices : List ℕ :=
  earlyBinaryHalfIndices ++
    (farMiddleBinarySurvivors ++ (farHighBinarySurvivors ++ nearUpperBinarySurvivors))

theorem near_eighteen_binary_half_index_count : nearEighteenBinaryHalfIndices.length = 904 := by
  decide +kernel

theorem near_eighteen_binary_half_index_bound {s : ℕ} (hs : s ∈ nearEighteenBinaryHalfIndices) :
    s ≤ 54721 :=
  of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : nearEighteenBinaryHalfIndices.all (fun x => decide (x ≤ 54721)) = true) s hs)

/-- A bounded binary exponent in either core has its half-index in
the combined catalog. -/
theorem core45_binary_half_mem_below_109631 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmHi : padicValNat 2 n ≤ 109630) :
    padicValNat 2 n / 2 ∈ nearEighteenBinaryHalfIndices ∧ padicValNat 2 n ≤ 109442 := by
  let m := padicValNat 2 n
  let s := m / 2
  change m % 4 = 2 at hm4
  change m ≤ 109630 at hmHi
  change s ∈ nearEighteenBinaryHalfIndices ∧ m ≤ 109442
  obtain ⟨hmLo, hmCases⟩ := core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  change 5006 ≤ m at hmLo
  change s.Prime ∨ 12530018 ≤ m at hmCases
  have hs : s.Prime := hmCases.resolve_right (by omega)
  have hMod : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hLo : 2503 ≤ s := by dsimp only [s]; omega
  have hHi : s < 54816 := by dsimp only [s]; omega
  have hEven : 2 * s = m := by dsimp only [s]; omega
  have noDivisor : ¬ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
    rintro ⟨d, hd, hdHi, hdDvd⟩
    rw [hEven] at hdDvd
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans (by decide +kernel))).1 hdDvd
  have hMem : s ∈ nearEighteenBinaryHalfIndices := by
    simp only [nearEighteenBinaryHalfIndices, List.mem_append]
    by_cases hFirst : s < 14203
    · left
      apply List.mem_toFinset.mp
      rw [early_binary_half_indices_eq]
      exact Finset.mem_filter.mpr
        ⟨(binary_half_index_cases_below_14203 hs hLo hFirst).resolve_right noDivisor, hMod⟩
    by_cases hMiddle : s < 24247
    · exact Or.inr (Or.inl
        ((far_middle_binary_half_index_cases hs (by omega) hMiddle hMod).resolve_right noDivisor))
    by_cases hHigh : s < 52109
    · exact Or.inr (Or.inr (Or.inl
        ((far_high_binary_half_index_cases hs (by omega) hHigh hMod).resolve_right noDivisor)))
    · exact Or.inr (Or.inr (Or.inr
        ((near_upper_binary_half_index_cases hs (by omega) hHi hMod).resolve_right noDivisor)))
  exact ⟨hMem, by have := near_eighteen_binary_half_index_bound hMem; omega⟩

#print axioms near_eighteen_binary_half_index_count
#print axioms near_eighteen_binary_half_index_bound
#print axioms core45_binary_half_mem_below_109631

end OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
