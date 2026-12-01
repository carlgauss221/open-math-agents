import Erdos1052Z11FarHighBinaryClosure
import Erdos1052Z11FarMiddleBinaryDivisorCertificate
import Erdos1052Z11SixLargeBinaryHalfIndexSieve
import Erdos1052Z11BinaryHalfModEight

namespace OMA.Erdos1052Z11FarMiddleBinaryCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarHighBinaryClosure (core45_far_m_le_48490_at_eighteen)
open OMA.Erdos1052Z11FarMiddleBinaryDivisorCertificate
  (farMiddleBinarySurvivors far_middle_binary_half_index_cases far_middle_binary_survivor_count)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (binarySurvivors14203 additionalBinarySurvivors14203 binary_half_index_cases_below_14203)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySurvivors9751 extensionSurvivors)
open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve (furtherBinarySurvivors)
open OMA.Erdos1052Z11FarBinaryHalfIndexSieve (binarySurvivors)
open private survivorList from Erdos1052Z11FarBinaryHalfIndexSieve
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private def lowerWindowIndices : List ℕ :=
  [13337, 13457, 13619, 13633, 13723, 13763, 13841, 13873, 13907, 14057]

private theorem older_window_lt {s : ℕ} (hs : s ∈ binarySurvivors9751) : s < 9751 := by
  rw [binarySurvivors9751] at hs
  rcases Finset.mem_union.mp hs with hOld | hExtension
  · have hOriginal := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hOld).1).1
    change s ∈ binarySurvivors at hOriginal
    have hList : s ∈ survivorList := List.mem_toFinset.mp hOriginal
    have hCheck : survivorList.all (fun s => decide (s < 9751)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck s hList)
  · have hCheck : extensionSurvivors.all (fun s => decide (s < 9751)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hCheck s (List.mem_toFinset.mp hExtension))

private theorem lower_window_indices_eq :
    additionalBinarySurvivors14203.filter (fun s => decide (13265 ≤ s ∧ (s % 8 = 1 ∨ s % 8 = 3))) =
      lowerWindowIndices := by
  decide +kernel

/-- Binary half-indices retained in the upper range for the far profiles. -/
def farMiddleBinaryHalfIndices : List ℕ := lowerWindowIndices ++ farMiddleBinarySurvivors

theorem far_middle_binary_catalog_count : farMiddleBinaryHalfIndices.length = 215 := by
  rw [farMiddleBinaryHalfIndices, List.length_append, far_middle_binary_survivor_count]
  decide +kernel

theorem far_middle_binary_catalog_nodup : farMiddleBinaryHalfIndices.Nodup := by
  have hIncreasing : farMiddleBinaryHalfIndices.IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp hIncreasing).imp (fun hp => Nat.ne_of_lt hp)

theorem far_middle_binary_catalog_bounds :
    24179 ∈ farMiddleBinaryHalfIndices ∧ ∀ s ∈ farMiddleBinaryHalfIndices, s ≤ 24179 := by
  constructor
  · decide +kernel
  · have hBound : farMiddleBinaryHalfIndices.all (fun s => decide (s ≤ 24179)) = true := by
      decide +kernel
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp hBound s hs)

/-- The binary valuation has a prime half-index in the 215-entry catalog. -/
theorem core45_far_binary_half_mem_at_26530 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let s := m / 2
    T.card ≤ 18 → 26530 ≤ m → s.Prime ∧ s ∈ farMiddleBinaryHalfIndices := by
  intro P T m s hCount hm
  change m % 4 = 2 at hm4
  have hmHi : m ≤ 48490 := core45_far_m_le_48490_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  have hs : s.Prime :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).2.resolve_right
      (by change ¬ 12530018 ≤ m; omega)
  have hsMod : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hsLo : 13265 ≤ s := by dsimp [s]; omega
  have hsHi : s < 24247 := by dsimp [s]; omega
  have noDivisor : ¬ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
    rintro ⟨d, hd, hdHi, hdDvd⟩
    rw [show 2 * s = m by dsimp [s]; omega] at hdDvd
    exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide +kernel))).1 hdDvd
  refine ⟨hs, ?_⟩
  by_cases hsEarly : s < 14203
  · have hMem := (binary_half_index_cases_below_14203 hs (by omega) hsEarly).resolve_right noDivisor
    rcases Finset.mem_union.mp hMem with hOld | hAdd
    · exact ((older_window_lt hOld).not_ge (by omega)).elim
    · apply List.mem_append.mpr
      left
      rw [← lower_window_indices_eq, List.mem_filter]
      exact ⟨List.mem_toFinset.mp hAdd, decide_eq_true ⟨hsLo, hsMod⟩⟩
  · have hMem := (far_middle_binary_half_index_cases hs (by omega) hsHi hsMod).resolve_right noDivisor
    exact List.mem_append.mpr (Or.inr hMem)

/-- The greatest half-index in the catalog improves the binary exponent bound. -/
theorem core45_far_m_le_48358_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → padicValNat 2 n ≤ 48358 := by
  intro P T hCount
  by_cases hm : 26530 ≤ padicValNat 2 n
  · have hMem := (core45_far_binary_half_mem_at_26530 h hS hm4 he4 hb hCore hAbsent hCount hm).2
    have hs := far_middle_binary_catalog_bounds.2 _ hMem
    omega
  · omega

#print axioms far_middle_binary_catalog_count
#print axioms far_middle_binary_catalog_nodup
#print axioms far_middle_binary_catalog_bounds
#print axioms core45_far_binary_half_mem_at_26530
#print axioms core45_far_m_le_48358_at_eighteen

end OMA.Erdos1052Z11FarMiddleBinaryCatalog
