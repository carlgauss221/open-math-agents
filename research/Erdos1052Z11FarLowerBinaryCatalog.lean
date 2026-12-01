import Erdos1052Z11FarUpperWindowClosure
import Erdos1052Z11FarMiddleBinaryCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerBinaryCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarUpperWindowClosure (core45_far_m_le_26526_at_eighteen)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
  (binarySurvivors14203 binary_half_index_cases_below_14203 additionalBinarySurvivors14203)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- The binary half-indices left after closing the upper window in the far cores. -/
def farLowerBinaryHalfIndices : List ℕ :=
  [
    2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251, 3761, 4019, 4153,
    4243, 4339, 4561, 5081, 5147, 5227, 5323, 5419, 5827, 5939, 6067, 6163,
    6299, 6323, 6529, 6553, 6563, 6569, 6619, 6691, 6961, 7211, 7219, 7243,
    7321, 7433, 7529, 7561, 7691, 7699, 7817, 7873, 8089, 8171, 8377, 8707,
    8803, 8923, 8929, 9041, 9049, 9403, 9419, 9473, 9497, 9539, 9697, 9769,
    9817, 9851, 9859, 9907, 10193, 10513, 10529, 10651, 10667, 10889, 10891, 10979,
    11027, 11321, 11939, 11969, 11971, 12043, 12161, 12203, 12409, 12457, 12539, 12553,
    12569, 12713, 12763, 12953, 12979, 13003, 13009, 13033, 13049, 13121, 13163, 13259]

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (extensionSurvivors)
open private survivorList from Erdos1052Z11FarBinaryHalfIndexSieve
open private extraTable from Erdos1052Z11FarBinaryHalfIndexExtraSieve
open private legacyWitnesses from Erdos1052Z11FiveLargeBinaryHalfIndexSieve

private def allBinaryCandidates : List ℕ :=
  ((survivorList.filter (fun s => decide
    (s ∉ extraTable.map Prod.fst ∧ s ∉ legacyWitnesses.map Prod.fst))) ++ extensionSurvivors) ++
    additionalBinarySurvivors14203

private def lowerWindowFilter (s : ℕ) : Bool :=
  decide (2503 ≤ s ∧ s ≤ 13263 ∧ (s % 8 = 1 ∨ s % 8 = 3))

private theorem far_lower_binary_half_indices_eq :
    allBinaryCandidates.filter lowerWindowFilter = farLowerBinaryHalfIndices := by
  decide +kernel

private theorem mem_all_binary_candidates {s : ℕ} (hs : s ∈ binarySurvivors14203) :
    s ∈ allBinaryCandidates := by
  rw [binarySurvivors14203] at hs
  rcases Finset.mem_union.mp hs with hs | hs
  · change s ∈ OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve.binarySurvivors9751 at hs
    rw [OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve.binarySurvivors9751] at hs
    apply List.mem_append.mpr
    left
    rcases Finset.mem_union.mp hs with hs | hs
    · apply List.mem_append.mpr
      left
      obtain ⟨hs, hLegacy⟩ := Finset.mem_sdiff.mp hs
      change s ∈ OMA.Erdos1052Z11FarBinaryHalfIndexSieve.binarySurvivors \ (extraTable.map Prod.fst).toFinset at hs
      obtain ⟨hs, hExtra⟩ := Finset.mem_sdiff.mp hs
      apply List.mem_filter.mpr
      exact ⟨List.mem_toFinset.mp hs, decide_eq_true
        ⟨fun h => hExtra (List.mem_toFinset.mpr h), fun h => hLegacy (List.mem_toFinset.mpr h)⟩⟩
    · exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp hs))
  · exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp hs))

theorem far_lower_binary_half_indices_count : farLowerBinaryHalfIndices.length = 96 := by
  decide +kernel

theorem far_lower_binary_half_indices_bounds :
    13259 ∈ farLowerBinaryHalfIndices ∧ ∀ s ∈ farLowerBinaryHalfIndices, s ≤ 13259 := by
  constructor
  · decide +kernel
  · have hCheck : farLowerBinaryHalfIndices.all (fun s => decide (s ≤ 13259)) = true := by
      decide +kernel
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp hCheck s hs)

/-- Both far profiles with at most eighteen exteriors have one of 96 binary
half-indices, and the two-valuation is at most 26518. -/
theorem core45_far_lower_binary_catalog_and_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → padicValNat 2 n / 2 ∈ farLowerBinaryHalfIndices ∧ padicValNat 2 n ≤ 26518 := by
  intro P T hCount
  let m := padicValNat 2 n
  let s := m / 2
  change m % 4 = 2 at hm4
  have hmHi : m ≤ 26526 :=
    core45_far_m_le_26526_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  obtain ⟨hmLo, hs | hmLarge⟩ :=
    core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore
  · change 5006 ≤ m at hmLo
    change s.Prime at hs
    have hSLo : 2503 ≤ s := by dsimp only [s]; omega
    have hSHi : s ≤ 13263 := by dsimp only [s]; omega
    have hSM : 2 * s = m := by dsimp only [s]; omega
    have hMod : s % 8 = 1 ∨ s % 8 = 3 :=
      core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
    have hsOld : s ∈ binarySurvivors14203 := by
      refine (binary_half_index_cases_below_14203 hs hSLo (by omega)).resolve_right ?_
      rintro ⟨d, hd, hdHi, hdDvd⟩
      rw [hSM] at hdDvd
      exact (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
        (hdHi.trans_le (by decide +kernel))).1 hdDvd
    have hsNew : s ∈ farLowerBinaryHalfIndices := by
      rw [← far_lower_binary_half_indices_eq]
      exact List.mem_filter.mpr ⟨mem_all_binary_candidates hsOld, decide_eq_true ⟨hSLo, hSHi, hMod⟩⟩
    exact ⟨hsNew, by have := far_lower_binary_half_indices_bounds.2 s hsNew; omega⟩
  · change 12530018 ≤ m at hmLarge
    omega

#print axioms far_lower_binary_half_indices_count
#print axioms core45_far_lower_binary_catalog_and_bound

end OMA.Erdos1052Z11FarLowerBinaryCatalog
