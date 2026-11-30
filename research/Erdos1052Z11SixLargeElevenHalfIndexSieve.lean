import Erdos1052Z11SixLargePrimeElevenHalf
import Erdos1052Z11FiveLargeHalfIndexCases
import Erdos1052Z11SixLargeElevenHalfIndexCounts
import Erdos1052Z11ElevenHalfIndex61390Rows1
import Erdos1052Z11ElevenHalfIndex61390Rows2
import Erdos1052Z11ElevenHalfIndex61390Rows3
import Erdos1052Z11ElevenHalfIndex61390Rows4
import Erdos1052Z11ElevenHalfIndex61390Rows5
import Erdos1052Z11ElevenHalfIndex61390Rows6
import Erdos1052Z11ElevenHalfIndex61390Rows7
import Erdos1052Z11ElevenHalfIndex61390Rows8
import Erdos1052Z11ElevenHalfIndex61390Rows9
import Erdos1052Z11ElevenHalfIndex61390Rows10
import Erdos1052Z11ElevenHalfIndex61390Rows11
import Erdos1052Z11ElevenHalfIndex61390Rows12
import Erdos1052Z11ElevenHalfIndex61390Rows13
import Erdos1052Z11ElevenHalfIndex61390Rows14
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenBound
  (core45_e_lt_122779_at_six_large core45_far_e_lt_121402_at_six_large)
open OMA.Erdos1052Z11SixLargePrimeElevenHalf (core45_eleven_half_prime_at_six_large)
open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor index_slice_cases_of_checked_for)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor eleven_witness_dvd_of_check_for)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private core45_eleven_half_index_mem_of_lt_38890 from Erdos1052Z11FiveLargeHalfIndexCases

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

private theorem checked_window_of_block {j block : ℕ} (hBlock : block < 14)
    (hLo : 24 * block ≤ j) (hHi : j < 24 * (block + 1)) (hRange : j < 328) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock block) (elevenWitnessValidFor 17)
      (19445 + 128 * j) rows = true := by
  interval_cases block
  · exact eleven_61390_block_0_checked (by omega) (by omega)
  · exact eleven_61390_block_1_checked (by omega) (by omega)
  · exact eleven_61390_block_2_checked (by omega) (by omega)
  · exact eleven_61390_block_3_checked (by omega) (by omega)
  · exact eleven_61390_block_4_checked (by omega) (by omega)
  · exact eleven_61390_block_5_checked (by omega) (by omega)
  · exact eleven_61390_block_6_checked (by omega) (by omega)
  · exact eleven_61390_block_7_checked (by omega) (by omega)
  · exact eleven_61390_block_8_checked (by omega) (by omega)
  · exact eleven_61390_block_9_checked (by omega) (by omega)
  · exact eleven_61390_block_10_checked (by omega) (by omega)
  · exact eleven_61390_block_11_checked (by omega) (by omega)
  · exact eleven_61390_block_12_checked (by omega) (by omega)
  · exact eleven_61390_block_13_checked (by omega) (by omega)

/-- In the new window, a prime eleven half-index either belongs to the catalog
or has a checked nontrivial divisor of its normalized eleven seed below the cutoff. -/
theorem eleven_half_index_cases_in_extension {t : ℕ} (ht : t.Prime) (hLo : 19445 ≤ t)
    (hHi : t < 61390) : t ∈ additionalElevenSurvivors61390 ∨
      ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (1 + 11 ^ (2 * t)) / 122 := by
  let j := (t - 19445) / 128
  let block := j / 24
  have hj : j < 328 := by dsimp only [j]; omega
  have hBlock : block < 14 := by dsimp only [block]; omega
  have hBlockLo : 24 * block ≤ j := by dsimp only [block]; omega
  have hBlockHi : j < 24 * (block + 1) := by dsimp only [block]; omega
  have hStart : 19445 + 128 * j ≤ t := by dsimp only [j]; omega
  have hEnd : t < 19445 + 128 * j + 128 := by dsimp only [j]; omega
  rcases index_slice_cases_of_checked_for
      (checked_window_of_block hBlock hBlockLo hBlockHi hj) (by omega)
      ht hStart hEnd hHi (by omega) with htKeep | hWitness
  · exact Or.inl (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨block, List.mem_range.mpr hBlock, htKeep⟩))
  · obtain ⟨d, hd⟩ := hWitness
    have hPow : 2 * t < (2 : ℕ) ^ 17 := by
      change 2 * t < 131072
      omega
    exact Or.inr ⟨d, eleven_witness_dvd_of_check_for hPow hd⟩

/-- The eleven half-index belongs to the extended catalog in either 45-prime core
with at most eighteen exteriors and at most six large ones. -/
theorem core45_eleven_half_index_mem_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      n.factorization 11 / 2 ∈ elevenSurvivors61390 := by
  dsimp only
  intro hCount hG
  rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with he | he | he
  · rw [he]
    exact Finset.mem_union_left _ (Finset.mem_insert_self 191 _)
  · rw [he]
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self 193 _))
  have heHi := core45_e_lt_122779_at_six_large h hS hm4 he4 hb hCore hCount hG
  have htPrime := core45_eleven_half_prime_at_six_large h hS hm4 he4 hb hCore hCount hG
  by_cases heOld : n.factorization 11 < 38890
  · have htOld := core45_eleven_half_index_mem_of_lt_38890
      h hS hm4 he4 hb hCore he heOld htPrime
    exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htOld))
  rcases eleven_half_index_cases_in_extension htPrime (by omega) (by omega) with htKeep | hWitness
  · exact Finset.mem_union_right _ htKeep
  · obtain ⟨d, hd, hdHi, hdDvd⟩ := hWitness
    rw [show 2 * (n.factorization 11 / 2) = n.factorization 11 by omega] at hdDvd
    exact False.elim ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
      (hdHi.trans_le (by decide +kernel))).2 hdDvd)

/-- The tighter eleven exponent bound selects the far catalog. -/
theorem core45_far_eleven_half_index_mem_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 →
      n.factorization 11 / 2 ∈ farElevenSurvivors60701 := by
  dsimp only
  intro hCount hG
  have he := core45_far_e_lt_121402_at_six_large h hS hm4 he4 hb hCore hAbsent hCount hG
  exact Finset.mem_filter.mpr
    ⟨core45_eleven_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG, by omega⟩

#print axioms core45_eleven_half_index_mem_at_six_large
#print axioms core45_far_eleven_half_index_mem_at_six_large

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
