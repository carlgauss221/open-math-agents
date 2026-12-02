import Erdos1052Z11NineThreeBinarySophieExclusions
import Erdos1052Z11NineThreeBinaryCandidateData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryRefinedAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binary_small_divisor_of_row_check)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11NineTwoBinarySophieResidual (sophie_negative_39937_not_prime)
open OMA.Erdos1052Z11NineThreeBinarySophieResidual (sophie_positive_39937_not_prime)
open OMA.Erdos1052Z11NineThreeBinarySophieSign
  (core45_nine_three_binary_sophie_prime_sign sophie_block_not_prime_of_checked_successor)
open OMA.Erdos1052Z11NineThreeBinarySophieExclusions (core45_nine_three_binary_avoids_paired_successor_rows)
open OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys (old_sophie_witness_key_case)
open OMA.Erdos1052Z11NineThreeBinaryExtraSophiePairs (extra_paired_sophie_sign_checks)
open OMA.Erdos1052Z11NineThreeBinaryCandidateData
  (remainingThreeBinaryIndices old_sophie_witness_index_partition remaining_three_binary_index_bounds)
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

/-- With exactly three large binary factors in either nine-large profile,
the binary half-index lies in the certified 288-element set. -/
theorem core45_nine_three_binary_half_in_refined_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let s := m / 2
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 9 → B.card = 3 → s ∈ remainingThreeBinaryIndices := by
  intro P T G m s X B hCount hNine hThree
  obtain ⟨hBlocks,hPrime⟩ :=
    core45_nine_three_binary_sophie_prime_sign h hS hm4 he4 hb hCore hCount hNine hThree
  obtain ⟨hsPrime,hsLo,hsHi⟩ := core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount
  have hsMod : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  change s.Prime at hsPrime
  rcases old_sophie_witness_key_case hsLo hsHi hsPrime hsMod with ⟨q,hDirect⟩ | hKey | hFixed
  · exfalso
    change m % 4 = 2 at hm4
    have hm : 2 * s = m := by dsimp only [s]; omega
    have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
    obtain ⟨hqLo,hqHi,hqDvd⟩ := binary_small_divisor_of_row_check hDirect hsOdd
    have hProduct : (∏ p ∈ B, p) = X :=
      (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
    have hPrimeB (p : ℕ) (hp : p ∈ B) : p.Prime ∧ 10 ^ 45 < p := by
      obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)),hpLarge⟩
    rw [hm] at hqDvd
    change q ∣ X at hqDvd
    rw [← hProduct] at hqDvd
    exact not_dvd_large_prime_product hPrimeB hqLo hqHi hqDvd
  · rcases old_sophie_witness_index_partition hKey with hOld | ⟨rMinus,rPlus,hPair⟩ | hRemain
    · exact (core45_nine_three_binary_avoids_paired_successor_rows
        h hS hm4 he4 hb hCore hCount hNine hThree hOld).elim
    · obtain ⟨hMinus,hPlus⟩ := extra_paired_sophie_sign_checks hPair
      exact False.elim (hPrime.elim
        (sophie_block_not_prime_of_checked_successor h hS hm4 he4 hb hCore (hBlocks false) hMinus)
        (sophie_block_not_prime_of_checked_successor h hS hm4 he4 hb hCore (hBlocks true) hPlus))
    · exact hRemain
  · have hFixedPrime : (sophieNormalizedBlock 39937 false).Prime ∨
        (sophieNormalizedBlock 39937 true).Prime := hFixed ▸ hPrime
    exact False.elim (hFixedPrime.elim sophie_negative_39937_not_prime sophie_positive_39937_not_prime)

/-- The endpoints of the certified half-index set give explicit two-adic bounds. -/
theorem core45_nine_three_binary_valuation_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 9 → B.card = 3 → 5314 ≤ m ∧ m ≤ 213442 := by
  intro P T G m B hCount hNine hThree
  have hIndex := core45_nine_three_binary_half_in_refined_catalog
    h hS hm4 he4 hb hCore hCount hNine hThree
  obtain ⟨hLo,hHi⟩ := remaining_three_binary_index_bounds hIndex
  change 2657 ≤ m / 2 at hLo
  change m / 2 ≤ 106721 at hHi
  change m % 4 = 2 at hm4
  omega

#print axioms core45_nine_three_binary_half_in_refined_catalog
#print axioms core45_nine_three_binary_valuation_bounds

end OMA.Erdos1052Z11NineThreeBinaryRefinedAtTwenty
