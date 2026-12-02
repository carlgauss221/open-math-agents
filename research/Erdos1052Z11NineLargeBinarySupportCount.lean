import Erdos1052Z11NineTwoBinarySophieSuccessors
import Erdos1052Z11NineTwoBinarySophieIndexClassification
import Erdos1052Z11NineTwoBinarySophieResidual
import Erdos1052Z11SevenLargeBinaryBoundAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineLargeBinarySupportCount

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binary_small_divisor_of_row_check)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11NineTwoBinarySophieCover (sophie_index_case)
open OMA.Erdos1052Z11NineTwoBinarySophieSuccessors
  (core45_nine_two_binary_sophie_blocks_prime core45_nine_two_binary_half_avoids_sophie_check)
open OMA.Erdos1052Z11NineTwoBinarySophieResidual (sophie_negative_39937_not_prime)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- For both profiles the successor exclusions leave only 39937 in the two-factor case. -/
theorem core45_nine_two_binary_half_eq_39937 {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → B.card = 2 → s = 39937 := by
  intro P T G m s X B hCount hNine hTwo
  obtain ⟨hsPrime,hsLo,hsHi⟩ := core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount
  change s.Prime at hsPrime
  have hsMod : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  rcases sophie_index_case hsLo hsHi hsPrime hsMod with ⟨q,hDirect⟩ | ⟨sign,r,hSophie⟩ | hLast
  · exfalso
    change m % 4 = 2 at hm4
    have hM : 2 * s = m := by dsimp only [s]; omega
    have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
    obtain ⟨hqLo,hqHi,hqDvd⟩ := binary_small_divisor_of_row_check hDirect hsOdd
    have hProduct : (∏ p ∈ B, p) = X :=
      (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
    have hPrime (p : ℕ) (hp : p ∈ B) : p.Prime ∧ 10 ^ 45 < p := by
      obtain ⟨hpT, hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)), hpLarge⟩
    rw [hM] at hqDvd
    change q ∣ X at hqDvd
    rw [← hProduct] at hqDvd
    exact not_dvd_large_prime_product hPrime hqLo hqHi hqDvd
  · exact (core45_nine_two_binary_half_avoids_sophie_check
      h hS hm4 he4 hb hCore hCount hNine hTwo hSophie).elim
  · exact hLast

/-- At least three of the nine large exterior primes divide the normalized binary seed.
Each of the other two support classes contains at most five primes. -/
theorem core45_nine_large_binary_support_count {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → 3 ≤ B.card ∧ E.card ≤ 5 ∧ N.card ≤ 5 := by
  intro P T G m e B E N hCount hNine
  obtain ⟨_,_,hSum,hB,hE,hN⟩ := core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore
    hCount (show 6 ≤ G.card by omega)
  change B.card + E.card + N.card = G.card at hSum
  change 2 ≤ B.card at hB
  change 1 ≤ E.card at hE
  change 1 ≤ N.card at hN
  have hThree : 3 ≤ B.card := by
    by_contra hTooFew
    have hTwo : B.card = 2 := by omega
    have hs : m / 2 = 39937 :=
      core45_nine_two_binary_half_eq_39937 h hS hm4 he4 hb hCore hCount hNine hTwo
    have hPrime : (sophieNormalizedBlock (m / 2) false).Prime :=
      (core45_nine_two_binary_sophie_blocks_prime
        h hS hm4 he4 hb hCore hCount hNine hTwo false).1
    rw [hs] at hPrime
    exact sophie_negative_39937_not_prime hPrime
  exact ⟨hThree, by omega, by omega⟩

#print axioms core45_nine_two_binary_half_eq_39937
#print axioms core45_nine_large_binary_support_count

end OMA.Erdos1052Z11NineLargeBinarySupportCount
