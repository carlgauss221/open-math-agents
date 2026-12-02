import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Erdos1052Z11NearNormalizedSophieBlocks
import Erdos1052Z11NearSophieSuccessorRows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoBinarySophieSuccessors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieNormalizedBlock sophie_normalized_block_eq sophieSuccessorRowCheck sophie_successor_row_sound)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private prime_factors_of_two_prime_product from Erdos1052Z11NearEighteenSophieSupport

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- With exactly two large binary factors, each normalized Sophie block is prime. -/
theorem core45_nine_two_binary_sophie_blocks_prime {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → B.card = 2 →
      ∀ sign : Bool, (sophieNormalizedBlock s sign).Prime ∧ sophieNormalizedBlock s sign ∣ X := by
  intro P T G m s X B hCount hNine hTwo sign
  have hX : (∏ p ∈ B, p) = X :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hsLo : 2503 ≤ s := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).2.1
  change m % 4 = 2 at hm4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hm : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨hProd,hPlus,hMinus⟩ := normalized_sophie_blocks_large_product hsOdd hsLo
  rw [hm] at hProd
  have hPrime (p : ℕ) (hp : p ∈ B) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))
  have hBlocksDvd : plusBlock s * minusBlock s ∣ ∏ p ∈ B, p := by rw [hProd,hX]
  obtain ⟨hPrimePlus,hPrimeMinus⟩ := prime_factors_of_two_prime_product hPrime hTwo hBlocksDvd
    ((by decide : 1 ≤ (10 : ℕ) ^ 45).trans_lt hPlus)
    ((by decide : 1 ≤ (10 : ℕ) ^ 45).trans_lt hMinus)
  have hsMod : s % 8 = 1 ∨ s % 8 = 3 := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  rw [sophie_normalized_block_eq hsMod]
  cases sign
  · exact ⟨hPrimeMinus, by change minusBlock s ∣ (2 ^ m + 1) / 5; rw [← hProd]; exact dvd_mul_left _ _⟩
  · exact ⟨hPrimePlus, by change plusBlock s ∣ (2 ^ m + 1) / 5; rw [← hProd]; exact dvd_mul_right _ _⟩

/-- A checked successor divisor rules out its half-index when both normalized blocks are prime. -/
theorem core45_nine_two_binary_half_avoids_sophie_check {n b r : ℕ} {sign : Bool}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → G.card = 9 → B.card = 2 → sophieSuccessorRowCheck (m / 2) sign r ≠ true := by
  intro P T G m X B hCount hNine hTwo hCheck
  obtain ⟨hBlockPrime,hBlockDvd⟩ := core45_nine_two_binary_sophie_blocks_prime
    h hS hm4 he4 hb hCore hCount hNine hTwo sign
  obtain ⟨hrPrime,hrOdd,hrEleven,hrSmall,hrDvd⟩ := sophie_successor_row_sound hCheck
  have hrTwo : r ≠ 2 := by have := Nat.odd_iff.mp hrOdd; omega
  exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore hBlockPrime
    (hBlockDvd.trans (dvd_mul_right X ((1 + 11 ^ n.factorization 11) / 122)))
    hrPrime hrTwo hrEleven hrSmall hrDvd

#print axioms core45_nine_two_binary_sophie_blocks_prime
#print axioms core45_nine_two_binary_half_avoids_sophie_check

end OMA.Erdos1052Z11NineTwoBinarySophieSuccessors
