import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11NineTwoBinarySophieResidual
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Erdos1052Z11NearNormalizedSophieBlocks
import Erdos1052Z11NineTwoBinarySophieIndexClassification
import Erdos1052Z11NineThreeBinarySophieResidual
import Erdos1052Z11PrimeFactorsOfThreePrimeProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinarySophieSign

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieNormalizedBlock sophie_normalized_block_eq sophieSuccessorRowCheck sophie_successor_row_sound)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11NineTwoBinarySophieCover (sophie_index_case)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binary_small_divisor_of_row_check)
open OMA.Erdos1052Z11NineTwoBinarySophieResidual (sophie_negative_39937_not_prime)
open OMA.Erdos1052Z11NineThreeBinarySophieResidual (sophie_positive_39937_not_prime)
open OMA.Erdos1052Z11PrimeFactorsOfThreePrimeProduct (prime_or_prime_of_three_prime_product)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- With three large binary factors, both Sophie blocks divide the seed and at least one is prime. -/
theorem core45_nine_three_binary_sophie_prime_sign {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → B.card = 3 →
      (∀ sign, sophieNormalizedBlock s sign ∣ X) ∧
        ((sophieNormalizedBlock s false).Prime ∨ (sophieNormalizedBlock s true).Prime) := by
  intro P T G m s X B hCount hNine hThree
  have hX : (∏ p ∈ B, p) = X :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hsLo : 2503 ≤ s := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).2.1
  change m % 4 = 2 at hm4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hm : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨hProd,hPlus,hMinus⟩ := normalized_sophie_blocks_large_product hsOdd hsLo
  rw [hm] at hProd
  have hsMod : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hPos : sophieNormalizedBlock s true = plusBlock s := sophie_normalized_block_eq hsMod true
  have hNeg : sophieNormalizedBlock s false = minusBlock s := sophie_normalized_block_eq hsMod false
  have hPair : sophieNormalizedBlock s true * sophieNormalizedBlock s false = X := by
    rw [hPos,hNeg]
    exact hProd
  have hPrime (p : ℕ) (hp : p ∈ B) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))
  have hDvd : sophieNormalizedBlock s true * sophieNormalizedBlock s false ∣ ∏ p ∈ B, p := by
    rw [hPair,hX]
  have hPosLo : 1 < sophieNormalizedBlock s true :=
    hPos.symm ▸ ((by decide : 1 ≤ (10 : ℕ) ^ 45).trans_lt hPlus)
  have hNegLo : 1 < sophieNormalizedBlock s false :=
    hNeg.symm ▸ ((by decide : 1 ≤ (10 : ℕ) ^ 45).trans_lt hMinus)
  refine ⟨?_, (prime_or_prime_of_three_prime_product hPrime hThree hDvd hPosLo hNegLo).symm⟩
  intro sign
  rw [← hPair]
  cases sign
  · exact dvd_mul_left _ _
  · exact dvd_mul_right _ _

/-- A checked successor divisor implies compositeness for a Sophie block of the binary seed. -/
theorem sophie_block_not_prime_of_checked_successor {n b s r : ℕ} {sign : Bool}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hBlock : sophieNormalizedBlock s sign ∣ (2 ^ padicValNat 2 n + 1) / 5)
    (hCheck : sophieSuccessorRowCheck s sign r = true) :
    ¬ (sophieNormalizedBlock s sign).Prime := by
  intro hPrime
  obtain ⟨hrPrime,hrOdd,hrEleven,hrSmall,hrDvd⟩ := sophie_successor_row_sound hCheck
  have hrTwo : r ≠ 2 := by have := Nat.odd_iff.mp hrOdd; omega
  exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore hPrime
    (hBlock.trans (dvd_mul_right _ ((1 + 11 ^ n.factorization 11) / 122)))
    hrPrime hrTwo hrEleven hrSmall hrDvd

/-- The interval cover determines which block is prime when there are three large binary factors. -/
theorem core45_nine_three_binary_other_sign_prime {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → B.card = 3 →
      ∃ sign r, sophieSuccessorRowCheck s sign r = true ∧
        ¬ (sophieNormalizedBlock s sign).Prime ∧ (sophieNormalizedBlock s (!sign)).Prime := by
  intro P T G m s X B hCount hNine hThree
  obtain ⟨hDivides,hPrime⟩ :=
    core45_nine_three_binary_sophie_prime_sign h hS hm4 he4 hb hCore hCount hNine hThree
  obtain ⟨hsPrime,hsLo,hsHi⟩ := core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount
  change s.Prime at hsPrime
  have hsMod : s % 8 = 1 ∨ s % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  rcases sophie_index_case hsLo hsHi hsPrime hsMod with ⟨q,hDirect⟩ | ⟨sign,r,hCheck⟩ | hLast
  · exfalso
    change m % 4 = 2 at hm4
    have hM : 2 * s = m := by dsimp only [s]; omega
    have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
    obtain ⟨hqLo,hqHi,hqDvd⟩ := binary_small_divisor_of_row_check hDirect hsOdd
    have hProduct : (∏ p ∈ B, p) = X :=
      (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
    have hAllPrime (p : ℕ) (hp : p ∈ B) : p.Prime ∧ 10 ^ 45 < p := by
      obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)),hpLarge⟩
    rw [hM] at hqDvd
    change q ∣ X at hqDvd
    rw [← hProduct] at hqDvd
    exact not_dvd_large_prime_product hAllPrime hqLo hqHi hqDvd
  · have hComposite := sophie_block_not_prime_of_checked_successor
      h hS hm4 he4 hb hCore (hDivides sign) hCheck
    cases sign
    · exact ⟨false,r,hCheck,hComposite,hPrime.resolve_left hComposite⟩
    · exact ⟨true,r,hCheck,hComposite,hPrime.resolve_right hComposite⟩
  · have hFixed : (sophieNormalizedBlock 39937 false).Prime ∨
        (sophieNormalizedBlock 39937 true).Prime := hLast ▸ hPrime
    exact False.elim (hFixed.elim sophie_negative_39937_not_prime sophie_positive_39937_not_prime)

#print axioms core45_nine_three_binary_sophie_prime_sign
#print axioms sophie_block_not_prime_of_checked_successor
#print axioms core45_nine_three_binary_other_sign_prime

end OMA.Erdos1052Z11NineThreeBinarySophieSign
