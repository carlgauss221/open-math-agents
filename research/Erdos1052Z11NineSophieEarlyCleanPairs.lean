import Erdos1052Z11NineCleanSophieBlock
import Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
import Erdos1052Z11NineSophieEarlyCleanResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieEarlyCleanPairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
  (core45_single_large_nonseed_no_binary_supplier_at_twenty)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieSecondWeightFactor (second_eleven_prime_factor_of_sophie_gap)
open OMA.Erdos1052Z11NineSophieEarlyCleanResidues
  (sophie_early_clean_avoids_raw_residue sophie_early_clean_raw_second_weight_gap)
open OMA.Erdos1052Z11NineSophiePairBudget (core45_nine_free_small_product_cap)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_binary_successor_cofactor_without_large)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private small_eleven_factor_cut from Erdos1052Z11NineFiveBinarySupplierAboveFloor

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

/-- With a unique large nonseed, each early normalized Sophie block has two
distinct factors with small eleven weights. -/
theorem core45_nine_one_nonseed_early_sophie_low_pair {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    let Q := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → N.card = 1 → 2657 ≤ m / 2 → m / 2 ≤ 4156 →
      ∃ p q : ℕ, p ∈ Q.primeFactors ∧ q ∈ Q.primeFactors ∧ p ∈ B ∧ q ∈ B ∧ p ≠ q ∧
        padicValNat 11 (p + 1) ≤ 3 ∧ padicValNat 11 (q + 1) ≤ 498 := by
  intro P T G m X B N Q hCount hNine hN huLo huHi
  let u := m / 2
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := Nat.le_trans (by decide : 2503 ≤ 2657) huLo
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hBP hp)))
  have hSmallResidue := sophie_early_clean_avoids_raw_residue huLo huHi huOdd sign
  obtain ⟨p, hp, hpDiv, hpVal⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProduct hPrimes sign hSmallResidue
  have hpClean := core45_single_large_nonseed_no_binary_supplier_at_twenty
    h hS hm4 he4 hb hCore hCount hN p hp
  obtain ⟨j, hj, D, hD, hpSucc⟩ :=
    core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp hpClean
  have hDProd := core45_nine_free_small_product_cap h hS hm4 he4 hb hCore hCount hNine D hD
  have hJ : (11 : ℕ) ^ j ≤ 11 ^ 3 :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (hj.trans hpVal)
  have hpCut : p < 10 ^ 512 := calc
    _ ≤ p + 1 := Nat.le_succ _
    _ = 2 * 11 ^ j * ∏ x ∈ D, x := hpSucc
    _ ≤ 2 * 11 ^ 3 * 10 ^ 508 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hJ) hDProd
    _ < _ := small_eleven_factor_cut
  have hGap := sophie_early_clean_raw_second_weight_gap huLo huHi huOdd sign
  obtain ⟨q, hq, hqDiv, hqp, hqVal⟩ :=
    second_eleven_prime_factor_of_sophie_gap huOdd huEnough hProduct hPrimes sign hp hpDiv hpCut hGap
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hNZ : Q ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  have hpFactor : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpDiv, hNZ⟩
  have hqFactor : q ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hPrimes q hq, hqDiv, hNZ⟩
  exact ⟨p, q, hpFactor, hqFactor, hp, hq, hqp.symm, hpVal, hqVal⟩

#print axioms core45_nine_one_nonseed_early_sophie_low_pair

end OMA.Erdos1052Z11NineSophieEarlyCleanPairs
