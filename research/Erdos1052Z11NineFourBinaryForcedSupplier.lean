import Erdos1052Z11NineSophieBinaryFactorCounts
import Erdos1052Z11NineSophieFourBinaryResidues
import Erdos1052Z11NineSophieSmallFirstPrimeSecondWeight
import Erdos1052Z11NineFourBinaryJointPairCofactors
import Erdos1052Z11NineSophieTripleFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourBinaryForcedSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieFourBinaryResidues
  (sophie_four_half_index_avoids_raw_residue sophie_four_raw_low_coin_gap)
open OMA.Erdos1052Z11NineSophieSmallFirstPrimeSecondWeight (second_eleven_factor_after_small_first)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts
  (sophie_element_below_block normalized_sophie_prime_factor_partition prime_factor_card_ge_two)
open OMA.Erdos1052Z11NineFourBinaryJointPairCofactors
  (core45_nine_two_small_eleven_weights_one_small_prime core45_nine_low_weights_pair_product)
open OMA.Erdos1052Z11NineSophiePairBudget (core45_nine_free_small_product_cap)
open OMA.Erdos1052Z11FarBinarySuccessorProductsWithoutLarge (core45_binary_successor_cofactor_without_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private prime_factor_card_ge_three from Erdos1052Z11NineSophieTripleFactors

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 12000

private theorem common_low_factor_cut : (2 : ℕ) * 11 ^ 3 * 10 ^ 508 < 10 ^ 512 := by
  decide +kernel

private theorem common_low_factor_scale : (5 : ℕ) * 10 ^ 512 < 2 ^ 2656 := by
  decide +kernel

private theorem joint_small_pair_scale : (5 : ℕ) * (4 * 11 ^ 262 * 10 ^ 508) < 2 ^ 2656 := by
  decide +kernel

/-- Four large binary factors force a large nonseed to divide a binary successor. -/
theorem core45_nine_four_binary_factors_force_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → B.card = 4 →
      ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T G m e X B N hCount hNine hFour
  by_contra! hNone
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  have hLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  change m % 4 = 2 at hm4
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hHi : u ≤ 106835 := by dsimp only [u]; omega
  have hEnough : 2503 ≤ u := (by decide : 2503 ≤ 2657).trans hLo
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hPower : (2 : ℕ) ^ 2656 ≤ 2 ^ (u - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime := (hP p (hBP hp)).1
  have hNoLarge (p : ℕ) (hp : p ∈ B) : ∀ q ∈ G, ¬ q ∣ p + 1 := by
    intro q hqG hqSucc
    have hqP := hGP hqG
    obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
    have hqEleven := (Finset.mem_filter.mp hqP).2
    have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
      fun hd => hNoBinary q hqPrime hqTwo hqEleven hd p (hBP hp) hqSucc,
      fun hd => hNoEleven q hqPrime hqTwo hqEleven hd p (hBP hp) hqSucc⟩
    exact hNone p hp q hqN hqSucc
  obtain ⟨hBlocks, _, _⟩ := normalized_sophie_blocks_large_product hOdd hEnough
  have hDiv (sign : Bool) : Q sign ∣ ∏ p ∈ B, p := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hQProduct (sign : Bool) : (∏ p ∈ (Q sign).primeFactors, p) = Q sign :=
    (divisor_prime_factors_of_prime_product hPrimes (hDiv sign)).2
  have hLow (sign : Bool) : ∃ p ∈ B, p ∈ (Q sign).primeFactors ∧
      padicValNat 11 (p + 1) ≤ 3 ∧ p < Q sign := by
    have hCheck := sophie_four_half_index_avoids_raw_residue hIndex hLo hHi hOdd sign
    obtain ⟨p, hp, hpDiv, hpVal⟩ :=
      low_eleven_prime_factor_of_sophie_residue hOdd hEnough hProduct hPrimes sign hCheck
    obtain ⟨j, hj, D, hD, hpSucc⟩ :=
      core45_binary_successor_cofactor_without_large h hS hm4 he4 hb hCore hp (hNoLarge p hp)
    have hDProd := core45_nine_free_small_product_cap h hS hm4 he4 hb hCore hCount hNine D hD
    have hJ : (11 : ℕ) ^ j ≤ 11 ^ 3 :=
      Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (hj.trans hpVal)
    have hpCut : p < 10 ^ 512 := calc
      _ ≤ p + 1 := Nat.le_succ _
      _ = 2 * 11 ^ j * ∏ x ∈ D, x := hpSucc
      _ ≤ 2 * 11 ^ 3 * 10 ^ 508 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hJ) hDProd
      _ < _ := common_low_factor_cut
    have hSize : (10 : ℕ) ^ 512 < Q sign :=
      sophie_element_below_block (by omega : 2 ≤ u) hOdd sign (common_low_factor_scale.trans_le hPower)
    have hpLt := hpCut.trans hSize
    exact ⟨p, hp, Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpDiv, (Nat.zero_lt_of_lt hpLt).ne'⟩, hpVal, hpLt⟩
  have hMore (sign : Bool) {p : ℕ} (hp : p ∈ B) (hpFactor : p ∈ (Q sign).primeFactors)
      (hpVal : padicValNat 11 (p + 1) ≤ 3) (hpSmall : p < 10 ^ 258) :
      3 ≤ (Q sign).primeFactors.card := by
    have hGap := sophie_four_raw_low_coin_gap hLo hHi hOdd sign
    obtain ⟨q, hq, hqDiv, hqp, hqVal⟩ :=
      second_eleven_factor_after_small_first hOdd hEnough hProduct hPrimes sign hp
        (Nat.mem_primeFactors.mp hpFactor).2.1 hpSmall hGap
    have hPair := core45_nine_low_weights_pair_product h hS hm4 he4 hb hCore hCount hNine
      hp hq hqp.symm (hNoLarge p hp) (hNoLarge q hq) hpVal hqVal
    have hLt : p * q < Q sign := hPair.trans_lt (sophie_element_below_block (by omega : 2 ≤ u)
      hOdd sign (joint_small_pair_scale.trans_le hPower))
    have hqFactor := Nat.mem_primeFactors.mpr ⟨hPrimes q hq, hqDiv, (Nat.zero_lt_of_lt hLt).ne'⟩
    exact prime_factor_card_ge_three hpFactor hqFactor hqp.symm (hQProduct sign) hLt
  obtain ⟨p, hp, hpFactor, hpVal, hpLt⟩ := hLow true
  obtain ⟨q, hq, hqFactor, hqVal, hqLt⟩ := hLow false
  obtain ⟨hDisjoint, hSum⟩ := normalized_sophie_prime_factor_partition hOdd hEnough hPrimes hProduct
  change (Q true).primeFactors.card + (Q false).primeFactors.card = B.card at hSum
  have hpq : p ≠ q := fun heq => Finset.disjoint_left.mp hDisjoint hpFactor (heq.symm ▸ hqFactor)
  have hpTwo := prime_factor_card_ge_two hpFactor (hQProduct true) hpLt
  have hqTwo := prime_factor_card_ge_two hqFactor (hQProduct false) hqLt
  rcases core45_nine_two_small_eleven_weights_one_small_prime h hS hm4 he4 hb hCore hCount hNine
    hp hq hpq (hNoLarge p hp) (hNoLarge q hq) hpVal hqVal with hpSmall | hqSmall
  · have hpThree := hMore true hp hpFactor hpVal hpSmall
    omega
  · have hqThree := hMore false hq hqFactor hqVal hqSmall
    omega

#print axioms core45_nine_four_binary_factors_force_supplier

end OMA.Erdos1052Z11NineFourBinaryForcedSupplier
