import Erdos1052Z11NineSophieEarlyBlockBounds
import Erdos1052Z11NineSophieEarlyCleanResidues
import Erdos1052Z11NineSophieSecondWeightFactor
import Erdos1052Z11NineFiveBinarySupplierAboveFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineEarlyCleanPairBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieSecondWeightFactor (second_eleven_prime_factor_of_sophie_gap)
open OMA.Erdos1052Z11NineSophieEarlyCleanResidues
  (sophie_early_clean_avoids_raw_residue sophie_early_clean_raw_second_weight_gap)
open OMA.Erdos1052Z11NineSophieEarlyBlockBounds (early_two_factor_opposite_cofactor_bound)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private small_eleven_factor_cut from Erdos1052Z11NineFiveBinarySupplierAboveFloor

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

/-- A single early Sophie block with clean successors and at most two
prime factors bounds the joint cofactors outside that block. -/
theorem core45_nine_early_clean_pair_budget {n b : ℕ} {cf : ℕ → ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    let Q := if sign then plusBlock u else minusBlock u
    let F := Q.primeFactors
    T.card ≤ 20 → G.card = 9 → 2657 ≤ u → u ≤ 4156 →
      (∀ p ∈ G, 0 < cf p) → (∏ p ∈ G, cf p) ≤ 10 ^ 508 →
      (∀ p ∈ F, p + 1 = 2 * 11 ^ padicValNat 11 (p + 1) * cf p) →
      F.card ≤ 2 →
      (∏ p ∈ G \ F, cf p) ≤ 2 ^ 638 ∧
        (u ≤ 2788 → (∏ p ∈ G \ F, cf p) ≤ 2 ^ 465) := by
  intro P T G m u Q F hCount hNine huLo huHi hPositive hBudget hClean hCard
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hBProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP (hBG hp))))
  obtain ⟨hBlocks, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hQDiv : Q ∣ ∏ p ∈ B, p := by
    rw [hBProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hQNZ : Q ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  obtain ⟨hFB, hFProduct⟩ := divisor_prime_factors_of_prime_product hPrimes hQDiv
  change F ⊆ B at hFB
  change (∏ p ∈ F, p) = Q at hFProduct
  have hFG : F ⊆ G := hFB.trans hBG
  have hFirstResidue := sophie_early_clean_avoids_raw_residue huLo huHi huOdd sign
  obtain ⟨p, hpB, hpDiv, hpVal⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hBProduct hPrimes sign hFirstResidue
  have hpF : p ∈ F := Nat.mem_primeFactors.mpr ⟨hPrimes p hpB, hpDiv, hQNZ⟩
  have hpCofactor : cf p ≤ 10 ^ 508 :=
    (Finset.single_le_prod' (f := cf) (fun v hv => Nat.succ_le_of_lt (hPositive v hv))
      (hFG hpF)).trans hBudget
  have hpCut : p < 10 ^ 512 := calc
    _ ≤ p + 1 := Nat.le_succ _
    _ = 2 * 11 ^ padicValNat 11 (p + 1) * cf p := hClean p hpF
    _ ≤ 2 * 11 ^ 3 * 10 ^ 508 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hpVal)) hpCofactor
    _ < _ := small_eleven_factor_cut
  have hGap := sophie_early_clean_raw_second_weight_gap huLo huHi huOdd sign
  obtain ⟨q, hqB, hqDiv, hqp, hqVal⟩ :=
    second_eleven_prime_factor_of_sophie_gap huOdd huEnough hBProduct hPrimes
      sign hpB hpDiv hpCut hGap
  have hqF : q ∈ F := Nat.mem_primeFactors.mpr ⟨hPrimes q hqB, hqDiv, hQNZ⟩
  have hPair : ({p,q} : Finset ℕ) ⊆ F :=
    Finset.insert_subset hpF (Finset.singleton_subset_iff.mpr hqF)
  have hF : F = {p,q} :=
    (Finset.eq_of_subset_of_card_le hPair (by rwa [Finset.card_pair hqp.symm])).symm
  have hProduct : Q = p * q := by
    rw [← hFProduct, hF, Finset.prod_pair hqp.symm]
  have hCfProduct : (∏ v ∈ F, cf v) = cf p * cf q := by
    rw [hF, Finset.prod_pair hqp.symm]
  have hJoint : cf p * cf q * (∏ v ∈ G \ F, cf v) ≤ 10 ^ 508 := calc
    _ = (∏ v ∈ G \ F, cf v) * (∏ v ∈ F, cf v) := by
      rw [hCfProduct, Nat.mul_comm]
    _ = ∏ v ∈ G, cf v := Finset.prod_sdiff hFG
    _ ≤ _ := hBudget
  exact early_two_factor_opposite_cofactor_bound huLo huHi huOdd sign hProduct
    (hClean p hpF) (hClean q hqF) hpVal hqVal hJoint

#print axioms core45_nine_early_clean_pair_budget

end OMA.Erdos1052Z11NineEarlyCleanPairBudget
