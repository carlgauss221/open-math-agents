import Erdos1052Z11NineSophieCompanionCofactors
import Erdos1052Z11NineSophieCompanionResidues
import Erdos1052Z11NineSophieCompanionBinaryResidue
import Erdos1052Z11NineSophieCompanionWeightCases
import Erdos1052Z11NineSophieCompanionLowArithmetic
import Erdos1052Z11NineSophieSingletonResidues
import Erdos1052Z11NineSophieLowElevenFactor
import Erdos1052Z11NineSophieExtendedResiduesForThree
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSuppliedPairHighCompanion

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieCompanionCofactors (core45_nine_sophie_companion_cofactors)
open OMA.Erdos1052Z11NineSophieCompanionResidues
  (sophie_companion_residue_lower sophie_companion_residue_upper)
open OMA.Erdos1052Z11NineSophieCompanionBinaryResidue (nine_sophie_companion_binary_residue)
open OMA.Erdos1052Z11NineSophieCompanionWeightCases (sophie_companion_weight_cases)
open OMA.Erdos1052Z11NineSophieCompanionLowArithmetic (sophie_companion_low_arithmetic)
open OMA.Erdos1052Z11NineSophieSingletonResidues (sophie_singleton_residue_gap)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (raw_sophie_block_scale divisor_prime_factors_of_prime_product low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree (sophie_three_half_index_avoids_raw_residue)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 20000

/-- In a two-factor block with one supplier, its companion has the high
eleven valuation when the supplied prime has the stated binary weight bound. -/
theorem core45_nine_supplied_pair_high_companion {n b p q t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (sign : Bool) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun x => x ∣ X)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let C (x : ℕ) := G.filter (fun y => y ∣ x + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → 19646 ≤ m → p ∈ B → q ∈ B → p ≠ q → t ∈ N →
      (Q sign).primeFactors = {p, q} → C p = {t} → C q = ∅ → C t = ∅ →
      padicValNat 2 (t + 1) ≤ m - 19644 →
      padicValNat 11 (p + 1) ≤ 3 ∧ 499 ≤ padicValNat 11 (q + 1) ∧
        padicValNat 11 (t + 1) ≤ 498 := by
  intro P T G m e X B N C Q hCount hNine hmLo hpB hqB hpq htN hPair hpC hqC htC htW
  let u := m / 2
  change m % 4 = 2 at hm4
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hLo : 9823 ≤ u := by dsimp only [u]; omega
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hBase : 2503 ≤ u := by omega
  have hmCap := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmCap
  rw [if_pos hNine] at hmCap
  have hHi : u ≤ 106835 := by dsimp only [u]; omega
  have hPrimes (x : ℕ) (hx : x ∈ B) : x.Prime := by
    have hxG := Finset.mem_of_mem_filter _ hx
    have hxT := (Finset.mem_filter.mp hxG).1
    have hxP := (Finset.mem_sdiff.mp hxT).1
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hxP))
  have hProduct : (∏ x ∈ B, x) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  obtain ⟨hBlocks, _, _⟩ := normalized_sophie_blocks_large_product hOdd hBase
  have hDivBlock : Q sign ∣ ∏ x ∈ B, x := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hBlockProd := (divisor_prime_factors_of_prime_product hPrimes hDivBlock).2
  have hQ : Q sign = p * q := by rw [← hBlockProd, hPair, Finset.prod_pair hpq]
  let R := if sign then sophiePlus u else sophieMinus u
  obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale hOdd sign
  change R = c * Q sign at hScale
  have hRaw : R = c * p * q := by rw [hScale, hQ, Nat.mul_assoc]
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hRes := sophie_three_half_index_avoids_raw_residue hIndex
    (show 4157 ≤ u by omega) hHi hOdd sign
  obtain ⟨x, hxB, hxDvd, hxW⟩ :=
    low_eleven_prime_factor_of_sophie_residue hOdd hBase hProduct hPrimes sign hRes
  have hQPos : Q sign ≠ 0 := by
    rw [hQ]
    exact (Nat.mul_pos (hPrimes p hpB).pos (hPrimes q hqB).pos).ne'
  have hxF : x ∈ (Q sign).primeFactors := Nat.mem_primeFactors.mpr ⟨hPrimes x hxB, hxDvd, hQPos⟩
  have hLow : padicValNat 11 (p + 1) ≤ 3 ∨ padicValNat 11 (q + 1) ≤ 3 := by
    rw [hPair] at hxF
    rcases Finset.mem_insert.mp hxF with heq | hxq
    · exact Or.inl (heq ▸ hxW)
    · exact Or.inr (Finset.mem_singleton.mp hxq ▸ hxW)
  obtain ⟨D, F, J, hD, hF, hJ, hCap, hPShape, hQShape, hTShape⟩ :=
    core45_nine_sophie_companion_cofactors h hS hm4 he4 hb hCore hCount hNine
      hpB hqB hpq htN hpC hqC htC
  have htWeight : padicValNat 2 (t + 1) ≤ 2 * u - 19644 := by rw [hEven]; exact htW
  have hGapLo : 10 ^ 513 ≤ R % 11 ^ 499 := sophie_companion_residue_lower hLo hHi hOdd sign
  have hGapHi : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499 := sophie_singleton_residue_gap hLo hHi hOdd sign
  have hGapLarge : R % 11 ^ 1000 + 10 ^ 1032 < 11 ^ 1000 := sophie_companion_residue_upper hLo hHi hOdd sign
  obtain ⟨hSize, hRB⟩ := nine_sophie_companion_binary_residue hLo sign
  rcases sophie_companion_weight_cases hRaw hc hLow hD hF hJ hCap
      hPShape hQShape hTShape hGapLo hGapHi with hSum | hWeights
  · exact (sophie_companion_low_arithmetic hLo htWeight hRaw hc hSize hSum hD hF hJ hCap
      hPShape hQShape hTShape hGapLarge hRB).elim
  · exact hWeights

#print axioms core45_nine_supplied_pair_high_companion

end OMA.Erdos1052Z11NineSuppliedPairHighCompanion
