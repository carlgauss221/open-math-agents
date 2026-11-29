import Erdos1052Z11WeightedSecondExteriorAfterCore45
import Erdos1052Z11OutsideCardinalityFromAbundance
import Erdos1052Z11FarExteriorCardinalityCaps
import Erdos1052Z11OutsideCountLowerBinary
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarExteriorCardinality

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs weighted_second_pair_cases)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11OutsideCardinalityFromAbundance (card_gt_of_abundance_cap)
open OMA.Erdos1052Z11FarExteriorCardinalityCaps (countBands count_cap)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open OMA.Erdos1052Z11OutsideCountLowerBinary (binary_ge_card_after_core45)
open private W weight_one from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- A floor for every exterior prime after the first gives an even lower bound on
the total exterior cardinality and a lower bound on the binary exponent. -/
theorem exterior_count_of_balance {m e b p L k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P \ coreWith2179742219647188991 b)
    (hpFloor : 58922351164924629223 ≤ p) (hBand : (L,k) ∈ countBands)
    (hFloor : ∀ r ∈ P \ insert p (coreWith2179742219647188991 b), L ≤ r) :
    2 * ((k + 3) / 2) ≤ (P \ coreWith2179742219647188991 b).card ∧
      379 + 2 * ((k + 3) / 2) ≤ m := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hAugmented : insert p C ⊆ P := Finset.insert_subset hpP hCore
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hBandFloor : ∀ x ∈ countBands, 0 < x.1 := by decide +kernel
  have hW : W p ≤ W 58922351164924629223 := by
    unfold W
    have hQ : (58922351164924629223 : ℚ) ≤ p := by exact_mod_cast hpFloor
    exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) hQ) 1
  have hPrefix : 0 ≤ seedRatio 382 78 * (∏ r ∈ C, W r) :=
    mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun r _ => zero_le_one.trans (weight_one r))
  have hCap : seedRatio 382 78 * (∏ r ∈ insert p C, W r) * W L ^ k < 2 := by
    rw [Finset.prod_insert hpOut]
    calc
      _ = (seedRatio 382 78 * (∏ r ∈ C, W r)) * W p * W L ^ k := by ring
      _ ≤ (seedRatio 382 78 * (∏ r ∈ C, W r)) * W 58922351164924629223 * W L ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hPrefix)
          (pow_nonneg (zero_le_one.trans (weight_one L)) _)
      _ < 2 := count_cap hb hBand
  have hCount := card_gt_of_abundance_cap hP E hAugmented hm he (hBandFloor (L,k) hBand) hFloor hCap
  have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hCsize : C.card = 45 := hCoreCard b hb
  have hNewSize : (insert p C).card = C.card + 1 := Finset.card_insert_of_notMem hpOut
  have hAllSize := Finset.card_sdiff_add_card_eq_card hCore
  have hNewAllSize : (P \ insert p C).card + (insert p C).card = P.card :=
    Finset.card_sdiff_add_card_eq_card hAugmented
  change (P \ C).card + C.card = P.card at hAllSize
  change k < (P \ insert p C).card at hCount
  have hOdd := card_odd_of_balance hP E hm4 he4
  have hCard : 2 * ((k + 3) / 2) ≤ (P \ C).card := by omega
  exact ⟨hCard, (Nat.add_le_add_left hCard 379).trans
    (binary_ge_card_after_core45 hP E hm4 he4 hb hCore)⟩

/-- The ordered exterior primes certify at least four exterior divisors and binary valuation
at least 386, together with the stronger counts in the finite table. -/
theorem far_pair_lower_counts {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ weightedSecondPairs b ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) ∧
      4 ≤ (P \ C).card ∧ 386 ≤ padicValNat 2 n ∧
      ∀ L k : ℕ, (L,k) ∈ countBands → L ≤ q →
        2 * ((k + 3) / 2) ≤ (P \ C).card ∧ 379 + 2 * ((k + 3) / 2) ≤ padicValNat 2 n := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, hPair, _, hFirst, hSecond⟩ :=
    weighted_second_pair_cases h hS hm4 he4 hb hCore hAbsent
  have hIndependent : (p,q) ∈ independentPairs b := (Finset.mem_filter.mp hPair).1
  obtain ⟨hPairList, hCompatible⟩ := Finset.mem_filter.mp hIndependent
  have hpList : p ∈ farCandidates b := (Finset.mem_product.mp hPairList).1
  have hpq : p < q := hCompatible.1
  have hFloors : ∀ b ∈ partners, ∀ p ∈ farCandidates b, 58922351164924629223 ≤ p := by
    decide +kernel
  have hpFloor := hFloors b hb p hpList
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hBounds (L k : ℕ) (hBand : (L,k) ∈ countBands) (hL : L ≤ q) :
      2 * ((k + 3) / 2) ≤ (P \ C).card ∧ 379 + 2 * ((k + 3) / 2) ≤ padicValNat 2 n :=
    exterior_count_of_balance hP E hm4 he4 hb hCoreP hp hpFloor hBand
      (fun r hr => hL.trans (hSecond r hr))
  obtain ⟨hFour, hBinary⟩ :=
    hBounds 58922351164924629223 1 (by decide +kernel) (hpFloor.trans hpq.le)
  have hM : 386 ≤ padicValNat 2 n := by omega
  exact ⟨p, hp, q, hq, hPair, hFirst, hSecond, hFour, hM, hBounds⟩

end OMA.Erdos1052Z11FarExteriorCardinality
