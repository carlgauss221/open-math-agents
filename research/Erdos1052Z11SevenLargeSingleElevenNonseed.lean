import Erdos1052Z11SevenLargeSingleNonseedLowEleven
import Erdos1052Z11SevenLargeElevenCapsByFactorCountAtTwenty
import Erdos1052Z11Core45FiveLargeSeedWeight
import Erdos1052Z11Core45ElevenPositiveCorrection
import Erdos1052Z11SixLargeOneNonseedResidues

namespace OMA.Erdos1052Z11SevenLargeSingleElevenNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeSingleNonseedLowEleven
  (core45_seven_large_single_nonseed_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11SevenLargeElevenCapsByFactorCountAtTwenty
  (core45_far_seven_large_eleven_caps_by_factor_count_at_twenty
    core45_near_seven_large_eleven_caps_by_factor_count_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_of_seven_large_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45ElevenPositiveCorrection (core45_eleven_positive_correction_of_supplier)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open OMA.Erdos1052Z11SixLargeOneNonseedResidues (six_large_single_nonseed_eleven_residue_of_le)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1000

/-- With seven large exteriors and a unique large nonseed, the normalized
eleven seed has at least two large factors. -/
theorem core45_seven_large_single_nonseed_needs_two_eleven_factors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 1 → 2 ≤ E.card := by
  intro P T G m e Y E N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let J := S.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, hSize, _, _, hEPos, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hSize
  change 1 ≤ E.card at hEPos
  by_contra! hSmallE
  have hE : E.card = 1 := by omega
  have hBounds : (∏ p ∈ S, p) ≤ 10 ^ 406 ∧ e ≤ 74290 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      exact ⟨core45_near_small_product_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG,
        (core45_near_seven_large_eleven_caps_by_factor_count_at_twenty
          h hS hm4 he4 hb hCore hc hcD hCount hG).1 hE⟩
    · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
      exact ⟨(core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 13 hSize.le).trans
          (by decide +kernel),
        ((core45_far_seven_large_eleven_caps_by_factor_count_at_twenty
          h hS hm4 he4 hb hCore hAbsent hCount hG).1 hE).trans (by decide)⟩
  have hProd : (∏ p ∈ S, p) ≤ 10 ^ 548 := hBounds.1.trans (by decide +kernel)
  have heHi := hBounds.2
  obtain ⟨r, hrN, q, hqE, _, hrDvd, hOnly, _, _⟩ :=
    core45_seven_large_single_nonseed_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  change r ∈ N at hrN
  have hrG := Finset.mem_of_mem_filter _ hrN
  have hNSingle : N = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrN) (by simp [hN])).symm
  obtain ⟨hJ, hBudget⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change J.card ≤ 20 - G.card at hJ
  change m ≤ 379 + (G.card - N.card) + (J.card + 150 * (20 - G.card - J.card)) +
    ∑ p ∈ N, w p at hBudget
  rw [hG, hN, hNSingle, Finset.sum_singleton] at hBudget
  have hmLo : 5314 ≤ m := by
    have hHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  have hrWeight : 2979 + 149 * J.card ≤ w r := by omega
  obtain ⟨c, hc, hcCap, hDvd⟩ := core45_eleven_positive_correction_of_supplier h hS hm4 he4 hb hCore
    hrG hqE hE hrDvd hOnly hProd
  change e % 4 = 2 at he4
  have heEq : 2 * (e / 2) = e := by omega
  have hClear := six_large_single_nonseed_eleven_residue_of_le
    (show e / 2 ≤ 43019 by omega) (show J.card ≤ 15 by omega)
  rw [heEq] at hClear
  exact positive_correction_not_dvd hc hcCap hClear
    ((pow_dvd_pow 2 (show 2681 + 149 * J.card ≤ w r by omega)).trans hDvd)

#print axioms core45_seven_large_single_nonseed_needs_two_eleven_factors

end OMA.Erdos1052Z11SevenLargeSingleElevenNonseed
