import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11Core45FiveLargeSeedWeight
import Erdos1052Z11Core45ElevenPositiveCorrection
import Erdos1052Z11Core45SixLargeAtTwentyBounds
import Erdos1052Z11SixLargeOneNonseedResidues

namespace OMA.Erdos1052Z11SixLargeSingleElevenNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45ElevenPositiveCorrection (core45_eleven_positive_correction_of_supplier)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SixLargeOneNonseedResidues (six_large_single_nonseed_eleven_residue_of_le)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1000

/-- With six large exterior primes, the eleven seed and the primes outside
both seeds cannot each have just one large factor. -/
theorem core45_six_large_single_eleven_and_nonseed_impossible {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 1 → False := by
  intro P T G m e Y E N hCount hG hE hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let U := S.filter (fun p => p ∣ Y)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨hProd, _, heHi⟩ := core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG
  have hCap : (∏ p ∈ S, p) ≤ 10 ^ 548 := hProd.trans (by decide +kernel)
  obtain ⟨r, hrN, y, hyE, _, hrDvd, hOnly, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hN
  have hrG := Finset.mem_of_mem_filter _ hrN
  change r ∈ N at hrN
  have hNSingle : N = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrN) (by simp [hN])).symm
  obtain ⟨hU, hBudget⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
  change U.card ≤ 20 - G.card at hU
  change m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
    ∑ p ∈ N, w p at hBudget
  rw [hG, hN, hNSingle, Finset.sum_singleton] at hBudget
  have hmLow : 5314 ≤ m := by
    have hLow : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  have hrWeight : 2681 + 149 * U.card ≤ w r := by omega
  obtain ⟨c, hc, hCap, hDvd⟩ := core45_eleven_positive_correction_of_supplier h hS hm4 he4 hb hCore
    hrG hyE hE hrDvd hOnly hCap
  change e % 4 = 2 at he4
  have heEq : 2 * (e / 2) = e := by omega
  have hClear := six_large_single_nonseed_eleven_residue_of_le
    (show e / 2 ≤ 43019 by omega) (show U.card ≤ 15 by omega)
  rw [heEq] at hClear
  exact positive_correction_not_dvd hc hCap hClear ((pow_dvd_pow 2 hrWeight).trans hDvd)

#print axioms core45_six_large_single_eleven_and_nonseed_impossible

end OMA.Erdos1052Z11SixLargeSingleElevenNonseed
