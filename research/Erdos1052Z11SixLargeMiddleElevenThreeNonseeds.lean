import Erdos1052Z11SixLargeSupportThrough1294
import Erdos1052Z11FarSixLargeTwentyElevenThrough1294
import Erdos1052Z11SixLargeSingleNonseedEarlyWindow
import Erdos1052Z11NearSixLargeEarlyBinaryWeight
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeMiddleElevenThreeNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11SixLargeSupportThrough1294
  (core45_three_large_nonseeds_of_mixed_bound_through1294)
open OMA.Erdos1052Z11FarSixLargeTwentyElevenThrough1294
  (core45_six_large_twenty_eleven_cases_1198_to_1574)
open OMA.Erdos1052Z11SixLargeSingleNonseedEarlyWindow
  (core45_six_large_single_nonseed_eleven_ge_2122)
open OMA.Erdos1052Z11NearSixLargeEarlyBinaryWeight
  (core45_near_six_large_small_binary_weight_le_1315_of_early_halves)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_far_six_large_small_binary_weight_le_1278)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open private common_small_weight_le_1463 from Erdos1052Z11SixLargeSingleNonseedEarlyWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

private theorem checked_mixed_half_indices :
    nearEighteenBinaryHalfIndices.filter (fun s => decide (2657 ≤ s ∧ s ≤ 2733)) =
      [2657, 2659] := by decide +kernel

/-- The middle eleven window forces three large nonseeds in both profiles.
A putative mixed pair would force a small binary seed factor and run out
of binary valuation. -/
theorem core45_six_large_middle_eleven_seed_cases {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → 1198 ≤ e → e < 1574 →
      (e = 1214 ∨ e = 1294) ∧ B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by
  intro P T G m e B E N hCount hG heLo heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let s := m / 2
  have hsEq : s = m / 2 := rfl
  have he : e = 1214 ∨ e = 1294 :=
    core45_six_large_twenty_eleven_cases_1198_to_1574 h hS hm4 he4 hb hCore hCount hG heLo heHi
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hNHi : N.card ≤ 3 := by
    rcases hCases with hCase | hCase | hCase | hCase <;> omega
  have hThree : N.card = 3 := by
    by_contra hNotThree
    have hN : N.Nonempty := (core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).1
    have hNLo := Finset.card_pos.mpr hN
    have hNNotOne : N.card ≠ 1 := by
      intro hOne
      have hLarge : 2122 ≤ e :=
        core45_six_large_single_nonseed_eleven_ge_2122 h hS hm4 he4 hb hCore hCount hG hOne
      omega
    have hTwo : N.card = 2 := by omega
    change m % 4 = 2 at hm4
    have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    have hW : (∑ p ∈ S, w p) ≤ 1463 := common_small_weight_le_1463 h hS hm4 he4 hb hCore hCount hG
    have hBalance := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
    change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalance
    rw [hG, hTwo] at hBalance
    have hBudget : m ≤ 1846 + ∑ p ∈ N, w p := by omega
    have hMargin : 1846 + 3468 ≤ m := by omega
    have hMixed (hNW : (∑ p ∈ N, w p) ≤ m / 4 + 2254) : False := by
      have hsHi : s ≤ 2733 := by omega
      have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (by
        change m ≤ 109630
        omega)).1
      have hsFilter : s ∈ nearEighteenBinaryHalfIndices.filter (fun i => decide (2657 ≤ i ∧ i ≤ 2733)) :=
        List.mem_filter.mpr ⟨hsMem, decide_eq_true ⟨hsLo, hsHi⟩⟩
      rw [checked_mixed_half_indices] at hsFilter
      have hsEarly : s ∈ ({2657, 2659} : Finset ℕ) := by simpa using hsFilter
      have hW' : (∑ p ∈ S, w p) ≤ 1315 := by
        by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
        · obtain ⟨c, hc, hcD⟩ := hClose
          exact core45_near_six_large_small_binary_weight_le_1315_of_early_halves
            h hS hm4 he4 hb hCore hc hcD hCount hG hsEarly
        · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hClose ⟨c, hc, hcD⟩
          exact (core45_far_six_large_small_binary_weight_le_1278
            h hS hm4 he4 hb hCore hAbsent hCount hG).trans (by decide)
      omega
    exact hNotThree (core45_three_large_nonseeds_of_mixed_bound_through1294 (M := 1846)
      h hS hm4 he4 hb hCore (Or.inr he) (by decide) hMargin hN hNHi hBudget hMixed)
  refine ⟨he, ?_⟩
  rcases hCases with hCase | hCase | hCase | hCase
  · omega
  · omega
  · omega
  · exact hCase

#print axioms core45_six_large_middle_eleven_seed_cases

end OMA.Erdos1052Z11SixLargeMiddleElevenThreeNonseeds
