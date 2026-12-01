import Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget
import Erdos1052Z11Core45SixLargeNoElevenLinkExponent
import Erdos1052Z11Core45SixLargeWithoutElevenLink
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeNoElevenLinkCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeElevenPrefixWeightBudget (core45_six_large_eleven_prefix_weight_budget)
open OMA.Erdos1052Z11Core45SixLargeNoElevenLinkExponent
  (core45_eleven_power_le_of_single_large_factor_without_link core45_six_large_eleven_exponent_le_974_of_no_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeWithoutElevenLink (core45_six_large_nonseed_weight_le_of_no_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 15000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 1500

/-- With three large nonseeds and no link to an eleven factor, the short
prefix and the two binary successor clusters leave only four eleven exponents. -/
theorem core45_six_large_without_eleven_link_index_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → E.card = 1 → N.card = 3 →
      (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) →
        (m + 596 * U.card ≤ 7970 ∧ U.card ≤ 4 ∧ (e = 382 ∨ e = 386 ∨ e = 838 ∨ e = 842) ∧
          ((e = 838 ∨ e = 842) → U.card = 4 ∧ (m = 5314 ∨ m = 5318))) ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → m + 596 * U.card ≤ 7042 ∧ U.card ≤ 2 ∧ (e = 382 ∨ e = 386)) := by
  intro P T S G m e B E N U hCount hG hB hE hN hNoLink
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have he974 : e ≤ 974 := core45_six_large_eleven_exponent_le_974_of_no_eleven_link h hS hm4 he4 hb hCore
    hCount hG hB hN hNoLink
  have ht : (e / 2).Prime := (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
  obtain ⟨hNear, hFar⟩ := core45_six_large_eleven_prefix_weight_budget h hS hm4 he4 hb hCore hCount hG
    ht (by omega : e / 2 ≤ 487)
  change (∑ p ∈ S, w p) + 149 * U.card ≤ 1602 at hNear
  change (∀ c ∈ closePrimes, ¬ c ∣ n) → (∑ p ∈ S, w p) + 149 * U.card ≤ 1370 at hFar
  have hWeight := core45_six_large_nonseed_weight_le_of_no_eleven_link h hS hm4 he4 hb hCore hCount hG hB hN hNoLink
  change (∑ p ∈ N, w p) ≤ m / 2 + m / 4 + 9 at hWeight
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hVal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hRest : (∑ p ∈ G \ N, w p) = 3 := calc
    _ = ∑ _p ∈ G \ N, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpG, hpNotN⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpPr, hpTwo⟩ := hP p (hTP (hGT hpG))
      by_cases hpBinary : p ∣ 2 ^ m + 1
      · exact binary_weight_of_even_seed hpPr hpTwo (by omega : m % 2 = 0) hpBinary
      have hpEleven : p ∣ 1 + 11 ^ e := by
        by_contra hNot
        exact hpNotN (Finset.mem_filter.mpr ⟨hpG, hpBinary, hNot⟩)
      exact binary_weight_of_even_seed (a := 11) (j := e) hpPr hpTwo (by omega)
        (by simpa only [Nat.add_comm] using hpEleven)
    _ = _ := by simp [Finset.card_sdiff_of_subset hNG, hG, hN]
  have hSplit : T \ S = G := by
    ext p
    simp only [G, S, Finset.mem_sdiff, Finset.mem_filter, ← not_le]
    tauto
  rw [← Finset.sum_sdiff hST, hSplit, ← Finset.sum_sdiff hNG, hRest] at hVal
  have hmLow : 5314 ≤ m := by
    have hsLow : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  have hmBound : m + 596 * U.card ≤ 7970 := by omega
  have hUCard : U.card ≤ 4 := by omega
  have hProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hPow := core45_eleven_power_le_of_single_large_factor_without_link h hS hm4 he4 hb hCore
    hE hNoLink hProd
  have hCut : (11 : ℕ) ^ e < 11 ^ 847 := calc
    _ ≤ 244 * 123 * 10 ^ 194 * 10 ^ 503 * 10 ^ (45 * U.card) := hPow
    _ ≤ 244 * 123 * 10 ^ 194 * 10 ^ 503 * 10 ^ 180 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ < _ := by decide +kernel
  have heHi : e < 847 := by
    by_contra! hBig
    exact hCut.not_ge (Nat.pow_le_pow_right (by decide) hBig)
  have heNe : e ≠ 846 := by
    intro he
    exact (by decide : ¬ Nat.Prime (846 / 2)) (he ▸ ht)
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  change e = 382 ∨ e = 386 ∨ 838 ≤ e at heCases
  have hLargeE (hLarge : e = 838 ∨ e = 842) : U.card = 4 ∧ (m = 5314 ∨ m = 5318) := by
    have hk : 4 ≤ U.card := by
      by_contra! hSmall
      have hTooSmall : (11 : ℕ) ^ e < 11 ^ 838 := calc
        _ ≤ 244 * 123 * 10 ^ 194 * 10 ^ 503 * 10 ^ (45 * U.card) := hPow
        _ ≤ 244 * 123 * 10 ^ 194 * 10 ^ 503 * 10 ^ 135 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ < _ := by decide +kernel
      exact hTooSmall.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
    have hm5586 : m ≤ 5586 := by omega
    have hIndex := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
      (hm5586.trans (by decide))).1
    have hShort : m / 2 ∈ nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 2793) :=
      List.mem_filter.mpr ⟨hIndex, decide_eq_true (by omega)⟩
    rw [show nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 2793) = [2657, 2659] by decide +kernel] at hShort
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hShort
    exact ⟨by omega, by omega⟩
  refine ⟨⟨hmBound, hUCard, by omega, hLargeE⟩, ?_⟩
  intro hAbsent
  have hFarWeight := hFar hAbsent
  have hmFar : m + 596 * U.card ≤ 7042 := by omega
  have hUFar : U.card ≤ 2 := by omega
  have hProdFar := (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
  have hPowFar := core45_eleven_power_le_of_single_large_factor_without_link h hS hm4 he4 hb hCore
    hE hNoLink hProdFar
  have hCutFar : (11 : ℕ) ^ e < 11 ^ 705 := calc
    _ ≤ 244 * 123 * 10 ^ 194 * 10 ^ 445 * 10 ^ (45 * U.card) := hPowFar
    _ ≤ 244 * 123 * 10 ^ 194 * 10 ^ 445 * 10 ^ 90 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ < _ := by decide +kernel
  have heFar : e < 705 := by
    by_contra! hBig
    exact hCutFar.not_ge (Nat.pow_le_pow_right (by decide) hBig)
  exact ⟨hmFar, hUFar, by omega⟩

#print axioms core45_six_large_without_eleven_link_index_cases

end OMA.Erdos1052Z11Core45SixLargeNoElevenLinkCases
