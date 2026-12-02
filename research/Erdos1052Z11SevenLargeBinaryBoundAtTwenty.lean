import Erdos1052Z11NearBinaryBoundOfMixedPrefix
import Erdos1052Z11SixLargeElevenSupportAtTwenty
import Erdos1052Z11Core45TwentyExteriors
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearBinaryBoundOfMixedPrefix (core45_binary_lt_of_four_mixed_denominators)
open OMA.Erdos1052Z11SixLargeElevenSupportAtTwenty (core45_eleven_support_of_small_card_le_fourteen)
open OMA.Erdos1052Z11Core45TwentyExteriors (core45_twenty_exteriors)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_support_at_twenty)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_at_twenty)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- The large exteriors split between the two seed supports and their
complement when there are at least six large exteriors at twenty. -/
theorem core45_at_twenty_seed_counts_of_six_large {n b : ℕ}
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
    T.card ≤ 20 → 6 ≤ G.card → T.card = 20 ∧ S.card + G.card = T.card ∧
      B.card + E.card + N.card = G.card ∧ 2 ≤ B.card ∧ 1 ≤ E.card ∧ 1 ≤ N.card := by
  intro P T S G m e B E N hCount hG
  have hTLo : 20 ≤ T.card := core45_twenty_exteriors h hS hm4 he4 hb hCore
  have hT : T.card = 20 := Nat.le_antisymm hCount hTLo
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSmall : S.card ≤ 14 := by omega
  have hB : 2 ≤ B.card := (core45_binary_support_at_twenty h hS hm4 he4 hb hCore hCount).2
    (show 3 ≤ G.card by omega)
  have hE : 1 ≤ E.card := core45_eleven_support_of_small_card_le_fourteen
    h hS hm4 he4 hb hCore hSmall
  have hN : 1 ≤ N.card := Finset.card_pos.mpr
    (core45_nonseed_at_twenty h hS hm4 he4 hb hCore hCount).1
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime :=
    (hP p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  have hBEn : Disjoint (B ∪ E) N := Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩
  have hTotal := Finset.card_union_of_disjoint hBEn
  change G = (B ∪ E) ∪ N at hPart
  rw [← hPart, Finset.card_union_of_disjoint hBE] at hTotal
  exact ⟨hT, hPartition, hTotal.symm, hB, hE, hN⟩

/-- Exactly seven large exteriors at twenty leaves thirteen small exteriors.
Both seeds have large factors, with at most four large primes outside the seeds. -/
theorem core45_seven_large_at_twenty_seed_counts {n b : ℕ}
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
    T.card ≤ 20 → G.card = 7 → T.card = 20 ∧ S.card = 13 ∧
      B.card + E.card + N.card = 7 ∧ 2 ≤ B.card ∧ 1 ≤ E.card ∧ E.card ≤ 4 ∧
      1 ≤ N.card ∧ N.card ≤ 4 := by
  intro P T S G m e B E N hCount hG
  obtain ⟨hT, hPart, hTotal, hB, hE, hN⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount
      (show 6 ≤ G.card by omega)
  change T.card = 20 at hT
  change S.card + G.card = T.card at hPart
  change B.card + E.card + N.card = G.card at hTotal
  change 2 ≤ B.card at hB
  change 1 ≤ E.card at hE
  change 1 ≤ N.card at hN
  exact ⟨hT, by omega, hTotal.trans hG, hB, hE, by omega, hN, by omega⟩

/-- The small exterior product provides a binary exponent bound through
four bounded mixed denominators. -/
theorem core45_seven_large_at_twenty_binary_lt_of_product
    {n b M scale smallWeight largeWeight cut : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 7 → (∏ p ∈ S, p) ≤ M →
    1022 * (10 ^ 194 * M) < scale → 2 ^ 13 * M < 2 ^ (smallWeight + 1) →
    scale ^ 16 + 1 < 2 ^ (largeWeight + 1) →
    385 + smallWeight + 4 * largeWeight < cut →
    385 + smallWeight + 3 * largeWeight + (cut / 4 + 6) ≤ cut →
    largeWeight < cut → 5006 ≤ cut →
    5 * (M * scale ^ 15 * scale ^ 16) < 2 ^ (2 * (cut / 4)) →
    padicValNat 2 n < cut := by
  intro P T S G hCount hG hSProd hScale hSmallPow hLargePow hMass hHeavy hKCut hCutLo hBlockPow
  let C := coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let Q := ∏ p ∈ C ∪ S, W p
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  obtain ⟨_, hSize, _, _, _, _, hNLo, hNHi⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hSize
  have hNNE : N.Nonempty := Finset.card_pos.mp hNLo
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (hP p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1.pos
  have hWS : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallWeight :=
    small_successor_sum_le hSize.le hSPos hSProd hSmallPow
  have hTotal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, padicValNat 2 (p + 1)) + (G.card - N.card) +
    (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hTotal
  change 1 ≤ N.card at hNLo
  have hBudget : m ≤ 385 + smallWeight + ∑ p ∈ N, padicValNat 2 (p + 1) := by omega
  obtain ⟨hDSize, hDPos, hQPos, hQDen, hQBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hSProd
  change D.card = G.card + 2 at hDSize
  change Q.den ≤ 10 ^ 194 * M at hQDen
  have hD9 : D.card = 9 := by omega
  have hQScale : 1022 * Q.den < scale := (Nat.mul_le_mul_left 1022 hQDen).trans_lt hScale
  obtain ⟨U, hUD, hU4, hUCut, hUProd⟩ := exists_mixed_denominator_prefix_of_scale (k := 4)
    hD9.le (show 4 ≤ D.card by omega) hDPos hQPos hQScale hQBalance
  exact core45_binary_lt_of_four_mixed_denominators
    (scale := scale) (K := largeWeight) (offset := 385 + smallWeight)
    h hS hm4 he4 hb hCore hNHi hNNE hBudget hSProd
    ⟨hD9, hDPos, hQPos, hQScale, hQBalance⟩ ⟨U, hUD, hU4, hUCut, hUProd⟩
    hLargePow hMass hHeavy hKCut hCutLo hBlockPow

#print axioms core45_at_twenty_seed_counts_of_six_large
#print axioms core45_seven_large_at_twenty_seed_counts
#print axioms core45_seven_large_at_twenty_binary_lt_of_product

end OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty
