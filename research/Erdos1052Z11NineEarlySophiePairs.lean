import Erdos1052Z11NineThreeElevenEarlyCofactorData

namespace OMA.Erdos1052Z11NineEarlySophiePairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (occupiedSophieRaw occupiedSophieNormalizer)
open OMA.Erdos1052Z11NineTwoElevenOccupiedChildWeight (occupied_sophie_child_weight_le)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private earlyBlockCheck early_block_check from Erdos1052Z11NineThreeElevenEarlyCofactorData
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex (nine_two_eleven_short_index_mem)
open OMA.Erdos1052Z11NineTwoElevenShortSophieRows
  (nine_two_eleven_short_sophie_cases nine_two_eleven_short_sophie_row)
open OMA.Erdos1052Z11NineSophieSingleLeafComposites (nine_sophie_single_leaf_block_not_prime)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7600

/-- In the early window the four binary factors form two Sophie pairs.
A factor in either pair has a large companion, which bounds the binary
weight of every large prime it supplies. -/
theorem core45_nine_early_sophie_pairs {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let u := m / 2
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let F (sign : Bool) := (if sign then plusBlock u else minusBlock u).primeFactors
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m < 8314 →
      2657 ≤ u ∧ u ≤ 4153 ∧ (u ≤ 2699 ∨ 2897 ≤ u) ∧ u ∈ nineTwoElevenShortIndices ∧
      Disjoint (F true) (F false) ∧ F true ∪ F false = B ∧ (∀ sign, (F sign).card = 2) ∧
      ∀ sign x s, x ∈ F sign → s ∈ G → s ∣ x + 1 →
        padicValNat 2 (s + 1) ≤ (u - 1) / 2 - 15 := by
  intro P T G m u B F hCount hNine hFourB hmHi
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  change m % 4 = 2 at hm4
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 4156 := by dsimp only [u]; omega
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have huMod : u % 8 = 1 ∨ u % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have huIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have huMem : u ∈ nineTwoElevenShortIndices :=
    nine_two_eleven_short_index_mem huIndex huLo (huHi.trans (by decide)) huMod
  have huCases := (by decide +kernel : ∀ v ∈ nineTwoElevenShortIndices, v ≤ 4156 →
      (v ≤ 2699 ∨ 2897 ≤ v) ∧ v ≤ 4153) u huMem huHi
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hLarge (p : ℕ) (hp : p ∈ G) : 10 ^ 45 < p := (Finset.mem_filter.mp hp).2
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp)))
  have hOdd (p : ℕ) (hp : p ∈ G) : Odd p :=
    (hPrime p hp).odd_of_ne_two (fun heq => by
      have hBig := hLarge p hp
      rw [heq] at hBig
      nomatch (show ¬ 10 ^ (45 : ℕ) < (2 : ℕ) by decide) hBig)
  obtain ⟨hBlockProd, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hBlockDvd (sign : Bool) : Q sign ∣ (2 ^ m + 1) / 5 := by
    rw [← hEven, ← hBlockProd]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hBlockNotPrime (sign : Bool) : ¬ (Q sign).Prime := by
    rcases nine_two_eleven_short_sophie_cases huIndex huLo (huHi.trans (by decide)) huMod with hMid | hRow
    · exact nine_sophie_single_leaf_block_not_prime sign huPrime hMid.1 hMid.2
    rcases nine_two_eleven_short_sophie_row hRow sign with hComp | ⟨d, hd, hdTwo, hd11, hdSmall, hdDvd⟩
    · exact hComp
    intro hQPrime
    exact (core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore
      hQPrime ((hBlockDvd sign).mul_right _) hd hdTwo hd11 hdSmall) hdDvd
  obtain ⟨hDisj, hUnion, hPlusProd, hMinusProd⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hFB (sign : Bool) : F sign ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hQProd (sign : Bool) : (∏ p ∈ F sign, p) = Q sign := by
    cases sign
    · exact hMinusProd
    · exact hPlusProd
  have hQGt (sign : Bool) : 1 < Q sign := by
    cases sign
    · exact (by decide : (1 : ℕ) ≤ 10 ^ 45).trans_lt hMinus
    · exact (by decide : (1 : ℕ) ≤ 10 ^ 45).trans_lt hPlus
  have hAtLeastTwo (sign : Bool) : 2 ≤ (F sign).card := by
    by_contra! hShort
    rcases (show (F sign).card = 0 ∨ (F sign).card = 1 by omega) with hZero | hOne
    · have hProd := hQProd sign
      rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty] at hProd
      exact (hQGt sign).ne hProd
    · obtain ⟨p, hpF⟩ := Finset.card_eq_one.mp hOne
      have hProd := hQProd sign
      rw [hpF, Finset.prod_singleton] at hProd
      have hpB := hFB sign (hpF.symm ▸ Finset.mem_singleton_self p)
      exact hBlockNotPrime sign (hProd ▸ hPrime p (hBG hpB))
  have hSum : (F true).card + (F false).card = 4 := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, hFourB]
  have hCardTwo (sign : Bool) : (F sign).card = 2 := by
    have ht := hAtLeastTwo true
    have hf := hAtLeastTwo false
    cases sign <;> omega
  refine ⟨huLo, huCases.2, huCases.1, huMem, hDisj, hUnion, hCardTwo, ?_⟩
  intro sign x s hxF hsG hLink
  have hCompanionCard : ((F sign).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxF, hCardTwo sign]
  obtain ⟨q, hErase⟩ := Finset.card_eq_one.mp hCompanionCard
  obtain ⟨hqx, hqF⟩ := Finset.mem_erase.mp
    (hErase.symm ▸ Finset.mem_singleton_self q : q ∈ (F sign).erase x)
  have hPair : F sign = {x, q} := by rw [← Finset.insert_erase hxF, hErase]
  have hQEq : Q sign = x * q := by
    rw [← hQProd sign, hPair, Finset.prod_pair hqx.symm]
  have hCheck := early_block_check huMem huHi sign
  unfold earlyBlockCheck at hCheck
  obtain ⟨hc, hNorm, hRawShape, _⟩ := of_decide_eq_true hCheck
  let c := occupiedSophieNormalizer u sign
  change 1 ≤ c at hc
  change c * Q sign = occupiedSophieRaw u sign at hNorm
  have hSeed : (c * q) * x = occupiedSophieRaw u sign := by
    rw [← hNorm, hQEq]
    ring
  have hxG := hBG (hFB sign hxF)
  have hqG := hBG (hFB sign hqF)
  have hd : (2 : ℕ) ^ 64 ≤ c * q :=
    (by decide +kernel : (2 : ℕ) ^ 64 ≤ 10 ^ 45).trans
      ((hLarge q hqG).le.trans (Nat.le_mul_of_pos_left _ (show 0 < c by omega)))
  have hxLo : 3 ≤ x := (by decide : (3 : ℕ) ≤ 10 ^ 45).trans (hLarge x hxG).le
  have hPow : (2 : ℕ) ^ padicValNat 2 (s + 1) ∣ s + 1 :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) (Nat.succ_ne_zero s)).mpr le_rfl
  exact occupied_sophie_child_weight_le (by omega) hd hxLo (hOdd x hxG) (hOdd s hsG)
    hSeed hRawShape hLink hPow

#print axioms core45_nine_early_sophie_pairs

end OMA.Erdos1052Z11NineEarlySophiePairs
