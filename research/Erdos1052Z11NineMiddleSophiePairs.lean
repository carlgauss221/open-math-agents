import Erdos1052Z11NineOneNonseedEarlyBlockData
import Erdos1052Z11NineThreeElevenMiddleCatalog
import Erdos1052Z11NineThreeElevenMiddleFermat
import Erdos1052Z11NineSophieSingleLeafComposites
import Erdos1052Z11BinaryHalfModEight
import Erdos1052Z11Core45BetterBoundsAtTwenty
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineMiddleSophiePairs

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieSingleLeafComposites (nine_sophie_single_leaf_block_not_prime)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
  (extendedBinaryCandidates core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11NineThreeElevenMiddleRows
  (middle_sophie_index_mem middle_sophie_block_obstruction_of_mem)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- In the middle binary valuation band each Sophie block has two factors
when there are four large binary factors in total. -/
theorem core45_nine_middle_sophie_pairs {n b : ℕ}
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
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    T.card ≤ 20 → G.card = 9 → B.card = 4 → 8314 ≤ m → m < 19646 →
      ∀ sign : Bool, (Q sign).primeFactors.card = 2 := by
  intro P T G m u B Q hCount hNine hFourB hmLo hmHi
  let F (sign : Bool) := (Q sign).primeFactors
  change ∀ sign : Bool, (F sign).card = 2
  change m % 4 = 2 at hm4
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 9822 := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
  obtain ⟨hBlockProd, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hBlockDvd (sign : Bool) : Q sign ∣ (2 ^ m + 1) / 5 := by
    rw [← hEven, ← hBlockProd]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hBlockNotPrime (sign : Bool) : ¬ (Q sign).Prime := by
    by_cases huEarly : u ≤ 5135
    · exact nine_sophie_single_leaf_block_not_prime sign huPrime huLo huEarly
    have hIndex : u ∈ extendedBinaryCandidates :=
      core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
    have hMod : u % 8 = 1 ∨ u % 8 = 3 :=
      core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
    have hRow := middle_sophie_index_mem hIndex huPrime (show 5136 ≤ u by omega) huHi hMod
    rcases middle_sophie_block_obstruction_of_mem hRow sign with
      hComposite | ⟨d, hdPrime, hdTwo, hdEleven, hdSmall, hdDvd⟩
    · exact hComposite
    · intro hQPrime
      exact core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore
        hQPrime ((hBlockDvd sign).mul_right _) hdPrime hdTwo hdEleven hdSmall hdDvd
  obtain ⟨hDisj, hUnion, hPlusProd, hMinusProd⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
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
      have hpIn : p ∈ F sign := hpF.symm ▸ Finset.mem_singleton_self p
      change p ∈ (Q sign).primeFactors at hpIn
      have hProd := hQProd sign
      rw [hpF, Finset.prod_singleton] at hProd
      exact hBlockNotPrime sign (hProd ▸ Nat.prime_of_mem_primeFactors hpIn)
  have hSum : (F true).card + (F false).card = 4 := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, hFourB]
  intro sign
  have ht := hAtLeastTwo true
  have hf := hAtLeastTwo false
  cases sign <;> omega

#print axioms core45_nine_middle_sophie_pairs

end OMA.Erdos1052Z11NineMiddleSophiePairs
