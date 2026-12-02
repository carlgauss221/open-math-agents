import Erdos1052Z11NineTwoElevenShortSophieRows
import Erdos1052Z11NineTwoElevenTwoNonseedsHighExcluded
import Erdos1052Z11NineTwoElevenCleanOppositeBlock
import Erdos1052Z11NineSophieSingleLeafComposites
import Erdos1052Z11Core45SeedDivisorSmallSuccessor
import Erdos1052Z11BinaryHalfModEight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenSophiePairTriple

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoElevenShortSophieRows
  (nine_two_eleven_short_sophie_cases nine_two_eleven_short_sophie_row)
open OMA.Erdos1052Z11NineTwoElevenTwoNonseedsHighExcluded
  (core45_nine_two_eleven_two_nonseeds_m_lt_11322)
open OMA.Erdos1052Z11NineTwoElevenCleanOppositeBlock
  (core45_nine_two_eleven_clean_opposite_block_ge_three)
open OMA.Erdos1052Z11NineSophieSingleLeafComposites (nine_sophie_single_leaf_block_not_prime)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
  (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge (core45_nine_two_nonseeds_direct_seed_sources)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

/-- With five binary factors, two eleven factors and two nonseeds, the
binary source is in a two-factor Sophie block and the other block has three. -/
theorem core45_nine_two_eleven_sophie_pair_triple {n b : ℕ}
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
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 →
      ∃ x ∈ B, (C x).Nonempty ∧ ∃ sign : Bool,
        x ∈ (Q sign).primeFactors ∧ (Q sign).primeFactors.card = 2 ∧
          (Q (!sign)).primeFactors.card = 3 := by
  intro P T G m e B E N C Q hCount hNine hTwoE hTwoN
  let u := m / 2
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  obtain ⟨_, _, hTotal, _, _, _⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
  change B.card + E.card + N.card = G.card at hTotal
  have hFive : B.card = 5 := by omega
  have hmHi := core45_nine_two_eleven_two_nonseeds_m_lt_11322 h hS hm4 he4 hb hCore
    hCount hNine hTwoE hTwoN
  change m < 11322 at hmHi
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 5659 := by dsimp only [u]; omega
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have huMod : u % 8 = 1 ∨ u % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have huMember := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  obtain ⟨hBlockProd, _, _⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hBlockDvd (sign : Bool) : Q sign ∣ (2 ^ m + 1) / 5 := by
    rw [← hEven, ← hBlockProd]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hBlockNotPrime (sign : Bool) : ¬ (Q sign).Prime := by
    rcases nine_two_eleven_short_sophie_cases huMember huLo huHi huMod with hMid | hRow
    · exact nine_sophie_single_leaf_block_not_prime sign huPrime hMid.1 hMid.2
    rcases nine_two_eleven_short_sophie_row hRow sign with hComp | ⟨r, hr, hrTwo, hr11, hrSmall, hrDvd⟩
    · exact hComp
    intro hPrime
    exact (core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore
      hPrime ((hBlockDvd sign).mul_right _) hr hrTwo hr11 hrSmall) hrDvd
  obtain ⟨x, hxB, y, _, r, s, _, _, _, hEdges, _, _, _⟩ :=
    core45_nine_two_nonseeds_direct_seed_sources h hS hm4 he4 hb hCore hCount hNine hTwoN
  change x ∈ B at hxB
  change ∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅ at hEdges
  have hxG : x ∈ G := Finset.mem_of_mem_filter _ hxB
  have hxC : (C x).Nonempty := by
    rw [hEdges x hxG, if_pos rfl]
    exact Finset.singleton_nonempty _
  have hxPrime : x.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp
      (Finset.mem_of_mem_filter _ hxG)).1))
  obtain ⟨hDisj, hUnion, hPlus, hMinus⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hInBlock : ∃ sign : Bool, x ∈ F sign := by
    rcases Finset.mem_union.mp (hUnion.symm ▸ hxB) with hP | hM
    · exact ⟨true, hP⟩
    · exact ⟨false, hM⟩
  obtain ⟨sign, hxF⟩ := hInBlock
  have hOpp : 3 ≤ (F (!sign)).card :=
    core45_nine_two_eleven_clean_opposite_block_ge_three h hS hm4 he4 hb hCore
      hCount hNine hTwoE hTwoN x hxB hxC sign hxF
  have hQProd (tag : Bool) : (∏ p ∈ F tag, p) = Q tag := by
    cases tag
    · exact hMinus
    · exact hPlus
  have hAtLeastTwo : 2 ≤ (F sign).card := by
    by_contra! hSmall
    have hSingle : F sign = {x} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxF)
        (by simpa only [Finset.card_singleton] using (show (F sign).card ≤ 1 by omega))).symm
    have hxQ := hQProd sign
    rw [hSingle, Finset.prod_singleton] at hxQ
    exact hBlockNotPrime sign (hxQ ▸ hxPrime)
  have hSum : (F sign).card + (F (!sign)).card = 5 := by
    have hBasic : (F true).card + (F false).card = 5 := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion, hFive]
    cases sign
    · exact (Nat.add_comm _ _).trans hBasic
    · exact hBasic
  have hPair : (F sign).card = 2 := by omega
  have hTriple : (F (!sign)).card = 3 := by omega
  exact ⟨x, hxB, hxC, sign, hxF, hPair, hTriple⟩

#print axioms core45_nine_two_eleven_sophie_pair_triple

end OMA.Erdos1052Z11NineTwoElevenSophiePairTriple
