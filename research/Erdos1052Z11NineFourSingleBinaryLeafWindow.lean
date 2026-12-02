import Erdos1052Z11NineExcludeOneElevenTwoNonseeds
import Erdos1052Z11NineFourSingleBinaryLeafFloor
import Erdos1052Z11NineSophieEarlySingletonCap
import Erdos1052Z11NineCleanSophieBlock
import Erdos1052Z11NineSophieBinaryFactorCounts

import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineFourSingleBinaryLeafWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds (core45_nine_one_eleven_remaining_counts)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open OMA.Erdos1052Z11NineFourSingleBinaryLeafFloor
open OMA.Erdos1052Z11NineSophieEarlySingletonCap
open OMA.Erdos1052Z11NineCleanSophieBlock

open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (divisor_prime_factors_of_prime_product)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- A sole binary supplier with one leaf forces a prime Sophie block in the short half-index interval. -/
theorem core45_nine_four_single_binary_leaf_window {n b p t : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 4 →
      p ∈ B → t ∈ N → C p = {t} → C t = ∅ →
      (∀ x ∈ B, x ≠ p → C x = ∅) →
        4157 ≤ m / 2 ∧ m / 2 ≤ 5135 ∧ (m / 2).Prime ∧ ∃ sign : Bool, (Q sign).Prime := by
  intro P T G m e X Y B E N C Q hCount hNine hOne hFour hp ht hCp hCt hOther
  have hmLo : 8314 ≤ m :=
    core45_nine_four_single_binary_leaf_floor h hS hm4 he4 hb hCore hCount hNine hOne hFour
      hp ht hCp hCt hOther
  have hFourB : B.card = 4 := by
    rcases core45_nine_one_eleven_remaining_counts h hS hm4 he4 hb hCore hCount hNine hOne with
      ⟨_, hThree⟩ | ⟨hFourB, _⟩
    · change N.card = 3 at hThree
      omega
    · exact hFourB
  let u := m / 2
  change m % 4 = 2 at hm4
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have huLo : 4157 ≤ u := by dsimp only [u]; omega
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hU : 2503 ≤ u := by omega
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimes (x : ℕ) (hx : x ∈ B) : x.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP (hBG hx))))
  obtain ⟨hBlocks, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product hOdd hU
  obtain ⟨hDisjoint, hSum⟩ := normalized_sophie_prime_factor_partition hOdd hU hPrimes hProduct
  have hQPos (sign : Bool) : 0 < Q sign := by
    cases sign
    · exact Nat.zero_lt_of_lt hMinus
    · exact Nat.zero_lt_of_lt hPlus
  have hpBoth : p ∣ plusBlock u * minusBlock u := by
    rw [hBlocks, ← hProduct]
    exact Finset.dvd_prod_of_mem id hp
  have hDivCase : ∃ sign, p ∣ Q sign := by
    rcases (hPrimes p hp).dvd_mul.mp hpBoth with hPlusDvd | hMinusDvd
    · exact ⟨true, hPlusDvd⟩
    · exact ⟨false, hMinusDvd⟩
  obtain ⟨sign, hpQ⟩ := hDivCase
  have hpMem : p ∈ (Q sign).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpQ, (hQPos sign).ne'⟩
  have hSep : Disjoint (Q sign).primeFactors (Q (!sign)).primeFactors := by
    cases sign
    · exact hDisjoint.symm
    · exact hDisjoint
  have hClean (x : ℕ) (hx : x ∈ B) (hxQ : x ∣ Q (!sign)) (q : ℕ) (hq : q ∈ G) :
      ¬ q ∣ x + 1 := by
    have hxMem := Nat.mem_primeFactors.mpr ⟨hPrimes x hx, hxQ, (hQPos (!sign)).ne'⟩
    have hxNe : x ≠ p := fun hEq => Finset.disjoint_left.mp hSep hpMem (hEq ▸ hxMem)
    intro hDvd
    have hChild : q ∈ C x := Finset.mem_filter.mpr ⟨hq, hDvd⟩
    rw [hOther x hx hxNe] at hChild
    exact Finset.notMem_empty _ hChild
  have hThreeClean := core45_nine_clean_sophie_block_card h hS hm4 he4 hb hCore (!sign)
    hCount hNine (show 8314 ≤ m by omega) hClean
  change 3 ≤ (Q (!sign)).primeFactors.card at hThreeClean
  have hPositive : 0 < (Q sign).primeFactors.card := Finset.card_pos.mpr ⟨p, hpMem⟩
  have hTotal : (Q sign).primeFactors.card + (Q (!sign)).primeFactors.card = B.card := by
    cases sign
    · exact (Nat.add_comm _ _).trans hSum
    · exact hSum
  have hOneBlock : (Q sign).primeFactors.card = 1 := by omega
  have huHi : u ≤ 5135 := core45_nine_sophie_early_singleton_cap h hS hm4 he4 hb hCore sign
    hCount hNine hmLo hp hpMem hCp hCt hOneBlock
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
  have hDivBlock : Q sign ∣ ∏ p ∈ B, p := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hPF : (Q sign).primeFactors = {p} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hpMem) (by simp [hOneBlock])).symm
  have hBlockProd := (divisor_prime_factors_of_prime_product hPrimes hDivBlock).2
  rw [hPF, Finset.prod_singleton] at hBlockProd
  have hBlockPrime : (Q sign).Prime := hBlockProd ▸ hPrimes p hp
  exact ⟨huLo, huHi, huPrime, sign, hBlockPrime⟩

#print axioms core45_nine_four_single_binary_leaf_window

end OMA.Erdos1052Z11NineFourSingleBinaryLeafWindow
