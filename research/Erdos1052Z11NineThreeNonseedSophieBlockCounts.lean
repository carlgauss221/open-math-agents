import Erdos1052Z11NineExcludeElevenChain
import Erdos1052Z11NineThreeNonseedBinaryFloor
import Erdos1052Z11NineCleanSophieBlock
import Erdos1052Z11NineSophieSuppliedNotSingleton
import Erdos1052Z11NineSophieBinaryFactorCounts

import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeNonseedSophieBlockCounts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds (core45_nine_one_eleven_remaining_counts)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11NineExcludeElevenChain (core45_nine_three_nonseed_direct_eleven_pair)
open OMA.Erdos1052Z11NineThreeNonseedBinaryFloor (core45_nine_three_nonseed_binary_floor)
open OMA.Erdos1052Z11NineCleanSophieBlock (core45_nine_clean_sophie_block_card)
open OMA.Erdos1052Z11NineSophieSuppliedNotSingleton
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

/-- The block containing the unique binary supplier has two factors and
the other block has three. -/
theorem core45_nine_three_nonseed_sophie_block_counts {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      19646 ≤ m ∧ ∃ p ∈ B, ∃ t ∈ N, ∃ sign : Bool,
        C p = {t} ∧ C t = ∅ ∧ p ∈ (Q sign).primeFactors ∧
          (Q sign).primeFactors.card = 2 ∧ (Q (!sign)).primeFactors.card = 3 := by
  intro P T G m e X Y B E N C Q hCount hNine hOne hThree
  obtain ⟨r, s, t, p, hN, _, _, _, _, _, hp, hCp, hOther, _, hCt, _, _⟩ :=
    core45_nine_three_nonseed_direct_eleven_pair h hS hm4 he4 hb hCore hCount hNine hOne hThree
  change N = {r, s, t} at hN
  change ∀ x ∈ B, x ≠ p → C x = ∅ at hOther
  have ht : t ∈ N := by rw [hN]; simp
  have hmLo : 19646 ≤ m :=
    core45_nine_three_nonseed_binary_floor h hS hm4 he4 hb hCore hCount hNine hOne hThree
  have hFive : B.card = 5 := by
    rcases core45_nine_one_eleven_remaining_counts h hS hm4 he4 hb hCore hCount hNine hOne with
      ⟨hFive, _⟩ | ⟨_, hFour⟩
    · exact hFive
    · change N.card = 4 at hFour
      omega
  let u := m / 2
  change m % 4 = 2 at hm4
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hU : 2503 ≤ u := by dsimp only [u]; omega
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
  have hNotSingleton := core45_nine_sophie_supplied_not_singleton h hS hm4 he4 hb hCore sign
    hCount hNine hmLo hp hpMem hCp hCt
  change 3 ≤ (Q (!sign)).primeFactors.card at hThreeClean
  change (Q sign).primeFactors.card ≠ 1 at hNotSingleton
  have hPositive : 0 < (Q sign).primeFactors.card := Finset.card_pos.mpr ⟨p, hpMem⟩
  have hTotal : (Q sign).primeFactors.card + (Q (!sign)).primeFactors.card = B.card := by
    cases sign
    · exact (Nat.add_comm _ _).trans hSum
    · exact hSum
  exact ⟨hmLo, p, hp, t, ht, sign, hCp, hCt, hpMem, by omega, by omega⟩

#print axioms core45_nine_three_nonseed_sophie_block_counts

end OMA.Erdos1052Z11NineThreeNonseedSophieBlockCounts
