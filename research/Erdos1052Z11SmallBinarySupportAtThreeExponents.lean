import Erdos1052Z11NearTenPrefixWeight457
import Erdos1052Z11FarNineWeight327AtTwenty
import Erdos1052Z11FarPrefixSeedsBelow2764
import Erdos1052Z11NearPrefixSeedsBelow2764

namespace OMA.Erdos1052Z11SophieSourceBudget

open OMA.Erdos1052Z11NearTenPrefixWeight457 (core45_near_ten_small_prefix_weight_le_457)
open OMA.Erdos1052Z11FarNineWeight327AtTwenty (core45_far_nine_small_prefix_weight_le_327_at_twenty)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764 (far_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764 (near_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

/-- Nine small exteriors avoid each of the three binary seeds in both profiles. -/
theorem core45_small_binary_support_le_five_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    T.card ≤ 20 → G.card = 6 → (S.filter (fun p => p ∣ X)).card ≤ 5 := by
  intro P T S G X hCount hG
  let m := padicValNat 2 n
  let L := S.filter (fun p => p ∣ X)
  change L.card ≤ 5
  change m = 5314 ∨ m = 5318 ∨ m = 7522 at hmCases
  have hHalf : m / 2 = 2657 ∨ m / 2 = 2659 ∨ m / 2 = 3761 := by omega
  have hTable : m / 2 ∈ binaryHalvesThrough2558 := by
    rcases hHalf with hh | hh | hh <;> rw [hh] <;> decide +kernel
  have hEq : 2 * (m / 2) = m := by change m % 4 = 2 at hm4; omega
  have hSCard : S.card ≤ 14 := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)))
  have hNine (U : Finset ℕ) (hU : U ⊆ S) (hSize : U.card = 9)
      (hNo : ∀ p ∈ U, ¬ p ∣ X) : L.card ≤ 5 := by
    have hDisj : Disjoint U L := Finset.disjoint_left.mpr
      (fun p hpU hpL => hNo p hpU (Finset.mem_filter.mp hpL).2)
    have hLS : L ⊆ S := Finset.filter_subset _ _
    have hCards : (U ∪ L).card ≤ 14 := (Finset.card_le_card (Finset.union_subset hU hLS)).trans hSCard
    rw [Finset.card_union_of_disjoint hDisj, hSize] at hCards
    omega
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨U, hU, hSize, _, hCatalog, _⟩ := core45_near_ten_small_prefix_weight_le_457
      h hS hm4 he4 hb hCore hc hcD hCount hG
    refine hNine U hU hSize fun p hp => ?_
    have hNo := near_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hp) hTable
      (hPrime p (hU hp))
    rwa [hEq] at hNo
  · have hFar (p : ℕ) (hp : p ∈ closePrimes) : ¬ p ∣ n := fun hd => hClose ⟨p, hp, hd⟩
    obtain ⟨U, hU, hSize, _, hCatalog⟩ := core45_far_nine_small_prefix_weight_le_327_at_twenty
      h hS hm4 he4 hb hCore hFar hCount hG
    refine hNine U hU hSize fun p hp => ?_
    have hNo := far_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hp) hTable
      (hPrime p (hU hp))
    rwa [hEq] at hNo

#print axioms core45_small_binary_support_le_five_at_twenty

end OMA.Erdos1052Z11SophieSourceBudget
