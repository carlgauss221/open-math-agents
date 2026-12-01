import Erdos1052Z11NearSophieWitnessTable
import Erdos1052Z11NearEarlySophieBlocks
import Erdos1052Z11NearEighteenExponentWindow
import Erdos1052Z11NearSophieGoldilocks
import Erdos1052Z11Core45BinaryNot99074
import Erdos1052Z11NearNormalizedSophieBlocks
import Erdos1052Z11FarBinaryBlockLargeCounts

namespace OMA.Erdos1052Z11NearThreeLargeBinaryFactors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearEighteenExponentWindow (core45_near_eighteen_exponent_window)
open OMA.Erdos1052Z11NearSophieWitnessTable (near_half_index_sophie_witness_cases)
open OMA.Erdos1052Z11NearEarlySophieBlocks (core45_binary_blocks_composite_of_near_early_index)
open OMA.Erdos1052Z11NearSophieGoldilocks
  (goldilocks goldilocks_prime goldilocks_dvd_minus_16193_successor)
open OMA.Erdos1052Z11Core45BinaryNot99074 (core45_binary_ne_99074)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophie_successor_row_sound sophie_normalized_block_eq)
open OMA.Erdos1052Z11NearEighteenSophieSupport
  (core45_near_large_binary_successor_no_small_prime core45_binary_successor_no_goldilocks)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarBinaryBlockLargeCounts (core45_large_binary_count_of_seed_split_without_small_factors)
open OMA.Erdos1052Z11NearNoSmallSeedAtEighteen (core45_near_small_avoid_both_seeds_at_eighteen)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 22000

/-- A normalized binary seed has a composite Sophie block throughout the
retained close-profile half-index catalogue. -/
theorem core45_near_binary_has_composite_block_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    T.card ≤ 18 → ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ (¬ A.Prime ∨ ¬ D.Prime) := by
  intro P T m hCount
  let s := m / 2
  obtain ⟨hmLo, _, _, hsCatalog, _, _, _⟩ :=
    core45_near_eighteen_exponent_window h hS hm4 he4 hb hCore hc hcD hCount
  change 5006 ≤ m at hmLo
  change s ∈ nearEighteenBinaryHalfIndices at hsCatalog
  change m % 4 = 2 at hm4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨hFactor, hALarge, hDLarge⟩ := normalized_sophie_blocks_large_product hsOdd hsLo
  rw [hmEq] at hFactor
  have hDivRaw : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hADiv : plusBlock s ∣ 2 ^ m + 1 :=
    (hFactor ▸ dvd_mul_right (plusBlock s) (minusBlock s)).trans hDivRaw
  have hDDiv : minusBlock s ∣ 2 ^ m + 1 :=
    (hFactor ▸ dvd_mul_left (minusBlock s) (plusBlock s)).trans hDivRaw
  have hOne : (1 : ℕ) ≤ 10 ^ 45 := by decide
  rcases near_half_index_sophie_witness_cases hsCatalog with hEarly | hGold | hSpecial | ⟨sign, r, hRow⟩
  · obtain ⟨A,D,hAD,hA,hD,hNA,_⟩ :=
      core45_binary_blocks_composite_of_near_early_index h hS hm4 he4 hb hCore hEarly
    exact ⟨A,D,hAD,hA,hD,Or.inl hNA⟩
  · refine ⟨plusBlock s,minusBlock s,hFactor,hOne.trans_lt hALarge,hOne.trans_lt hDLarge,Or.inr ?_⟩
    intro hPrime
    have hDvd : goldilocks ∣ minusBlock s + 1 := by
      rw [hGold, show minusBlock 16193 = sophieMinus 16193 by decide +kernel]
      exact goldilocks_dvd_minus_16193_successor
    exact core45_binary_successor_no_goldilocks h hS hm4 he4 hb hCore hPrime hDLarge hDDiv goldilocks_prime hDvd
  · have hValue : m = 99074 := by omega
    exact (core45_binary_ne_99074 h hS hm4 he4 hb hCore hValue).elim
  · have hsResid : s % 8 = 1 ∨ s % 8 = 3 := core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
    obtain ⟨hrPrime,hrOdd,hrEleven,hrSmall,hrDvd⟩ := sophie_successor_row_sound hRow
    have hrTwo : r ≠ 2 := by have := Nat.odd_iff.mp hrOdd; omega
    rw [sophie_normalized_block_eq hsResid sign] at hrDvd
    have hObstruction {q : ℕ} (hqLarge : 10 ^ 45 < q) (hqDvd : q ∣ 2 ^ m + 1)
        (hSuccessor : r ∣ q + 1) : ¬ q.Prime := fun hqPrime =>
      core45_near_large_binary_successor_no_small_prime h hS hm4 he4 hb hCore hc hcD
        hqPrime hqLarge hqDvd hrPrime hrTwo hrEleven hrSmall hSuccessor
    refine ⟨plusBlock s,minusBlock s,hFactor,hOne.trans_lt hALarge,hOne.trans_lt hDLarge,?_⟩
    cases sign
    · exact Or.inr (hObstruction hDLarge hDDiv hrDvd)
    · exact Or.inl (hObstruction hALarge hADiv hrDvd)

/-- At least three of the seven large exteriors divide the binary seed.
There can be at most three large exteriors outside both seeds. -/
theorem core45_near_three_large_binary_factors_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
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
    T.card ≤ 18 → 3 ≤ B.card ∧ N.card ≤ 3 ∧
      (N.card = 3 → B.card = 3 ∧ E.card = 1) := by
  intro P T G m e X Y B E N hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨A,D,hAD,hA,hD,hNonprime⟩ :=
    core45_near_binary_has_composite_block_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hNoSmall := core45_near_small_avoid_both_seeds_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hNoX (p : ℕ) (hp : p ∈ S) (hDvd : p ∣ X) : False :=
    (hNoSmall p hp).1 (hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hB : 3 ≤ B.card := (core45_large_binary_count_of_seed_split_without_small_factors
    h hS hm4 he4 hb hCore hA hD hAD.symm hNoX).1 hNonprime
  obtain ⟨_,_,_,_,_,_,hE,hCard,_,_,_,_,_⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change 1 ≤ E.card at hE
  change B.card + E.card + N.card = 7 at hCard
  exact ⟨hB, by omega, fun hThree => ⟨by omega, by omega⟩⟩

#print axioms core45_near_binary_has_composite_block_at_eighteen
#print axioms core45_near_three_large_binary_factors_at_eighteen

end OMA.Erdos1052Z11NearThreeLargeBinaryFactors
