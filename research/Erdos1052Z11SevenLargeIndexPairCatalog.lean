import Erdos1052Z11SevenLargeBinaryCapsAtTwenty
import Erdos1052Z11SevenLargeElevenCapsByFactorCountAtTwenty
import Erdos1052Z11CompositeElevenDivisors
import Erdos1052Z11SevenLargeBinaryCatalogCountsAtTwenty
import Erdos1052Z11SevenLargeFilteredElevenCatalog
import Mathlib.Data.Finset.Prod

namespace OMA.Erdos1052Z11SevenLargeIndexPairCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SevenLargeSingleElevenNonseed (core45_seven_large_single_nonseed_needs_two_eleven_factors)
open OMA.Erdos1052Z11SevenLargeBinaryCapsAtTwenty (core45_seven_large_four_nonseeds_binary_caps_at_twenty)
open OMA.Erdos1052Z11SevenLargeThreeNonseedsLowEleven (core45_seven_large_three_nonseeds_binary_caps_at_twenty)
open OMA.Erdos1052Z11SevenLargeTwoNonseedsBinaryCapsAtTwenty
  (core45_seven_large_at_most_two_nonseeds_binary_caps_at_twenty)
open OMA.Erdos1052Z11SevenLargeElevenCapsByFactorCountAtTwenty
  (core45_near_seven_large_eleven_caps_by_factor_count_at_twenty
    core45_far_seven_large_eleven_caps_by_factor_count_at_twenty)
open OMA.Erdos1052Z11SevenLargeIndexCasesAtTwenty (core45_seven_large_at_twenty_index_cases)
open OMA.Erdos1052Z11CompositeElevenDivisors (core45_seven_large_at_twenty_eleven_index_prime)
open OMA.Erdos1052Z11SevenLargeBinaryCatalogCountsAtTwenty
open OMA.Erdos1052Z11SevenLargeFilteredElevenCatalog

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- Counts of large primes outside the seeds, in the binary seed, and in the eleven seed. -/
def sevenLargeFactorCounts : Finset (ℕ × ℕ × ℕ) :=
  {(1, 2, 4), (1, 3, 3), (1, 4, 2),
    (2, 2, 3), (2, 3, 2), (2, 4, 1), (3, 2, 2), (3, 3, 1), (4, 2, 1)}

/-- The binary cutoff used to filter the catalog. True covers either profile.
False uses the bound with both close primes absent. -/
def binaryCapForCounts (close : Bool) (nonseeds binary : ℕ) : ℕ :=
  if nonseeds ≤ 2 then
    if binary = 2 then (if close then 33250 else 32934)
    else if binary = 3 then (if close then 49278 else 48798)
    else (if close then 57290 else 56730)
  else if nonseeds = 3 then
    if binary = 2 then (if close then 35310 else 34746)
    else (if close then 49278 else 48798)
  else (if close then 55586 else 54890)

/-- The eleven cutoff used to filter the catalog at a fixed factor count. -/
def elevenCapForCount (close : Bool) (eleven : ℕ) : ℕ :=
  if eleven = 1 then (if close then 74290 else 73554)
  else if eleven = 2 then (if close then 111350 else 110242)
  else if eleven = 3 then (if close then 129878 else 128586)
  else (if close then 139142 else 137762)

/-- Candidate half-index pairs with the specified counts of large factors. -/
def sevenLargeIndexPairs (close : Bool) (nonseeds binary eleven : ℕ) : Finset (ℕ × ℕ) :=
  (binaryHalfIndicesUpTo (binaryCapForCounts close nonseeds binary)).toFinset ×ˢ
    elevenHalfIndicesUpTo (elevenCapForCount close eleven)

private theorem factor_counts_mem {nonseeds binary eleven : ℕ}
    (hCount : binary + eleven + nonseeds = 7) (hB : 2 ≤ binary)
    (hELo : 1 ≤ eleven) (hEHi : eleven ≤ 4)
    (hNLo : 1 ≤ nonseeds) (hNHi : nonseeds ≤ 4)
    (hOne : nonseeds = 1 → 2 ≤ eleven) :
    (nonseeds, binary, eleven) ∈ sevenLargeFactorCounts := by
  have hCases : nonseeds = 1 ∨ nonseeds = 2 ∨ nonseeds = 3 ∨ nonseeds = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · have hE := hOne rfl
    have hBE : (binary = 2 ∧ eleven = 4) ∨ (binary = 3 ∧ eleven = 3) ∨
        (binary = 4 ∧ eleven = 2) := by omega
    rcases hBE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hBE : (binary = 2 ∧ eleven = 3) ∨ (binary = 3 ∧ eleven = 2) ∨
        (binary = 4 ∧ eleven = 1) := by omega
    rcases hBE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hBE : (binary = 2 ∧ eleven = 2) ∨ (binary = 3 ∧ eleven = 1) := by omega
    rcases hBE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hBE : binary = 2 ∧ eleven = 1 := by omega
    obtain ⟨rfl, rfl⟩ := hBE
    decide

private theorem eleven_cap_far_le (eleven : ℕ) :
    elevenCapForCount false eleven ≤ elevenCapForCount true eleven := by
  by_cases hOne : eleven = 1
  · simp [elevenCapForCount, hOne]
  by_cases hTwo : eleven = 2
  · simp [elevenCapForCount, hTwo]
  by_cases hThree : eleven = 3
  · simp [elevenCapForCount, hThree]
  · simp [elevenCapForCount, hOne, hTwo, hThree]

/-- Every solution with seven large exteriors lies in one of the nine
factor profiles and in its finite catalog of half-index pairs. -/
theorem core45_seven_large_index_pair_mem_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 7 →
      (N.card, B.card, E.card) ∈ sevenLargeFactorCounts ∧
      (m / 2, e / 2) ∈ sevenLargeIndexPairs true N.card B.card E.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) →
        (m / 2, e / 2) ∈ sevenLargeIndexPairs false N.card B.card E.card) := by
  intro P T G m e B E N hCount hG
  obtain ⟨_, _, hCounts, hBLo, hELo, hEHi, hNLo, hNHi⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change B.card + E.card + N.card = 7 at hCounts
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  change E.card ≤ 4 at hEHi
  change 1 ≤ N.card at hNLo
  change N.card ≤ 4 at hNHi
  have hOne : N.card = 1 → 2 ≤ E.card :=
    core45_seven_large_single_nonseed_needs_two_eleven_factors h hS hm4 he4 hb hCore hCount hG
  have hProfile := factor_counts_mem hCounts hBLo hELo hEHi hNLo hNHi hOne
  have hBinary : m ≤ binaryCapForCounts true N.card B.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ binaryCapForCounts false N.card B.card) := by
    rcases (show N.card ≤ 2 ∨ N.card = 3 ∨ N.card = 4 by omega) with hLow | hThree | hFour
    · obtain ⟨_, hNear, hFar⟩ := core45_seven_large_at_most_two_nonseeds_binary_caps_at_twenty
        h hS hm4 he4 hb hCore hCount hG hLow
      refine ⟨?_, fun hAbsent => ?_⟩
      · rw [binaryCapForCounts, if_pos hLow]
        exact hNear
      · rw [binaryCapForCounts, if_pos hLow]
        exact hFar hAbsent
    · obtain ⟨_, hNear, hFar⟩ := core45_seven_large_three_nonseeds_binary_caps_at_twenty
        h hS hm4 he4 hb hCore hCount hG hThree
      have hNotLow : ¬ N.card ≤ 2 := by omega
      refine ⟨?_, fun hAbsent => ?_⟩
      · rw [binaryCapForCounts, if_neg hNotLow, if_pos hThree]
        exact hNear
      · rw [binaryCapForCounts, if_neg hNotLow, if_pos hThree]
        exact hFar hAbsent
    · obtain ⟨hNear, hFar⟩ := core45_seven_large_four_nonseeds_binary_caps_at_twenty
        h hS hm4 he4 hb hCore hCount hG hFour
      exact ⟨by simpa [binaryCapForCounts, hFour] using hNear,
        fun hAbsent => by simpa [binaryCapForCounts, hFour] using hFar hAbsent⟩
  have hElevenCases : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 ∨ E.card = 4 := by omega
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : e ≤ elevenCapForCount false E.card := by
    obtain ⟨hE1, hE2, hE3, hE4⟩ := core45_far_seven_large_eleven_caps_by_factor_count_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG
    rcases hElevenCases with hE | hE | hE | hE
    · simpa [elevenCapForCount, hE] using hE1 hE
    · simpa [elevenCapForCount, hE] using hE2 hE
    · simpa [elevenCapForCount, hE] using hE3 hE
    · simpa [elevenCapForCount, hE] using hE4 hE
  have hNear : e ≤ elevenCapForCount true E.card := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      obtain ⟨hE1, hE2, hE3, hE4⟩ := core45_near_seven_large_eleven_caps_by_factor_count_at_twenty
        h hS hm4 he4 hb hCore hc hcD hCount hG
      rcases hElevenCases with hE | hE | hE | hE
      · simpa [elevenCapForCount, hE] using hE1 hE
      · simpa [elevenCapForCount, hE] using hE2 hE
      · simpa [elevenCapForCount, hE] using hE3 hE
      · simpa [elevenCapForCount, hE] using hE4 hE
    · exact (hFar fun c hc hcD => hClose ⟨c, hc, hcD⟩).trans (eleven_cap_far_le E.card)
  have hSIndex := (core45_seven_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1
  have hTIndex := (core45_seven_large_at_twenty_eleven_index_prime h hS hm4 he4 hb hCore hCount hG).2
  have hMem (close : Bool) (hmHi : m ≤ binaryCapForCounts close N.card B.card)
      (heHi : e ≤ elevenCapForCount close E.card) :
      (m / 2, e / 2) ∈ sevenLargeIndexPairs close N.card B.card E.card := by
    rw [sevenLargeIndexPairs, Finset.mem_product, List.mem_toFinset,
      mem_binary_half_indices_up_to, mem_eleven_half_indices_up_to]
    exact ⟨⟨hSIndex, (Nat.mul_div_le m 2).trans hmHi⟩,
      ⟨hTIndex, (Nat.mul_div_le e 2).trans heHi⟩⟩
  exact ⟨hProfile, hMem true hBinary.1 hNear, fun hAbsent => hMem false (hBinary.2 hAbsent) (hFar hAbsent)⟩

/-- Exact cardinalities of the finite catalog products at each count profile. -/
def sevenLargeIndexPairCount (close : Bool) : ℕ → ℕ → ℕ → ℕ
  | 1, 2, 4 => if close then 463730 else 452400
  | 1, 3, 3 => if close then 863730 else 853138
  | 1, 4, 2 => if close then 948766 else 920799
  | 2, 2, 3 => if close then 433236 else 423852
  | 2, 3, 2 => if close then 745290 else 735702
  | 2, 4, 1 => if close then 625159 else 606399
  | 3, 2, 2 => if close then 414050 else 391281
  | 3, 3, 1 => if close then 491085 else 484502
  | 4, 2, 1 => if close then 597097 else 584797
  | _, _, _ => 0

theorem seven_large_index_pairs_card {close : Bool} {nonseeds binary eleven : ℕ}
    (hProfile : (nonseeds, binary, eleven) ∈ sevenLargeFactorCounts) :
    (sevenLargeIndexPairs close nonseeds binary eleven).card =
      sevenLargeIndexPairCount close nonseeds binary eleven := by
  simp only [sevenLargeFactorCounts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hProfile
  rcases hProfile with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals cases close <;>
    simp [sevenLargeIndexPairs, sevenLargeIndexPairCount, binaryCapForCounts, elevenCapForCount,
      Finset.card_product, List.toFinset_card_of_nodup (binary_half_indices_up_to_nodup _),
      binary_half_indices_up_to_32934_length, binary_half_indices_up_to_33250_length,
      binary_half_indices_up_to_34746_length, binary_half_indices_up_to_35310_length,
      binary_half_indices_up_to_48798_length, binary_half_indices_up_to_49278_length,
      binary_half_indices_up_to_54890_length, binary_half_indices_up_to_55586_length,
      binary_half_indices_up_to_56730_length, binary_half_indices_up_to_57290_length,
      eleven_half_indices_up_to_card_73554, eleven_half_indices_up_to_card_74290,
      eleven_half_indices_up_to_card_110242, eleven_half_indices_up_to_card_111350,
      eleven_half_indices_up_to_card_128586, eleven_half_indices_up_to_card_129878,
      eleven_half_indices_up_to_card_137762, eleven_half_indices_up_to_card_139142]

theorem seven_large_index_pairs_card_le {close : Bool} {nonseeds binary eleven : ℕ}
    (hProfile : (nonseeds, binary, eleven) ∈ sevenLargeFactorCounts) :
    (sevenLargeIndexPairs close nonseeds binary eleven).card ≤ (if close then 948766 else 920799) := by
  rw [seven_large_index_pairs_card hProfile]
  simp only [sevenLargeFactorCounts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hProfile
  rcases hProfile with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals cases close <;> decide

#print axioms core45_seven_large_index_pair_mem_at_twenty
#print axioms seven_large_index_pairs_card
#print axioms seven_large_index_pairs_card_le

end OMA.Erdos1052Z11SevenLargeIndexPairCatalog
