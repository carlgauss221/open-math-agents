import Erdos1052Z11NineExtendedBinaryIndexDisjoint
import Erdos1052Z11FarNineBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow
  (core45_nine_binary_half_in_remaining_window core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNineBinaryRemainingWindow
  (nearBinaryRemainingCandidates near_binary_remaining_candidates_card)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData
  (extendedBinaryRows extendedBinaryIndices extended_binary_index_is_prime extended_binary_indices_card
    extended_binary_indices_disjoint)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binary_small_divisor_of_row_check)
open private mem_window from Erdos1052Z11NearNineBinaryRemainingWindow
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- The common binary half-index catalog after the additional direct divisor checks. -/
def extendedBinaryCandidates : Finset ℕ :=
  nearBinaryRemainingCandidates \ extendedBinaryIndices

private theorem extended_indices_subset : extendedBinaryIndices ⊆ nearBinaryRemainingCandidates := by
  intro s hs
  obtain ⟨hLo,hHi,hPrime⟩ := extended_binary_index_is_prime hs
  exact Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr (mem_window hLo hHi hPrime),
      Finset.disjoint_left.mp extended_binary_indices_disjoint hs⟩

/-- There are 2455 prime half-indices after the two disjoint divisor sieves. -/
theorem extended_binary_candidates_card : extendedBinaryCandidates.card = 2455 := by
  unfold extendedBinaryCandidates
  rw [Finset.card_sdiff_of_subset extended_indices_subset,
    near_binary_remaining_candidates_card, extended_binary_indices_card]

/-- The extended catalog applies to both nine-large profiles. -/
theorem core45_nine_binary_half_in_extended_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      padicValNat 2 n / 2 ∈ extendedBinaryCandidates := by
  intro P T G hCount hNine
  refine Finset.mem_sdiff.mpr ⟨
    core45_nine_binary_half_in_remaining_window h hS hm4 he4 hb hCore hCount hNine, ?_⟩
  intro hIndex
  let m := padicValNat 2 n
  let X := (2 ^ m + 1) / 5
  change m / 2 ∈ extendedBinaryRows.indices.toFinset at hIndex
  obtain ⟨⟨s,q⟩, hRow, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hIndex)
  change s = m / 2 at hEq
  change m % 4 = 2 at hm4
  have hm : 2 * s = m := by omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by omega)
  obtain ⟨hqLo,hqHi,hqDvd⟩ := binary_small_divisor_of_row_check
    (Bool.and_eq_true_iff.mp (extendedBinaryRows.checked (s,q) hRow).2.2).1 hsOdd
  rw [hm] at hqDvd
  change q ∣ X at hqDvd
  have hProduct : (∏ p ∈ G.filter (fun p => p ∣ X), p) = X :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hPrime (p : ℕ) (hp : p ∈ G.filter (fun p => p ∣ X)) :
      p.Prime ∧ 10 ^ 45 < p := by
    obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)), hpLarge⟩
  rw [← hProduct] at hqDvd
  exact not_dvd_large_prime_product hPrime hqLo hqHi hqDvd

#print axioms core45_nine_binary_half_in_extended_window
#print axioms extended_binary_candidates_card

end OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
