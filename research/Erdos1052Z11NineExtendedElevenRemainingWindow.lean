import Erdos1052Z11NineExtendedElevenIndexDisjoint
import Erdos1052Z11FarNineElevenRemainingWindow
import Erdos1052Z11FarNineBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineExtendedElevenRemainingWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineElevenRemainingWindow (core45_nine_eleven_half_in_remaining_window)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearElevenWideRemainingWindow
  (nearElevenWideRemainingCandidates near_eleven_wide_remaining_candidates_card)
open OMA.Erdos1052Z11NineExtendedElevenDivisorData
  (extendedElevenRows extendedElevenIndices extended_eleven_index_in_window
    extended_eleven_indices_card extended_eleven_indices_disjoint)
open OMA.Erdos1052Z11NearElevenSmallDivisorCheck
  (elevenSmallDivisorRowCheck eleven_small_divisor_of_row_check)
open private mem_prime_window from Erdos1052Z11NearElevenWideRemainingWindow
open private not_dvd_large_prime_product from Erdos1052Z11NearElevenSmallDivisorObstruction

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- The common eleven half-index catalog after the additional direct divisor checks. -/
def extendedElevenCandidates : Finset ℕ :=
  nearElevenWideRemainingCandidates \ extendedElevenIndices

private theorem extended_indices_subset : extendedElevenIndices ⊆ nearElevenWideRemainingCandidates := by
  intro t ht
  obtain ⟨hLo,hHi,hPrime⟩ := extended_eleven_index_in_window ht
  exact Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr (mem_prime_window hLo hHi hPrime),
      Finset.disjoint_left.mp extended_eleven_indices_disjoint ht⟩

theorem extended_eleven_candidates_card : extendedElevenCandidates.card = 10742 := by
  unfold extendedElevenCandidates
  rw [Finset.card_sdiff_of_subset extended_indices_subset,
    near_eleven_wide_remaining_candidates_card, extended_eleven_indices_card]

/-- A checked divisor of the normalized eleven seed excludes its half-index. -/
theorem core45_nine_eleven_half_avoids_checked_divisor {n b t q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → elevenSmallDivisorRowCheck (t,q) = true →
      n.factorization 11 / 2 ≠ t := by
  intro P T G hCount hNine hCheck hEq
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  change e / 2 = t at hEq
  change e % 4 = 2 at he4
  have he : 2 * t = e := by omega
  have htOdd : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨hqLo,hqHi,hqDvd⟩ := eleven_small_divisor_of_row_check hCheck htOdd
  rw [he] at hqDvd
  change q ∣ Y at hqDvd
  have hProduct : (∏ p ∈ G.filter (fun p => p ∣ Y), p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  have hPrime (p : ℕ) (hp : p ∈ G.filter (fun p => p ∣ Y)) :
      p.Prime ∧ 10 ^ 45 < p := by
    obtain ⟨hpT,hpLarge⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)), hpLarge⟩
  rw [← hProduct] at hqDvd
  exact not_dvd_large_prime_product hPrime hqLo hqHi hqDvd

/-- The additional direct divisors exclude the same eleven half-indices in both profiles. -/
theorem core45_nine_eleven_half_in_extended_window {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 →
      n.factorization 11 / 2 ∈ extendedElevenCandidates := by
  intro P T G hCount hNine
  refine Finset.mem_sdiff.mpr ⟨
    core45_nine_eleven_half_in_remaining_window h hS hm4 he4 hb hCore hCount hNine, ?_⟩
  intro hIndex
  change n.factorization 11 / 2 ∈ extendedElevenRows.indices.toFinset at hIndex
  obtain ⟨⟨t,q⟩,hRow,hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hIndex)
  have hCheck := (Bool.and_eq_true_iff.mp (extendedElevenRows.checked (t,q) hRow).2.2).1
  exact core45_nine_eleven_half_avoids_checked_divisor h hS hm4 he4 hb hCore
    hCount hNine hCheck hEq.symm

#print axioms core45_nine_eleven_half_avoids_checked_divisor
#print axioms core45_nine_eleven_half_in_extended_window
#print axioms extended_eleven_candidates_card

end OMA.Erdos1052Z11NineExtendedElevenRemainingWindow
