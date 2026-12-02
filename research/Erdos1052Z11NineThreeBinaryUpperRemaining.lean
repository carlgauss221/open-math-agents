import Erdos1052Z11NineThreeBinaryRefinedCatalog
import Erdos1052Z11NineThreeBinaryDeepDirectDivisors
import Erdos1052Z11NineThreeBinaryLateLowerFermatData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryUpperRemaining

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineExtendedThreeBinaryCount
  (threeBinaryRefinedIndexList three_binary_refined_candidates_eq)
open OMA.Erdos1052Z11NineThreeBinaryRefinedCatalog (core45_nine_three_binary_half_in_refined_catalog)
open OMA.Erdos1052Z11NineThreeBinaryDeepDirectDivisors
  (deepBinaryDivisorRows core45_nine_binary_half_avoids_deep_divisors)
open OMA.Erdos1052Z11NineThreeBinaryLateLowerFermatRows
  (lateLowerFermatRows late_lower_signed_rows_checked)
open OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows (early_fermat_row_sound)
open OMA.Erdos1052Z11NineThreeBinarySophieSign
  (core45_nine_three_binary_sophie_prime_sign sophie_block_not_prime_of_checked_successor)
open private checkWitnessPartition mem_of_checked_partition from Erdos1052Z11NineThreeBinaryCandidateData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- The half-indices after the direct divisor and lower signed Fermat exclusions. -/
def threeBinaryUpperIndexList : List ℕ :=
  [68483, 70753, 75211, 78643, 78697, 79561, 79777, 79801, 79811, 80713, 80897, 81001,
   83737, 84313, 84737, 85313, 85363, 87041, 87481, 88523, 88793, 88993, 89561, 90481,
   91297, 91873, 92857, 92921, 93491, 93889, 94057, 94273, 95203, 95339, 95393, 95723,
   96353, 96419, 96553, 96601, 97777, 99961, 100297, 101449, 103177, 103699, 103969, 104513,
   104723, 105097, 105491, 106033, 106129, 106219, 106243, 106417, 106433, 106721]

def threeBinaryUpperRemaining : Finset ℕ := threeBinaryUpperIndexList.toFinset

private theorem upper_list_length : threeBinaryUpperIndexList.length = 58 := by
  decide +kernel

private theorem upper_list_nodup : threeBinaryUpperIndexList.Nodup := by
  decide +kernel

theorem three_binary_upper_remaining_card : threeBinaryUpperRemaining.card = 58 :=
  (List.toFinset_card_of_nodup upper_list_nodup).trans upper_list_length

private theorem upper_list_lower_checked :
    threeBinaryUpperIndexList.all (fun s => decide (68483 ≤ s)) = true := by
  decide +kernel

private theorem catalogs_partition_checked :
    checkWitnessPartition threeBinaryRefinedIndexList (deepBinaryDivisorRows.map Prod.fst)
      (lateLowerFermatRows.map Prod.fst) threeBinaryUpperIndexList = true := by
  decide +kernel

/-- With exactly three large binary factors, the 52 additional exclusions
leave 58 half-indices and imply a lower valuation bound directly on n. -/
theorem core45_nine_three_binary_half_in_upper_remaining {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 9 → B.card = 3 →
      m / 2 ∈ threeBinaryUpperRemaining ∧ 136966 ≤ m := by
  intro P T G m B hCount hNine hThree
  obtain ⟨hRefined,_⟩ := core45_nine_three_binary_half_in_refined_catalog
    h hS hm4 he4 hb hCore hCount hNine hThree
  rw [three_binary_refined_candidates_eq] at hRefined
  rcases mem_of_checked_partition catalogs_partition_checked (List.mem_toFinset.mp hRefined)
    with hDirect | hFermat | hUpper
  · exact (core45_nine_binary_half_avoids_deep_divisors h hS hm4 he4 hb hCore hCount hNine hDirect).elim
  · exfalso
    obtain ⟨⟨s,sign,r⟩,hRow,hEq⟩ := List.mem_map.mp hFermat
    change s = m / 2 at hEq
    subst s
    obtain ⟨hSuccessor,hComposite⟩ :=
      early_fermat_row_sound (List.all_eq_true.mp late_lower_signed_rows_checked (m / 2,sign,r) hRow)
    obtain ⟨hDivides,hPrime⟩ := core45_nine_three_binary_sophie_prime_sign
      h hS hm4 he4 hb hCore hCount hNine hThree
    have hOther := sophie_block_not_prime_of_checked_successor
      h hS hm4 he4 hb hCore (hDivides (!sign)) hSuccessor
    cases sign
    · exact hPrime.elim hComposite hOther
    · exact hPrime.elim hOther hComposite
  · have hLo : 68483 ≤ m / 2 :=
      of_decide_eq_true (List.all_eq_true.mp upper_list_lower_checked (m / 2) hUpper)
    exact ⟨List.mem_toFinset.mpr hUpper, by omega⟩

#print axioms three_binary_upper_remaining_card
#print axioms core45_nine_three_binary_half_in_upper_remaining

end OMA.Erdos1052Z11NineThreeBinaryUpperRemaining
