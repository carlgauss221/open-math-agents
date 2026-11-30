import Erdos1052Z11NearSixthNestedPart1
import Erdos1052Z11NearSixthNestedPart2
import Erdos1052Z11NearSixthNestedPart3
import Erdos1052Z11NearSixthNestedPart4

namespace OMA.Erdos1052Z11NearSixthNestedOrderChecks

open OMA.Erdos1052Z11NearFiveCandidateSupport (nearFirstFourCandidateList)
open OMA.Erdos1052Z11NearNineBinaryIndexCatalogs (nearSingleSophieNineBinaryIndexList)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearSixthNestedArithmetic
open OMA.Erdos1052Z11NearSixthNestedParentData (nearNestedParentCatalog near_nested_parent_mem)

private def chunks : List (List ℕ) :=
  [ nearNestedParentCatalog.take 27, (nearNestedParentCatalog.drop 27).take 43, (nearNestedParentCatalog.drop 70).take 85, nearNestedParentCatalog.drop 155 ]

private theorem nested_catalog_check : nestedListCheck nearNestedParentCatalog = true := by
  apply nested_list_check_of_chunks (chunks := chunks)
  · decide +kernel
  · simp only [chunks, List.all_cons, near_nested_chunk_1_check, near_nested_chunk_2_check, near_nested_chunk_3_check, near_nested_chunk_4_check,
      List.all_nil, Bool.and_self]

/-- A sixth candidate supplied by an exterior-supported fifth candidate
cannot divide the binary seed if it has the required order. -/
theorem near_sixth_of_fifth_exterior_not_dvd_binary {b c s d a j k : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hs : s ∈ nearSingleSophieNineBinaryIndexList)
    (hd : d ∈ nearFirstFourCandidateList b c)
    (ha : 1 ≤ a) (haMax : a ≤ 25) (hj : j ≤ 7) (hk : k ≤ 8)
    (hLoT : 58922351164924629223 ≤ 2 ^ a * 11 ^ j * d - 1)
    (hHiT : 2 ^ a * 11 ^ j * d - 1 < 22 * 10 ^ 26)
    (hLoU : 58922351164924629223 ≤ 2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1)
    (hHiU : 2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1 < 10 ^ 29)
    (hOrder : (4 * s) ∣ (2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1) - 1) :
    ¬ (2 * 11 ^ k * (2 ^ a * 11 ^ j * d - 1) - 1) ∣ 2 ^ (2 * s) + 1 :=
  result_of_nested_list_check nested_catalog_check hs (near_nested_parent_mem hb hc hd)
    ha haMax hj hk hLoT hHiT hLoU hHiU hOrder

#print axioms near_sixth_of_fifth_exterior_not_dvd_binary

end OMA.Erdos1052Z11NearSixthNestedOrderChecks
