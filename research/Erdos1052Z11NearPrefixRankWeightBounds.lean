import Erdos1052Z11NearPrefixRankWeightBoundsFiveAndSix
import Erdos1052Z11NearSevenCatalogData
import Erdos1052Z11NearEightCatalogData
import Erdos1052Z11NearNineCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrefixRankWeightBounds

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList near_seven_prime_list_subset_eight)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList nearNinePrimeTree)
open private weightCheck weight_le_of_check from Erdos1052Z11NearPrefixRankWeightBoundsFiveAndSix
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem near_eight_weights_checked : nearEightPrimeList.all (weightCheck 91) = true := by
  decide +kernel

theorem near_eight_weight_le_91 {p : ℕ} (hp : p ∈ nearEightPrimeList) :
    padicValNat 2 (p + 1) ≤ 91 :=
  weight_le_of_check (List.all_eq_true.mp near_eight_weights_checked p hp)

theorem near_seven_weight_le_91 {p : ℕ} (hp : p ∈ nearSevenPrimeList) :
    padicValNat 2 (p + 1) ≤ 91 :=
  near_eight_weight_le_91 (near_seven_prime_list_subset_eight p hp)

private theorem checked_branch {cap size pivot : ℕ} {left right : CoreTree}
    (hLeft : left.toList.all (weightCheck cap) = true)
    (hRight : right.toList.all (weightCheck cap) = true) :
    (CoreTree.branch size pivot left right).toList.all (weightCheck cap) = true := by
  simp only [CoreTree.toList, List.all_append, hLeft, hRight, Bool.true_and]

private theorem near_nine_part1_checked :
    nearNinePrimeTreePart1.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_part2_checked :
    nearNinePrimeTreePart2.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_part3_checked :
    nearNinePrimeTreePart3.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_part4_checked :
    nearNinePrimeTreePart4.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_part5_checked :
    nearNinePrimeTreePart5.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_part6_checked :
    nearNinePrimeTreePart6.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_part7_checked :
    nearNinePrimeTreePart7.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_part8_checked :
    nearNinePrimeTreePart8.toList.all (weightCheck 117) = true := by decide +kernel

private theorem near_nine_weights_checked : nearNinePrimeList.all (weightCheck 117) = true :=
  @checked_branch 117 7150 52976280099104918601852716301048997 _ _
    (@checked_branch 117 3575 155584290694644343131942246416383 _ _
      (@checked_branch 117 1787 555744822012244173745307767807 _ _
        near_nine_part1_checked near_nine_part2_checked)
      (@checked_branch 117 1788 3919552781254213051187031355534927 _ _
        near_nine_part3_checked near_nine_part4_checked))
    (@checked_branch 117 3575 2759365161742270170970266233944408063 _ _
      (@checked_branch 117 1787 439898402831351004766838391299663251 _ _
        near_nine_part5_checked near_nine_part6_checked)
      (@checked_branch 117 1788 12820296468332833691689467445196020543 _ _
        near_nine_part7_checked near_nine_part8_checked))

theorem near_nine_weight_le_117 {p : ℕ} (hp : p ∈ nearNinePrimeList) :
    padicValNat 2 (p + 1) ≤ 117 :=
  weight_le_of_check (List.all_eq_true.mp near_nine_weights_checked p hp)

#print axioms near_seven_weight_le_91
#print axioms near_eight_weight_le_91
#print axioms near_nine_weight_le_117

end OMA.Erdos1052Z11NearPrefixRankWeightBounds
