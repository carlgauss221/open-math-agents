import Erdos1052Z11SupportBinaryIndexLists
import Erdos1052Z11SupportIndexElevenPages1
import Erdos1052Z11SupportIndexElevenPages2
import Erdos1052Z11SupportIndexElevenPages3
import Erdos1052Z11SupportIndexElevenPages4

namespace OMA.Erdos1052Z11SupportIndexLists

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve
  (nearSixteenElevenSurvivors nearUpperElevenExcluded)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445 nearElevenSurvivors16091)
open OMA.Erdos1052Z11FiveLargeElevenWitnesses
  (fiveLargeElevenWitnessRows fiveLargeElevenExcludedByDivisor)
open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)
open private filtered_difference_eq from Erdos1052Z11RefinedHalfIndexCatalogs

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def nearElevenIndexList : List ℕ :=
  nearElevenPage0 ++ nearElevenPage1 ++ nearElevenPage2 ++ nearElevenPage3 ++ nearElevenPage4 ++ nearElevenPage5 ++ nearElevenPage6 ++ nearElevenPage7

private theorem near_eleven_list_checked : nearElevenIndexList.all nearElevenCheck = true := by
  simp only [nearElevenIndexList, List.all_append,
    near_eleven_page0_checked, near_eleven_page1_checked, near_eleven_page2_checked, near_eleven_page3_checked, near_eleven_page4_checked, near_eleven_page5_checked, near_eleven_page6_checked, near_eleven_page7_checked, Bool.and_self]

def farElevenIndexList : List ℕ := nearElevenIndexList.filter (fun t => decide (t < 15112))

theorem near_eleven_index_list_nodup : nearElevenIndexList.Nodup :=
  (List.isChain_iff_pairwise.mp (by decide +kernel : nearElevenIndexList.IsChain (· < ·))).imp Nat.ne_of_lt

theorem far_eleven_index_list_nodup : farElevenIndexList.Nodup :=
  near_eleven_index_list_nodup.filter _

theorem near_eleven_index_list_eq : nearElevenIndexList.toFinset = nearElevenHalfIndices15669 := by
  have hSub : nearElevenIndexList.toFinset ⊆ nearElevenHalfIndices15669 := fun t ht =>
    mem_near_eleven_catalog (List.all_eq_true.mp near_eleven_list_checked t (List.mem_toFinset.mp ht))
  have hCard : nearElevenIndexList.toFinset.card = 637 :=
    (List.toFinset_card_of_nodup near_eleven_index_list_nodup).trans (by decide +kernel)
  exact Finset.eq_of_subset_of_card_le hSub
    (refined_half_index_catalog_counts.2.2.2.trans hCard.symm).le

private theorem far_eleven_filter_eq :
    farElevenHalfIndices15112 = nearElevenHalfIndices15669.filter (fun t => t < 15112) := by
  let excluded := insert 521 fiveLargeElevenExcludedByDivisor
  have hNear : nearElevenHalfIndices15669 = (nearSixteenElevenSurvivors.filter (· < 15669)) \ excluded :=
    filtered_difference_eq nearSixteenElevenSurvivors excluded (H := 16091) (by decide)
  calc
    _ = (nearSixteenElevenSurvivors.filter (· < 15112)) \ excluded :=
      filtered_difference_eq nearSixteenElevenSurvivors excluded (H := 19445) (by decide)
    _ = (((nearSixteenElevenSurvivors.filter (· < 15669)) \ excluded).filter (· < 15112)) :=
      (filtered_difference_eq nearSixteenElevenSurvivors excluded (H := 15669) (L := 15112) (by decide)).symm
    _ = _ := congrArg (fun xs : Finset ℕ => xs.filter (· < 15112)) hNear.symm

theorem far_eleven_index_list_eq : farElevenIndexList.toFinset = farElevenHalfIndices15112 := by
  calc
    _ = nearElevenIndexList.toFinset.filter (· < 15112) := by
      simp only [farElevenIndexList, List.toFinset_filter, decide_eq_true_eq]
    _ = nearElevenHalfIndices15669.filter (· < 15112) :=
      congrArg (fun xs : Finset ℕ => xs.filter (· < 15112)) near_eleven_index_list_eq
    _ = _ := far_eleven_filter_eq.symm

#print axioms near_eleven_index_list_eq
#print axioms far_eleven_index_list_eq

end OMA.Erdos1052Z11SupportIndexLists
