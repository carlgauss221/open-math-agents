import Erdos1052Z11SupportBinaryIndexLists

namespace OMA.Erdos1052Z11SingleSophieBinaryCatalogs

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (farBinaryHalfIndices7571 nearBinaryHalfIndices7851)
open OMA.Erdos1052Z11SupportIndexLists
  (farBinaryIndexList nearBinaryIndexList far_binary_index_list_eq near_binary_index_list_eq)

set_option maxRecDepth 12000

def farSingleSophieBinaryIndices : Finset ℕ :=
  farBinaryHalfIndices7571.filter (fun s => s ≤ 3389)

def nearSingleSophieBinaryIndices : Finset ℕ :=
  nearBinaryHalfIndices7851.filter (fun s => s ≤ 3533)

def farSingleSophieBinaryIndexList : List ℕ :=
  [2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251, 3373, 3389]

def nearSingleSophieBinaryIndexList : List ℕ :=
  farSingleSophieBinaryIndexList ++ [3533]

theorem far_single_sophie_binary_index_list_eq :
    farSingleSophieBinaryIndexList.toFinset = farSingleSophieBinaryIndices := by
  calc
    _ = (farBinaryIndexList.filter (fun s => decide (s ≤ 3389))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq,
      far_binary_index_list_eq, farSingleSophieBinaryIndices]

theorem near_single_sophie_binary_index_list_eq :
    nearSingleSophieBinaryIndexList.toFinset = nearSingleSophieBinaryIndices := by
  calc
    _ = (nearBinaryIndexList.filter (fun s => decide (s ≤ 3533))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq,
      near_binary_index_list_eq, nearSingleSophieBinaryIndices]

theorem far_single_sophie_binary_index_list_nodup : farSingleSophieBinaryIndexList.Nodup := by
  decide +kernel

theorem near_single_sophie_binary_index_list_nodup : nearSingleSophieBinaryIndexList.Nodup := by
  decide +kernel

theorem single_sophie_binary_catalog_counts :
    farSingleSophieBinaryIndices.card = 13 ∧ nearSingleSophieBinaryIndices.card = 14 :=
  ⟨(congrArg Finset.card far_single_sophie_binary_index_list_eq.symm).trans
      (List.toFinset_card_of_nodup far_single_sophie_binary_index_list_nodup),
    (congrArg Finset.card near_single_sophie_binary_index_list_eq.symm).trans
      (List.toFinset_card_of_nodup near_single_sophie_binary_index_list_nodup)⟩

#print axioms far_single_sophie_binary_index_list_eq
#print axioms near_single_sophie_binary_index_list_eq
#print axioms single_sophie_binary_catalog_counts

end OMA.Erdos1052Z11SingleSophieBinaryCatalogs
