import Erdos1052Z11SupportBinaryIndexLists

namespace OMA.Erdos1052Z11SingleSophieEndpointCatalogs

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (farBinaryHalfIndices7571 nearBinaryHalfIndices7851)
open OMA.Erdos1052Z11SupportIndexLists
  (farBinaryIndexList nearBinaryIndexList far_binary_index_list_eq near_binary_index_list_eq)

set_option maxRecDepth 12000

def farSingleSophieEndpointBinaryIndices : Finset ℕ :=
  farBinaryHalfIndices7571.filter (fun s => s ≤ 3251)

def nearSingleSophieEndpointBinaryIndices : Finset ℕ :=
  nearBinaryHalfIndices7851.filter (fun s => s ≤ 3389)

def farSingleSophieEndpointBinaryIndexList : List ℕ :=
  [2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251]

def nearSingleSophieEndpointBinaryIndexList : List ℕ :=
  farSingleSophieEndpointBinaryIndexList ++ [3373, 3389]

theorem far_single_sophie_endpoint_binary_index_list_eq :
    farSingleSophieEndpointBinaryIndexList.toFinset = farSingleSophieEndpointBinaryIndices := by
  calc
    _ = (farBinaryIndexList.filter (fun s => decide (s ≤ 3251))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq,
      far_binary_index_list_eq, farSingleSophieEndpointBinaryIndices]

theorem near_single_sophie_endpoint_binary_index_list_eq :
    nearSingleSophieEndpointBinaryIndexList.toFinset = nearSingleSophieEndpointBinaryIndices := by
  calc
    _ = (nearBinaryIndexList.filter (fun s => decide (s ≤ 3389))).toFinset := by decide +kernel
    _ = _ := by simp only [List.toFinset_filter, decide_eq_true_eq,
      near_binary_index_list_eq, nearSingleSophieEndpointBinaryIndices]

theorem far_single_sophie_endpoint_binary_index_list_nodup : farSingleSophieEndpointBinaryIndexList.Nodup := by
  decide +kernel

theorem near_single_sophie_endpoint_binary_index_list_nodup : nearSingleSophieEndpointBinaryIndexList.Nodup := by
  decide +kernel

theorem single_sophie_endpoint_catalog_counts :
    farSingleSophieEndpointBinaryIndices.card = 11 ∧ nearSingleSophieEndpointBinaryIndices.card = 13 :=
  ⟨(congrArg Finset.card far_single_sophie_endpoint_binary_index_list_eq.symm).trans
      (List.toFinset_card_of_nodup far_single_sophie_endpoint_binary_index_list_nodup),
    (congrArg Finset.card near_single_sophie_endpoint_binary_index_list_eq.symm).trans
      (List.toFinset_card_of_nodup near_single_sophie_endpoint_binary_index_list_nodup)⟩

#print axioms far_single_sophie_endpoint_binary_index_list_eq
#print axioms near_single_sophie_endpoint_binary_index_list_eq
#print axioms single_sophie_endpoint_catalog_counts

end OMA.Erdos1052Z11SingleSophieEndpointCatalogs
