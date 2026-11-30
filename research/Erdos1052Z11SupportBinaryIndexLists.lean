import Erdos1052Z11RefinedHalfIndexCatalogs

namespace OMA.Erdos1052Z11SupportIndexLists

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs (farBinaryHalfIndices7571 nearBinaryHalfIndices7851)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def farBinaryIndexList : List ℕ := [
  2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251, 3373, 3389,
  3533, 3613, 3677, 3733, 3761, 3823, 3917, 3989, 4019, 4021, 4093, 4153, 4243,
  4339, 4463, 4561, 4861, 4871, 4903, 4957, 4967, 5021, 5023, 5081, 5101, 5147,
  5227, 5279, 5323, 5381, 5399, 5419, 5471, 5479, 5813, 5827, 5939, 6067, 6163,
  6199, 6287, 6299, 6301, 6311, 6323, 6421, 6529, 6553, 6563, 6569, 6619, 6691,
  6719, 6733, 6781, 6961, 7039, 7103, 7151, 7211, 7219, 7229, 7243, 7321, 7349,
  7433, 7517, 7529, 7561]

def nearBinaryIndexList : List ℕ := [
  2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251, 3373, 3389,
  3533, 3613, 3677, 3733, 3761, 3823, 3917, 3989, 4019, 4021, 4093, 4153, 4243,
  4339, 4463, 4561, 4861, 4871, 4903, 4957, 4967, 5021, 5023, 5081, 5101, 5147,
  5227, 5279, 5323, 5381, 5399, 5419, 5471, 5479, 5813, 5827, 5939, 6067, 6163,
  6199, 6287, 6299, 6301, 6311, 6323, 6421, 6529, 6553, 6563, 6569, 6619, 6691,
  6719, 6733, 6781, 6961, 7039, 7103, 7151, 7211, 7219, 7229, 7243, 7321, 7349,
  7433, 7517, 7529, 7561, 7591, 7607, 7691, 7699, 7817]

theorem far_binary_index_list_nodup : farBinaryIndexList.Nodup :=
  (List.isChain_iff_pairwise.mp (by decide +kernel : farBinaryIndexList.IsChain (· < ·))).imp Nat.ne_of_lt

theorem near_binary_index_list_nodup : nearBinaryIndexList.Nodup :=
  (List.isChain_iff_pairwise.mp (by decide +kernel : nearBinaryIndexList.IsChain (· < ·))).imp Nat.ne_of_lt

theorem far_binary_index_list_eq : farBinaryIndexList.toFinset = farBinaryHalfIndices7571 := by
  decide +kernel

theorem near_binary_index_list_eq : nearBinaryIndexList.toFinset = nearBinaryHalfIndices7851 := by
  decide +kernel

#print axioms far_binary_index_list_eq
#print axioms near_binary_index_list_eq

end OMA.Erdos1052Z11SupportIndexLists
