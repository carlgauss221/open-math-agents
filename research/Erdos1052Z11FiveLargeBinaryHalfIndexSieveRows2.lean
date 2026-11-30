import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_slice_7_checked : ∃ rows, binarySliceCheck 5321 rows = true := by
  refine ⟨[
    (5333, 21116824117), (5347, 149717), (5351, 107021),
    (5387, 107741), (5393, 605526041), (5407, 10186789),
    (5413, 49063433), (5417, 585037), (5431, 1194821),
    (5437, 508402997), (5441, 12144313), (5443, 21773)], ?_⟩
  decide +kernel

theorem binary_slice_8_checked : ∃ rows, binarySliceCheck 5449 rows = true := by
  refine ⟨[
    (5449, 610289), (5477, 328621), (5483, 109661),
    (5501, 4488817), (5503, 22013), (5507, 132169),
    (5519, 116804117), (5521, 530017), (5527, 22109),
    (5531, 44249), (5557, 22229), (5563, 89009),
    (5569, 22277), (5573, 66877)], ?_⟩
  decide +kernel

theorem binary_slice_9_checked : ∃ rows, binarySliceCheck 5577 rows = true := by
  refine ⟨[
    (5581, 491129), (5591, 44729), (5623, 5007596389),
    (5639, 338341), (5641, 77800673), (5647, 45943993),
    (5651, 3232373), (5653, 22613), (5657, 203653),
    (5659, 22637), (5669, 385493), (5683, 12752653),
    (5689, 240803993), (5693, 318809), (5701, 159629)], ?_⟩
  decide +kernel

theorem binary_slice_10_checked : ∃ rows, binarySliceCheck 5705 rows = true := by
  refine ⟨[
    (5711, 411193), (5717, 137209), (5737, 481909),
    (5741, 126761281), (5743, 22973), (5749, 229961),
    (5779, 23117), (5783, 31135673), (5791, 92657),
    (5801, 2529421633), (5807, 46457), (5821, 791657)], ?_⟩
  decide +kernel

theorem binary_slice_11_checked : ∃ rows, binarySliceCheck 5833 rows = true := by
  refine ⟨[
    (5839, 23357), (5843, 20871197), (5849, 608297),
    (5851, 351061), (5857, 163997), (5861, 8768057),
    (5867, 46748257), (5869, 70429), (5879, 1128769),
    (5881, 1152677), (5897, 141529), (5903, 380247649),
    (5923, 379073), (5927, 47417), (5953, 23813)], ?_⟩
  decide +kernel

theorem binary_slice_12_checked : ∃ rows, binarySliceCheck 5961 rows = true := by
  refine ⟨[
    (5981, 6253829297), (5987, 184327757), (6007, 24029),
    (6011, 2879870101), (6029, 265277), (6037, 362221),
    (6043, 41189089), (6047, 1015897), (6053, 5423489),
    (6073, 97169), (6079, 24317)], ?_⟩
  decide +kernel

theorem binary_slice_13_checked : ∃ rows, binarySliceCheck 6089 rows = true := by
  refine ⟨[
    (6089, 7501649), (6091, 7163017), (6101, 48809),
    (6113, 1956161), (6121, 220357), (6131, 1152629),
    (6133, 24533), (6143, 6241289), (6151, 738121),
    (6173, 74077), (6197, 347033), (6203, 39078901),
    (6211, 342201257)], ?_⟩
  decide +kernel


end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
