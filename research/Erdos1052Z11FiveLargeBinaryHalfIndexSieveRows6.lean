import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_slice_35_checked : ∃ rows, binarySliceCheck 8905 rows = true := by
  refine ⟨[
    (8941, 1609381), (8951, 4120753969), (8963, 32804581),
    (8969, 14099269), (8971, 147590893), (8999, 71993),
    (9001, 108013), (9007, 7565881), (9011, 72089),
    (9013, 648937), (9029, 876535321)], ?_⟩
  decide +kernel

theorem binary_slice_36_checked : ∃ rows, binarySliceCheck 9033 rows = true := by
  refine ⟨[
    (9043, 108517), (9059, 108709), (9067, 36269),
    (9091, 155928833), (9103, 4316933897), (9109, 1348133),
    (9127, 12741293), (9133, 109597), (9137, 9283193),
    (9151, 146417), (9157, 36629)], ?_⟩
  decide +kernel

theorem binary_slice_37_checked : ∃ rows, binarySliceCheck 9161 rows = true := by
  refine ⟨[
    (9161, 6925717), (9173, 183461), (9181, 4406881),
    (9187, 36749), (9203, 52309853), (9209, 73673),
    (9221, 2641927153), (9227, 26428231757), (9239, 7439242801),
    (9241, 40586473), (9257, 122821877), (9281, 14032873),
    (9283, 482717)], ?_⟩
  decide +kernel

theorem binary_slice_38_checked : ∃ rows, binarySliceCheck 9289 rows = true := by
  refine ⟨[
    (9293, 334549), (9311, 74489), (9319, 37277),
    (9323, 13947209), (9337, 23441546897), (9341, 2428661),
    (9343, 5822968693), (9349, 37397), (9371, 43031633),
    (9377, 75017), (9391, 262949), (9397, 37589),
    (9413, 97443377)], ?_⟩
  decide +kernel

theorem binary_slice_39_checked : ∃ rows, binarySliceCheck 9417 rows = true := by
  refine ⟨[
    (9421, 23740921), (9431, 188621), (9433, 18790537),
    (9461, 1475917), (9463, 37853), (9467, 13594613),
    (9479, 40835533), (9491, 309178817), (9511, 380441),
    (9521, 875933)], ?_⟩
  decide +kernel

theorem binary_slice_40_checked : ∃ rows, binarySliceCheck 9545 rows = true := by
  refine ⟨[
    (9547, 38189), (9551, 114613), (9587, 76697),
    (9601, 23042401), (9613, 38453), (9619, 710459341),
    (9623, 57122129), (9629, 192581), (9631, 7278724561),
    (9643, 2121461), (9649, 810517)], ?_⟩
  decide +kernel

theorem binary_slice_41_checked : ∃ rows, binarySliceCheck 9673 rows = true := by
  refine ⟨[
    (9679, 66475373), (9689, 77513), (9719, 18193969),
    (9721, 155537), (9733, 38933), (9739, 3155437),
    (9743, 143455933), (9749, 116989)], ?_⟩
  decide +kernel


end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
