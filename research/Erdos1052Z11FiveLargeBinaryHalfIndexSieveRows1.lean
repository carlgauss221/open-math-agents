import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_slice_0_checked : ∃ rows, binarySliceCheck 4425 rows = true := by
  refine ⟨[
    (4441, 6021997), (4447, 17789), (4451, 776503657),
    (4457, 27045077), (4481, 268861), (4483, 233117),
    (4493, 431329), (4507, 5534597), (4513, 17438233),
    (4517, 1961570489), (4519, 18077), (4523, 54277),
    (4547, 6411470069), (4549, 17795689)], ?_⟩
  decide +kernel

theorem binary_slice_1_checked : ∃ rows, binarySliceCheck 4553 rows = true := by
  refine ⟨[
    (4567, 18269), (4583, 384973), (4591, 771289),
    (4597, 142543777), (4603, 18413), (4621, 166357),
    (4637, 37097), (4639, 4008097), (4643, 724309),
    (4649, 6638773), (4651, 86396977), (4657, 13795039913),
    (4663, 10585774733), (4673, 672913), (4679, 56149)], ?_⟩
  decide +kernel

theorem binary_slice_2_checked : ∃ rows, binarySliceCheck 4681 rows = true := by
  refine ⟨[
    (4691, 37529), (4703, 150497), (4721, 226609),
    (4723, 5459789), (4729, 18917), (4733, 1350817133),
    (4751, 14804117), (4759, 19037), (4783, 12531461),
    (4787, 325517), (4789, 19157), (4793, 745215641),
    (4799, 38393), (4801, 518509)], ?_⟩
  decide +kernel

theorem binary_slice_3_checked : ∃ rows, binarySliceCheck 4809 rows = true := by
  refine ⟨[
    (4813, 726763001), (4817, 1483637), (4831, 57973),
    (4877, 3511441), (4889, 1799153), (4909, 137453),
    (4919, 31737389), (4931, 98621), (4933, 78929)], ?_⟩
  decide +kernel

theorem binary_slice_4_checked : ∃ rows, binarySliceCheck 4937 rows = true := by
  refine ⟨[
    (4937, 631937), (4943, 1641077), (4951, 2574521),
    (4969, 496901), (4973, 13486777), (4987, 19949),
    (4993, 19973), (4999, 19997), (5003, 19991989),
    (5009, 400721), (5011, 60133), (5039, 524057),
    (5051, 181837), (5059, 202361)], ?_⟩
  decide +kernel

theorem binary_slice_5_checked : ∃ rows, binarySliceCheck 5065 rows = true := by
  refine ⟨[
    (5077, 472485929), (5087, 19757909), (5099, 54804053),
    (5107, 7680929), (5113, 61357), (5119, 20477),
    (5153, 61837), (5167, 3038197), (5171, 103421),
    (5179, 20717), (5189, 41513)], ?_⟩
  decide +kernel

theorem binary_slice_6_checked : ∃ rows, binarySliceCheck 5193 rows = true := by
  refine ⟨[
    (5197, 20789), (5209, 125017), (5231, 62773),
    (5233, 313981), (5237, 41897), (5261, 2609287649),
    (5273, 4176217), (5281, 211241), (5297, 2966321),
    (5303, 279913553), (5309, 63709)], ?_⟩
  decide +kernel


end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
