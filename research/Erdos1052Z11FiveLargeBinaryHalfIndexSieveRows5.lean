import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_slice_28_checked : ∃ rows, binarySliceCheck 8009 rows = true := by
  refine ⟨[
    (8009, 544613), (8011, 2050817), (8017, 32069),
    (8039, 96469), (8053, 32213), (8059, 32237),
    (8069, 64553), (8081, 40695917), (8093, 291349),
    (8101, 97213), (8111, 162221), (8117, 64937),
    (8123, 736528657)], ?_⟩
  decide +kernel

theorem binary_slice_29_checked : ∃ rows, binarySliceCheck 8137 rows = true := by
  refine ⟨[
    (8147, 684349), (8161, 326441), (8167, 294013),
    (8179, 32717), (8209, 525377), (8219, 4635517),
    (8221, 2701979629), (8233, 32933), (8237, 197689),
    (8243, 14804429), (8263, 33053)], ?_⟩
  decide +kernel

theorem binary_slice_30_checked : ∃ rows, binarySliceCheck 8265 rows = true := by
  refine ⟨[
    (8269, 7045189), (8273, 860393), (8287, 33149),
    (8291, 217986973), (8293, 132689), (8297, 165941),
    (8311, 299197), (8317, 499021), (8329, 33317),
    (8353, 33413), (8363, 290798237), (8369, 167381),
    (8387, 301933), (8389, 100669)], ?_⟩
  decide +kernel

theorem binary_slice_31_checked : ∃ rows, binarySliceCheck 8393 rows = true := by
  refine ⟨[
    (8419, 4377881), (8423, 49628317), (8429, 674321),
    (8443, 33773), (8447, 67577), (8461, 101533),
    (8467, 541889), (8501, 102013), (8513, 1021561)], ?_⟩
  decide +kernel

theorem binary_slice_32_checked : ∃ rows, binarySliceCheck 8521 rows = true := by
  refine ⟨[
    (8521, 2385881), (8537, 8502853), (8539, 34157),
    (8563, 34253), (8573, 12550873), (8597, 68777),
    (8599, 412855189), (8609, 516541), (8623, 2690377),
    (8627, 172541), (8629, 168714209), (8641, 449333),
    (8647, 34589)], ?_⟩
  decide +kernel

theorem binary_slice_33_checked : ∃ rows, binarySliceCheck 8649 rows = true := by
  refine ⟨[
    (8663, 1225849153), (8669, 797549), (8681, 694481),
    (8689, 34757), (8693, 278177), (8699, 69593),
    (8713, 139409), (8719, 34877), (8731, 139697),
    (8737, 34949), (8741, 174821), (8747, 209929),
    (8753, 105037), (8761, 1365559549)], ?_⟩
  decide +kernel

theorem binary_slice_34_checked : ∃ rows, binarySliceCheck 8777 rows = true := by
  refine ⟨[
    (8779, 35117), (8783, 1536673681), (8807, 70457),
    (8819, 15203957), (8837, 2797440721), (8839, 7155877621),
    (8849, 70793), (8861, 337781321), (8863, 319069),
    (8867, 60827621), (8887, 142193), (8893, 35573)], ?_⟩
  decide +kernel


end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
