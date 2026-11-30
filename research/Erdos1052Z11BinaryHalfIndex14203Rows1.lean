import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11BinaryHalfIndexSurvivors14203

namespace OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySliceCheckFor)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_14203_slice_0_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 9751 rows = true := by
  refine ⟨[
    (9767, 78137), (9781, 4538540497), (9787, 352333),
    (9791, 2114857), (9803, 2705629), (9811, 274709),
    (9829, 39317), (9833, 850869157), (9839, 78713),
    (9857, 78857), (9871, 118453)], ?_⟩
  decide +kernel

theorem binary_14203_slice_1_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 9879 rows = true := by
  refine ⟨[
    (9883, 4071797), (9923, 7055848381), (9929, 79433),
    (9931, 2740957), (9941, 119293), (9949, 119389),
    (9967, 39869)], ?_⟩
  decide +kernel

theorem binary_14203_slice_2_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10007 rows = true := by
  refine ⟨[
    (10007, 4082857), (10009, 40037), (10039, 1006751077),
    (10061, 80489), (10067, 80537), (10069, 40277),
    (10079, 1048217), (10091, 363277), (10093, 5490593),
    (10099, 1817821), (10111, 121333), (10133, 23832817)], ?_⟩
  decide +kernel

theorem binary_14203_slice_3_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10135 rows = true := by
  refine ⟨[
    (10139, 9125101), (10141, 283949), (10159, 40637),
    (10163, 1422821), (10169, 81353), (10177, 40709),
    (10181, 8633489), (10211, 3022457), (10223, 204461),
    (10243, 40973), (10247, 819761), (10253, 2419709),
    (10259, 246217)], ?_⟩
  decide +kernel

theorem binary_14203_slice_4_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10263 rows = true := by
  refine ⟨[
    (10267, 15154093), (10271, 26499181), (10273, 1602589),
    (10289, 3786353), (10303, 41213), (10313, 330017),
    (10321, 123853), (10331, 195131929), (10333, 41333),
    (10337, 2232793), (10343, 455093), (10357, 165713),
    (10369, 1012470637)], ?_⟩
  decide +kernel

theorem binary_14203_slice_5_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10391 rows = true := by
  refine ⟨[
    (10391, 207821), (10399, 41597), (10427, 75700021),
    (10429, 1501777), (10433, 333857), (10453, 41813),
    (10457, 5395813), (10459, 669377), (10463, 15945613),
    (10499, 271504141), (10501, 126013)], ?_⟩
  decide +kernel

theorem binary_14203_slice_6_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10519 rows = true := by
  refine ⟨[
    (10531, 96042721), (10567, 253609), (10589, 84713),
    (10601, 84809), (10607, 1021284389), (10613, 83757797),
    (10627, 42509), (10631, 85049), (10639, 42557)], ?_⟩
  decide +kernel

end OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
