import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11BinaryHalfIndexSurvivors14203

namespace OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySliceCheckFor)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_14203_slice_28_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13335 rows = true := by
  refine ⟨[
    (13339, 23048244677), (13367, 267341), (13381, 374669),
    (13397, 7716673), (13399, 53597), (13411, 22101329),
    (13417, 214673), (13421, 161053), (13441, 19607354453),
    (13451, 76509289)], ?_⟩
  decide +kernel

theorem binary_14203_slice_29_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13463 rows = true := by
  refine ⟨[
    (13463, 334367069), (13477, 646897), (13487, 122138273),
    (13499, 269981), (13513, 2918809), (13523, 432737),
    (13537, 5767790813), (13553, 758969), (13567, 54269),
    (13577, 651697)], ?_⟩
  decide +kernel

theorem binary_14203_slice_30_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13591 rows = true := by
  refine ⟨[
    (13591, 652369), (13597, 24691825673), (13613, 482063557),
    (13627, 190559969), (13649, 4367681), (13679, 437729),
    (13681, 46772985869), (13691, 2135797), (13693, 54773),
    (13697, 493093), (13709, 109673), (13711, 219377)], ?_⟩
  decide +kernel

theorem binary_14203_slice_31_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13719 rows = true := by
  refine ⟨[
    (13721, 8347856401), (13729, 54917), (13751, 119083661),
    (13759, 3687413), (13781, 29524965641), (13789, 165469),
    (13799, 142184897), (13807, 55229)], ?_⟩
  decide +kernel

theorem binary_14203_slice_32_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13847 rows = true := by
  refine ⟨[
    (13859, 443489), (13877, 1332193), (13879, 4552313),
    (13883, 7441289), (13901, 1612517), (13913, 29326433573),
    (13921, 17540461), (13931, 167173), (13933, 55733),
    (13963, 558521), (13967, 14525681)], ?_⟩
  decide +kernel

theorem binary_14203_slice_33_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13975 rows = true := by
  refine ⟨[
    (13997, 111977), (13999, 55997), (14009, 26729173),
    (14011, 64394557), (14033, 10945741), (14051, 6013829),
    (14071, 45758893), (14081, 22090723393), (14083, 56333)], ?_⟩
  decide +kernel

theorem binary_14203_slice_34_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 14103 rows = true := by
  refine ⟨[
    (14107, 251612453), (14143, 339433), (14149, 56597),
    (14153, 169837), (14159, 2548621), (14173, 542769209),
    (14177, 113417), (14197, 227153)], ?_⟩
  decide +kernel

end OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
