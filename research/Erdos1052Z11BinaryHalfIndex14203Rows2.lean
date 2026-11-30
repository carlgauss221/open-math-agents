import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11BinaryHalfIndexSurvivors14203

namespace OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySliceCheckFor)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_14203_slice_7_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10647 rows = true := by
  refine ⟨[
    (10657, 3623381), (10663, 35230553), (10687, 512977),
    (10691, 15848680513), (10709, 128509), (10711, 19151269),
    (10723, 5572056829), (10729, 26164468973), (10733, 9359177),
    (10739, 1159813), (10753, 43013), (10771, 1077101)], ?_⟩
  decide +kernel

theorem binary_14203_slice_8_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10775 rows = true := by
  refine ⟨[
    (10781, 86249), (10789, 160022449), (10799, 129589),
    (10831, 126376109), (10837, 12527573), (10847, 2603281),
    (10853, 2865193), (10859, 347489), (10861, 14878831453),
    (10867, 2347273), (10883, 217661)], ?_⟩
  decide +kernel

theorem binary_14203_slice_9_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 10903 rows = true := by
  refine ⟨[
    (10903, 43613), (10937, 17717941), (10939, 65021417),
    (10957, 964217), (10973, 4608661), (10987, 10547521),
    (10993, 43973), (11003, 4181141)], ?_⟩
  decide +kernel

theorem binary_14203_slice_10_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11031 rows = true := by
  refine ⟨[
    (11047, 44189), (11057, 1005833177), (11059, 54852641),
    (11069, 1682489), (11071, 841397), (11083, 25180577),
    (11087, 1153049), (11093, 887441), (11113, 44453),
    (11117, 88937), (11131, 20570089), (11149, 3176840657)], ?_⟩
  decide +kernel

theorem binary_14203_slice_11_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11159 rows = true := by
  refine ⟨[
    (11159, 2901341), (11161, 12902117), (11171, 286871281),
    (11173, 715073), (11177, 89417), (11197, 44789),
    (11213, 672781), (11243, 629609), (11251, 4230377),
    (11257, 14501312429), (11261, 90089), (11273, 270553),
    (11279, 135349)], ?_⟩
  decide +kernel

theorem binary_14203_slice_12_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11287 rows = true := by
  refine ⟨[
    (11287, 316037), (11299, 45197), (11311, 468863573),
    (11317, 481198841), (11329, 45317), (11351, 817273),
    (11353, 45413), (11369, 4638553), (11383, 45533),
    (11393, 17727509), (11399, 91193), (11411, 3788453)], ?_⟩
  decide +kernel

theorem binary_14203_slice_13_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11415 rows = true := by
  refine ⟨[
    (11437, 274489), (11443, 6821172301), (11447, 91577),
    (11467, 45869), (11471, 550609), (11483, 60079057),
    (11489, 137869), (11491, 87193709), (11497, 45989),
    (11503, 62162213), (11519, 92153), (11527, 271115041)], ?_⟩
  decide +kernel

end OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
