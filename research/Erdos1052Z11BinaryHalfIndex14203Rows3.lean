import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11BinaryHalfIndexSurvivors14203

namespace OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySliceCheckFor)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_14203_slice_14_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11543 rows = true := by
  refine ⟨[
    (11579, 277897), (11587, 46349), (11593, 1993997),
    (11617, 312264961), (11621, 14177621), (11633, 229635421),
    (11657, 1398841)], ?_⟩
  decide +kernel

theorem binary_14203_slice_15_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11671 rows = true := by
  refine ⟨[
    (11677, 280249), (11681, 934481), (11689, 46757),
    (11699, 3743681), (11719, 46877), (11731, 140773),
    (11743, 4819796921), (11777, 14132401), (11779, 282697),
    (11783, 235661)], ?_⟩
  decide +kernel

theorem binary_14203_slice_16_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11799 rows = true := by
  refine ⟨[
    (11801, 708061), (11807, 4061609), (11813, 1417561),
    (11821, 6099637), (11827, 47309), (11831, 94649),
    (11833, 709981), (11839, 5114449), (11863, 142357),
    (11867, 1851253), (11887, 760769), (11897, 95177),
    (11903, 6338490337), (11909, 415243013), (11923, 2146141)], ?_⟩
  decide +kernel

theorem binary_14203_slice_17_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 11927 rows = true := by
  refine ⟨[
    (11927, 286249), (11933, 3102581), (11941, 37160393),
    (11953, 51111029), (11959, 47837), (11981, 91438993),
    (11987, 287689), (12007, 48029), (12011, 1681541),
    (12041, 96329), (12049, 48197)], ?_⟩
  decide +kernel

theorem binary_14203_slice_18_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12055 rows = true := by
  refine ⟨[
    (12071, 241421), (12073, 1181029153), (12097, 1306477),
    (12101, 1887757), (12107, 581137), (12109, 48437),
    (12113, 1114397), (12119, 96953), (12143, 437149),
    (12157, 796964293), (12163, 194609)], ?_⟩
  decide +kernel

theorem binary_14203_slice_19_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12183 rows = true := by
  refine ⟨[
    (12197, 731821), (12211, 23298589), (12227, 66319249),
    (12239, 670697201), (12241, 66688969), (12251, 980081),
    (12263, 245261), (12269, 147229), (12277, 49109),
    (12281, 1326349), (12289, 49157)], ?_⟩
  decide +kernel

theorem binary_14203_slice_20_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12311 rows = true := by
  refine ⟨[
    (12323, 23610869), (12329, 147949), (12343, 444349),
    (12347, 1580417), (12377, 10099633), (12379, 148549),
    (12391, 148693), (12401, 396833), (12413, 148957),
    (12421, 263275517), (12433, 149197)], ?_⟩
  decide +kernel

end OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
