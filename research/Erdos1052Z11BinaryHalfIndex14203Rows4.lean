import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11BinaryHalfIndexSurvivors14203

namespace OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (binarySliceCheckFor)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_14203_slice_21_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12439 rows = true := by
  refine ⟨[
    (12451, 1344709), (12473, 55829149), (12479, 727775281),
    (12487, 4545269), (12491, 99929), (12497, 1108683853),
    (12503, 300073), (12517, 50069), (12527, 2806049),
    (12541, 144371993), (12547, 1195478161)], ?_⟩
  decide +kernel

theorem binary_14203_slice_22_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12567 rows = true := by
  refine ⟨[
    (12577, 3521561), (12583, 50333), (12589, 5337737),
    (12601, 151213), (12611, 971500997), (12613, 96615581),
    (12619, 151429), (12637, 50549), (12641, 404513),
    (12653, 5870993), (12659, 101273), (12671, 6234133),
    (12689, 5126357)], ?_⟩
  decide +kernel

theorem binary_14203_slice_23_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12695 rows = true := by
  refine ⟨[
    (12697, 50789), (12703, 201266333), (12721, 588676997),
    (12739, 50957), (12781, 528571037), (12791, 276234437),
    (12799, 51197), (12809, 409889)], ?_⟩
  decide +kernel

theorem binary_14203_slice_24_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12823 rows = true := by
  refine ⟨[
    (12829, 874424641), (12841, 513641), (12853, 51413),
    (12889, 26963789), (12893, 257861), (12899, 309577),
    (12907, 8363737), (12917, 18548813), (12919, 399558833),
    (12923, 2326141), (12941, 670343801)], ?_⟩
  decide +kernel

theorem binary_14203_slice_25_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 12951 rows = true := by
  refine ⟨[
    (12959, 51421313), (12967, 51869), (12973, 51893),
    (12983, 4468540873), (13001, 37598893), (13007, 479750189),
    (13037, 625777), (13043, 8869241), (13063, 52253)], ?_⟩
  decide +kernel

theorem binary_14203_slice_26_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13079 rows = true := by
  refine ⟨[
    (13093, 314233), (13099, 157189), (13103, 4664669),
    (13147, 315529), (13151, 3945301), (13171, 1580521),
    (13177, 52709), (13183, 52733), (13187, 181294877)], ?_⟩
  decide +kernel

theorem binary_14203_slice_27_checked :
    ∃ rows, binarySliceCheckFor 14203 additionalBinarySurvivors14203 13207 rows = true := by
  refine ⟨[
    (13217, 317209), (13219, 6239369), (13241, 700713721),
    (13249, 529961), (13267, 53069), (13291, 635469293),
    (13297, 53189), (13313, 266261), (13327, 53309),
    (13331, 144881309)], ?_⟩
  decide +kernel

end OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve
