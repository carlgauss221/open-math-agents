import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_48_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 25589 rows = true := by
  refine ⟨[
    (25601, 921637), (25609, 614617), (25621, 23064741589),
    (25633, 102533), (25639, 307669), (25657, 55842563129),
    (25679, 5854813), (25693, 94036381)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_49_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 25717 rows = true := by
  refine ⟨[
    (25717, 72521941), (25759, 176809777), (25763, 309157),
    (25771, 3300646597), (25819, 619657)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_50_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 25845 rows = true := by
  refine ⟨[
    (25847, 5893117), (25873, 9417773), (25903, 1036121),
    (25939, 9441797), (25943, 12452641), (25951, 726629)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_51_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 25973 rows = true := by
  refine ⟨[
    (25997, 1559821), (25999, 45342257), (26021, 312253),
    (26029, 59033773), (26041, 15416273), (26099, 626377)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_52_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26101 rows = true := by
  refine ⟨[
    (26107, 939853), (26111, 1775549), (26141, 13976860753),
    (26153, 5544437), (26171, 1465577), (26177, 523541),
    (26183, 8378561), (26203, 4506917), (26209, 2306393)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_53_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26229 rows = true := by
  refine ⟨[
    (26251, 247704437), (26261, 945397), (26263, 5015077429),
    (26293, 105173), (26309, 27045653), (26317, 105269),
    (26321, 22109641)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_54_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26357 rows = true := by
  refine ⟨[
    (26357, 155928013), (26371, 48323486209), (26387, 200646749),
    (26399, 211193), (26407, 31237474069), (26417, 4814868089),
    (26431, 100966421), (26459, 41308002473)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_55_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26485 rows = true := by
  refine ⟨[
    (26501, 1272049), (26513, 954469), (26539, 2229277),
    (26561, 4243172873), (26573, 22959073), (26591, 406842301)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_56_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26613 rows = true := by
  refine ⟨[
    (26633, 1491449), (26641, 5754457), (26647, 426353),
    (26681, 213449), (26687, 7579109), (26693, 42174941),
    (26713, 106853), (26717, 1282417), (26723, 2244733),
    (26729, 213833), (26731, 2566177), (26737, 106949)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_57_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26741 rows = true := by
  refine ⟨[
    (26777, 121996013), (26783, 321397), (26839, 107357),
    (26863, 3653369)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_58_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26869 rows = true := by
  refine ⟨[
    (26881, 89029873), (26891, 860513), (26893, 3334733),
    (26903, 1937017), (26927, 215417), (26951, 323413),
    (26953, 85494917), (26959, 22969069), (26987, 317906861),
    (26993, 12956641)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_59_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 26997 rows = true := by
  refine ⟨[
    (27011, 1249852993), (27031, 30490969), (27043, 1081721),
    (27061, 2706101), (27077, 216617), (27103, 108413),
    (27109, 325309)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_60_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 27125 rows = true := by
  refine ⟨[
    (27179, 21851917), (27197, 850069433), (27211, 11428621),
    (27239, 5403345953), (27241, 435857)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_61_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 27253 rows = true := by
  refine ⟨[
    (27259, 1635541), (27281, 278811821), (27283, 109133),
    (27329, 583419493), (27367, 109469)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_62_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 27381 rows = true := by
  refine ⟨[
    (27397, 109589), (27407, 364622729), (27409, 4508013049),
    (27457, 222841013), (27487, 6596881)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_63_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 27509 rows = true := by
  refine ⟨[
    (27527, 14864581), (27529, 1761857), (27539, 13439033),
    (27541, 16524601), (27611, 331333)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_64_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 27637 rows = true := by
  refine ⟨[
    (27647, 12275269), (27689, 216527981), (27691, 3101393),
    (27697, 1107881), (27701, 200444437), (27733, 24405041),
    (27737, 19526849), (27739, 33619669), (27763, 111053)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_65_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 27765 rows = true := by
  refine ⟨[
    (27767, 948187517), (27773, 888737), (27791, 2000953),
    (27793, 333517), (27809, 556181), (27817, 15732961397),
    (27823, 18697057), (27827, 102403361)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_66_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 27893 rows = true := by
  refine ⟨[
    (27917, 5695069), (27919, 335029), (27941, 3026569121),
    (27943, 111773), (27947, 20121841), (27961, 1118441),
    (27967, 111869), (27983, 3249721757), (28001, 13664489),
    (28019, 79686037)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_67_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 28021 rows = true := by
  refine ⟨[
    (28027, 6838589), (28051, 336613), (28057, 8170086173),
    (28081, 500852717), (28087, 112349), (28097, 5057461),
    (28099, 112397), (28109, 8095393), (28111, 2136437),
    (28123, 5399617)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_68_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 28149 rows = true := by
  refine ⟨[
    (28151, 1351249), (28163, 3514291793), (28201, 4512161),
    (28219, 112877)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_69_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 28277 rows = true := by
  refine ⟨[
    (28283, 959359361), (28297, 113189), (28349, 44564629),
    (28351, 9639341), (28387, 12944473)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_70_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 28405 rows = true := by
  refine ⟨[
    (28409, 909089), (28411, 7909963333), (28429, 113717),
    (28463, 341557), (28477, 191479349), (28493, 102916717),
    (28517, 3079837)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_71_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) 28533 rows = true := by
  refine ⟨[
    (28549, 114197), (28559, 17706581), (28573, 62746309),
    (28579, 64588541), (28591, 1486733), (28597, 72865157),
    (28619, 1946093), (28643, 10311481), (28649, 199626233)], ?_⟩
  decide +kernel

theorem eleven_61390_block_2_checked {j : ℕ}
    (hLo : 48 ≤ j) (hHi : j < 72) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 2)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_48_checked, eleven_61390_slice_49_checked,
    eleven_61390_slice_50_checked, eleven_61390_slice_51_checked,
    eleven_61390_slice_52_checked, eleven_61390_slice_53_checked,
    eleven_61390_slice_54_checked, eleven_61390_slice_55_checked,
    eleven_61390_slice_56_checked, eleven_61390_slice_57_checked,
    eleven_61390_slice_58_checked, eleven_61390_slice_59_checked,
    eleven_61390_slice_60_checked, eleven_61390_slice_61_checked,
    eleven_61390_slice_62_checked, eleven_61390_slice_63_checked,
    eleven_61390_slice_64_checked, eleven_61390_slice_65_checked,
    eleven_61390_slice_66_checked, eleven_61390_slice_67_checked,
    eleven_61390_slice_68_checked, eleven_61390_slice_69_checked,
    eleven_61390_slice_70_checked, eleven_61390_slice_71_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
