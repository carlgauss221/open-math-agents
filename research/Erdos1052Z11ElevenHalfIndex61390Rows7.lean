import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_144_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 37877 rows = true := by
  refine ⟨[
    (37879, 3181837), (37889, 3031121), (37897, 50024041),
    (37907, 303257), (37951, 1821649), (37963, 179944621),
    (37987, 911689), (37993, 67019653)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_145_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38005 rows = true := by
  refine ⟨[
    (38011, 132278281), (38039, 3425335873), (38053, 152213),
    (38069, 25886921), (38113, 445007389), (38119, 41168521)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_146_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38133 rows = true := by
  refine ⟨[
    (38149, 107899868621), (38177, 3970409), (38189, 142320168349),
    (38197, 37738637), (38219, 4127653), (38231, 305849)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_147_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38261 rows = true := by
  refine ⟨[
    (38261, 501831277), (38273, 34780971481), (38281, 7503077),
    (38317, 153269), (38327, 766541)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_148_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38389 rows = true := by
  refine ⟨[
    (38453, 6361356697), (38461, 26768857), (38501, 7532181637)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_149_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38517 rows = true := by
  refine ⟨[
    (38561, 462733), (38567, 7862114353), (38569, 154277),
    (38593, 154373), (38603, 62536861), (38629, 53771569),
    (38639, 1236449)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_150_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38645 rows = true := by
  refine ⟨[
    (38651, 8907354857), (38653, 154613), (38669, 355290773),
    (38693, 81255301), (38707, 1393453), (38711, 78246544301),
    (38713, 15271968797), (38729, 235627237), (38737, 50093448817),
    (38747, 2039642081), (38749, 929977), (38767, 155069)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_151_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38773 rows = true := by
  refine ⟨[
    (38783, 15076968817), (38803, 1396909), (38821, 1086989),
    (38833, 155333), (38851, 775776769), (38861, 1398997)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_152_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 38901 rows = true := by
  refine ⟨[
    (38903, 99747293), (38917, 44521049), (38921, 69548246269),
    (38923, 155693), (38933, 3270373), (38959, 5610097),
    (38993, 27781888613), (39023, 468277)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_153_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39029 rows = true := by
  refine ⟨[
    (39041, 2186297), (39043, 4372817), (39079, 4376849),
    (39089, 469069), (39097, 3440537), (39103, 469237),
    (39119, 49289941), (39139, 13776929)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_154_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39157 rows = true := by
  refine ⟨[
    (39157, 15773535997), (39199, 470389), (39209, 28269061657),
    (39227, 784541), (39233, 55396997), (39241, 82406101),
    (39251, 63429617)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_155_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39285 rows = true := by
  refine ⟨[
    (39293, 10373353), (39313, 157253), (39317, 46236793),
    (39343, 2045837), (39359, 103907761), (39373, 853764133),
    (39397, 281452169), (39409, 157637)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_156_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39413 rows = true := by
  refine ⟨[
    (39439, 4417169), (39443, 68648332693), (39451, 11183096069),
    (39461, 13732429), (39499, 3199103009), (39503, 3505496221)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_157_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39541 rows = true := by
  refine ⟨[
    (39581, 316649), (39607, 158429), (39619, 194925481),
    (39623, 792461), (39667, 3966701)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_158_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39669 rows = true := by
  refine ⟨[
    (39679, 952297), (39703, 952873), (39709, 17630797),
    (39727, 45288781), (39733, 953593), (39749, 76684247789),
    (39761, 4771321), (39769, 56949209), (39791, 135607729)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_159_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39797 rows = true := by
  refine ⟨[
    (39821, 318569), (39827, 102275737), (39847, 159389),
    (39863, 35980024897), (39869, 226136969), (39877, 1595081),
    (39883, 4785961), (39887, 319097), (39901, 1137816917)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_160_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 39925 rows = true := by
  refine ⟨[
    (39929, 319433), (39983, 519619069), (39989, 959737),
    (40009, 43209721), (40013, 3804275989), (40039, 490077361)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_161_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 40053 rows = true := by
  refine ⟨[
    (40087, 7215661), (40099, 160397), (40111, 292328969),
    (40127, 10593529), (40129, 481549), (40151, 53320529),
    (40163, 9113787961), (40169, 2731493), (40177, 160709)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_162_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 40181 rows = true := by
  refine ⟨[
    (40193, 9485549), (40237, 154671029), (40241, 609892597),
    (40283, 81671043257)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_163_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 40309 rows = true := by
  refine ⟨[
    (40387, 1938577), (40423, 85373377), (40429, 161717)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_164_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 40437 rows = true := by
  refine ⟨[
    (40459, 485509), (40471, 1133189), (40483, 3157674001),
    (40487, 5403395021), (40499, 809981), (40519, 44732977),
    (40529, 810581)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_165_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 40565 rows = true := by
  refine ⟨[
    (40577, 1855180441), (40583, 853703989), (40597, 162389),
    (40609, 21371379649), (40627, 37349213641), (40639, 162557)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_166_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 40693 rows = true := by
  refine ⟨[
    (40693, 3418213), (40697, 2279033), (40699, 99305561),
    (40739, 6182550641), (40751, 1304033), (40759, 161405641),
    (40771, 121497581), (40813, 2617419317)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_167_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) 40821 rows = true := by
  refine ⟨[
    (40829, 816581), (40841, 8981425993), (40867, 1471213),
    (40879, 163517), (40883, 39738277), (40903, 163613)], ?_⟩
  decide +kernel

theorem eleven_61390_block_6_checked {j : ℕ}
    (hLo : 144 ≤ j) (hHi : j < 168) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 6)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_144_checked, eleven_61390_slice_145_checked,
    eleven_61390_slice_146_checked, eleven_61390_slice_147_checked,
    eleven_61390_slice_148_checked, eleven_61390_slice_149_checked,
    eleven_61390_slice_150_checked, eleven_61390_slice_151_checked,
    eleven_61390_slice_152_checked, eleven_61390_slice_153_checked,
    eleven_61390_slice_154_checked, eleven_61390_slice_155_checked,
    eleven_61390_slice_156_checked, eleven_61390_slice_157_checked,
    eleven_61390_slice_158_checked, eleven_61390_slice_159_checked,
    eleven_61390_slice_160_checked, eleven_61390_slice_161_checked,
    eleven_61390_slice_162_checked, eleven_61390_slice_163_checked,
    eleven_61390_slice_164_checked, eleven_61390_slice_165_checked,
    eleven_61390_slice_166_checked, eleven_61390_slice_167_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
