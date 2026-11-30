import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_312_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 59381 rows = true := by
  refine ⟨[
    (59387, 48934889), (59393, 3326009), (59399, 36114593),
    (59447, 3329033), (59453, 54999494677), (59473, 52222051841)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_313_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 59509 rows = true := by
  refine ⟨[
    (59509, 238037), (59513, 14345013521), (59539, 238157),
    (59557, 238229), (59561, 58369781), (59567, 1177282189),
    (59581, 58690621537), (59621, 715453), (59627, 166112951237),
    (59629, 715549)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_314_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 59637 rows = true := by
  refine ⟨[
    (59651, 9305557), (59659, 65147629), (59671, 11456833),
    (59693, 7655030321), (59699, 64600287901), (59707, 238829),
    (59723, 68084221), (59743, 34411969), (59747, 477977)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_315_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 59765 rows = true := by
  refine ⟨[
    (59779, 8869529789), (59797, 1435129), (59833, 239333),
    (59863, 718357), (59879, 83861018533), (59887, 16768361)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_316_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 59893 rows = true := by
  refine ⟨[
    (59921, 4314313), (59971, 1679189), (59981, 719773)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_317_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60021 rows = true := by
  refine ⟨[
    (60037, 726207553), (60041, 480329), (60077, 491670169),
    (60083, 54074701), (60089, 65405194009), (60103, 2005036081),
    (60133, 721597), (60139, 324028933)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_318_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60149 rows = true := by
  refine ⟨[
    (60169, 240677), (60217, 240869), (60251, 4338073),
    (60257, 5784673), (60259, 723109)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_319_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60277 rows = true := by
  refine ⟨[
    (60289, 3135029), (60317, 10615793), (60331, 723973),
    (60337, 17694911317), (60343, 72652973), (60373, 148759073),
    (60383, 46601425613), (60397, 241589)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_320_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60405 rows = true := by
  refine ⟨[
    (60427, 217778909), (60443, 78547854449), (60493, 241973),
    (60509, 726109), (60527, 1210541)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_321_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60533 rows = true := by
  refine ⟨[
    (60611, 69096541), (60623, 166757141053), (60659, 6551173)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_322_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60661 rows = true := by
  refine ⟨[
    (60689, 1213781), (60703, 242813), (60719, 485753),
    (60727, 241902360881), (60761, 4374793), (60779, 9238409)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_323_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60789 rows = true := by
  refine ⟨[
    (60793, 3890753), (60811, 1702709), (60859, 243437),
    (60887, 1461289), (60913, 33136673)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_324_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 60917 rows = true := by
  refine ⟨[
    (60919, 5117197), (60937, 116372607641), (60961, 332115529),
    (61001, 87522282769), (61007, 488057), (61027, 244109),
    (61031, 488249)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_325_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 61045 rows = true := by
  refine ⟨[
    (61051, 75703241), (61091, 2348093677), (61099, 53767121),
    (61121, 237638449), (61151, 33510749), (61153, 101269369)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_326_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 61173 rows = true := by
  refine ⟨[
    (61211, 11167824529), (61231, 13960669), (61253, 207280153),
    (61261, 94832029), (61283, 3431849)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_327_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) 61301 rows = true := by
  refine ⟨[
    (61331, 16927357), (61339, 29143876393), (61343, 13972217797),
    (61357, 11044261), (61363, 736357), (61379, 26515729),
    (61381, 220971601)], ?_⟩
  decide +kernel

theorem eleven_61390_block_13_checked {j : ℕ}
    (hLo : 312 ≤ j) (hHi : j < 328) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 13)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_312_checked, eleven_61390_slice_313_checked,
    eleven_61390_slice_314_checked, eleven_61390_slice_315_checked,
    eleven_61390_slice_316_checked, eleven_61390_slice_317_checked,
    eleven_61390_slice_318_checked, eleven_61390_slice_319_checked,
    eleven_61390_slice_320_checked, eleven_61390_slice_321_checked,
    eleven_61390_slice_322_checked, eleven_61390_slice_323_checked,
    eleven_61390_slice_324_checked, eleven_61390_slice_325_checked,
    eleven_61390_slice_326_checked, eleven_61390_slice_327_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
