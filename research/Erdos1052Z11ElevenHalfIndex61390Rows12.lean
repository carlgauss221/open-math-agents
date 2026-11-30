import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_264_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 53237 rows = true := by
  refine ⟨[
    (53239, 511094401), (53269, 5326901), (53281, 93932058637),
    (53299, 22598777), (53309, 5544137), (53323, 4479133),
    (53359, 2561233)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_265_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 53365 rows = true := by
  refine ⟨[
    (53377, 854033), (53381, 2562289), (53437, 1496237),
    (53441, 427529), (53479, 889034897)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_266_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 53493 rows = true := by
  refine ⟨[
    (53503, 10552717709), (53527, 310884817), (53549, 1784466877),
    (53551, 15222835669), (53597, 24440233), (53609, 428873),
    (53617, 214469)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_267_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 53621 rows = true := by
  refine ⟨[
    (53623, 875770837), (53629, 214517), (53633, 69293837),
    (53653, 676027801), (53657, 1639972549), (53681, 2974571573),
    (53693, 1932949), (53699, 1054863157), (53719, 99917341),
    (53731, 859697)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_268_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 53749 rows = true := by
  refine ⟨[
    (53783, 1249486657), (53791, 6024593), (53849, 72564112253)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_269_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 53877 rows = true := by
  refine ⟨[
    (53881, 26724977), (53897, 51094357), (53917, 19625789),
    (53951, 523108897), (53993, 647917)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_270_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54005 rows = true := by
  refine ⟨[
    (54037, 216149), (54059, 648709), (54083, 648997),
    (54091, 75294673), (54101, 3678869)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_271_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54133 rows = true := by
  refine ⟨[
    (54133, 1948789), (54151, 2166041), (54163, 216653),
    (54167, 1023106297), (54181, 1950517), (54251, 434009)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_272_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54261 rows = true := by
  refine ⟨[
    (54277, 96540111713), (54287, 364157197), (54293, 323151937),
    (54311, 123611837), (54319, 784366361), (54323, 27822067681),
    (54331, 50419169), (54347, 67172893), (54371, 652453),
    (54377, 6651177133)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_273_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54389 rows = true := by
  refine ⟨[
    (54403, 898302337), (54409, 16322701), (54421, 228132833),
    (54449, 435593), (54469, 26052522701), (54493, 258950737),
    (54497, 1961893), (54503, 262704461)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_274_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54517 rows = true := by
  refine ⟨[
    (54539, 2617873), (54547, 3687159013), (54601, 7835680309),
    (54617, 1310809), (54623, 1092461), (54629, 437033),
    (54631, 20322733)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_275_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54645 rows = true := by
  refine ⟨[
    (54679, 2187161), (54709, 587136989)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_276_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54773 rows = true := by
  refine ⟨[
    (54773, 1971829), (54787, 523544573), (54851, 13603049),
    (54869, 2633713), (54877, 673889561)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_277_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 54901 rows = true := by
  refine ⟨[
    (54919, 219677), (54941, 49886429), (54949, 219797),
    (55001, 440009), (55009, 6601081)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_278_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55029 rows = true := by
  refine ⟨[
    (55057, 22022801), (55061, 660733), (55073, 1321753),
    (55079, 37013089), (55103, 1320267881), (55117, 220469),
    (55127, 57332081), (55147, 220589)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_279_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55157 rows = true := by
  refine ⟨[
    (55217, 116284793321), (55219, 220877), (55249, 6187889),
    (55259, 20335313)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_280_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55285 rows = true := by
  refine ⟨[
    (55333, 4226555873), (55337, 960871669), (55339, 3320341),
    (55411, 18839741)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_281_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55413 rows = true := by
  refine ⟨[
    (55441, 665293), (55487, 5770649), (55501, 666013),
    (55511, 1762585273), (55529, 21316472521)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_282_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55541 rows = true := by
  refine ⟨[
    (55541, 41423588621), (55579, 222317), (55589, 444713),
    (55609, 222437), (55619, 444953), (55631, 527159357),
    (55633, 9568877), (55663, 86388977), (55667, 1336009)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_283_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55669 rows = true := by
  refine ⟨[
    (55673, 1113461), (55691, 3786989), (55697, 1336729),
    (55717, 1560077), (55721, 445769), (55733, 1337593)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_284_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55797 rows = true := by
  refine ⟨[
    (55807, 223229), (55813, 223253), (55819, 223277),
    (55823, 66300083933), (55843, 893489), (55849, 149005133),
    (55889, 5856049421), (55897, 409166041)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_285_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 55925 rows = true := by
  refine ⟨[
    (55931, 2560297457), (55933, 1674186557), (55987, 15892469821),
    (55997, 4578090733), (56003, 9184493), (56009, 38717453449),
    (56041, 1201967369)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_286_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 56053 rows = true := by
  refine ⟨[
    (56081, 219164549), (56087, 57208741), (56093, 13462321),
    (56099, 448793), (56101, 4940254061), (56113, 340044781),
    (56123, 3367381), (56167, 1625697649)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_287_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) 56181 rows = true := by
  refine ⟨[
    (56207, 8093809), (56239, 1349737), (56263, 141945022493),
    (56269, 225077), (56299, 70936741)], ?_⟩
  decide +kernel

theorem eleven_61390_block_11_checked {j : ℕ}
    (hLo : 264 ≤ j) (hHi : j < 288) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 11)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_264_checked, eleven_61390_slice_265_checked,
    eleven_61390_slice_266_checked, eleven_61390_slice_267_checked,
    eleven_61390_slice_268_checked, eleven_61390_slice_269_checked,
    eleven_61390_slice_270_checked, eleven_61390_slice_271_checked,
    eleven_61390_slice_272_checked, eleven_61390_slice_273_checked,
    eleven_61390_slice_274_checked, eleven_61390_slice_275_checked,
    eleven_61390_slice_276_checked, eleven_61390_slice_277_checked,
    eleven_61390_slice_278_checked, eleven_61390_slice_279_checked,
    eleven_61390_slice_280_checked, eleven_61390_slice_281_checked,
    eleven_61390_slice_282_checked, eleven_61390_slice_283_checked,
    eleven_61390_slice_284_checked, eleven_61390_slice_285_checked,
    eleven_61390_slice_286_checked, eleven_61390_slice_287_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
