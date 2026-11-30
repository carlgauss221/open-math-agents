import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_240_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 50165 rows = true := by
  refine ⟨[
    (50207, 1807453), (50227, 61477849), (50231, 602773),
    (50263, 458599613), (50287, 804592001), (50291, 402329)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_241_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 50293 rows = true := by
  refine ⟨[
    (50333, 8298703709), (50341, 36478699513), (50359, 3021541),
    (50383, 806129)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_242_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 50421 rows = true := by
  refine ⟨[
    (50423, 248686237), (50441, 3429989), (50497, 569606161),
    (50513, 4849249), (50527, 202109), (50543, 92190433)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_243_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 50549 rows = true := by
  refine ⟨[
    (50551, 60256793), (50593, 7285393), (50651, 607813),
    (50671, 810737)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_244_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 50677 rows = true := by
  refine ⟨[
    (50753, 22812458441), (50777, 72509557)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_245_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 50805 rows = true := by
  refine ⟨[
    (50821, 3049261), (50839, 7014155153), (50849, 94528901189),
    (50857, 203429), (50867, 13428889), (50923, 589892033)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_246_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 50933 rows = true := by
  refine ⟨[
    (50951, 22737189457), (50969, 1394919593), (50989, 161746897889),
    (51031, 99668646101), (51043, 204173), (51047, 22565632633),
    (51059, 7148261)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_247_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51061 rows = true := by
  refine ⟨[
    (51061, 40440313), (51071, 612853), (51109, 204437),
    (51131, 69129113)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_248_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51189 rows = true := by
  refine ⟨[
    (51193, 38087593), (51197, 1023941), (51199, 204797),
    (51217, 1229209), (51229, 37499629), (51239, 2459473),
    (51263, 1025261)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_249_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51317 rows = true := by
  refine ⟨[
    (51343, 821489), (51349, 4313317), (51383, 7399153),
    (51407, 15422101), (51421, 8129660101), (51431, 411449)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_250_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51445 rows = true := by
  refine ⟨[
    (51449, 1234777), (51461, 24083749), (51473, 74060587753),
    (51479, 49419841), (51487, 205949), (51503, 1236073),
    (51511, 19986269), (51517, 206069), (51539, 1803452689),
    (51563, 5244575857)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_251_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51573 rows = true := by
  refine ⟨[
    (51581, 16505921), (51637, 1555512989), (51659, 110136989),
    (51673, 5167301), (51679, 40929769), (51691, 1860877)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_252_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51701 rows = true := by
  refine ⟨[
    (51713, 2895929), (51719, 1756790993), (51797, 1864693),
    (51803, 7874057), (51817, 207269), (51827, 63298802797)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_253_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51829 rows = true := by
  refine ⟨[
    (51829, 14033220041), (51839, 63865649), (51869, 13693417),
    (51871, 4979617), (51899, 27402673), (51913, 207653),
    (51949, 207797)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_254_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 51957 rows = true := by
  refine ⟨[
    (51971, 4781333), (51973, 6444653), (51991, 13309697),
    (52021, 2705093), (52051, 1457429), (52057, 2082281),
    (52069, 624829), (52081, 193774443517)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_255_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52085 rows = true := by
  refine ⟨[
    (52103, 41890813), (52121, 115433838089), (52147, 208589),
    (52177, 64490773), (52181, 359840177), (52201, 16286713)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_256_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52213 rows = true := by
  refine ⟨[
    (52237, 30715357), (52249, 208997), (52253, 2926169),
    (52289, 12917056249), (52301, 15062689)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_257_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52341 rows = true := by
  refine ⟨[
    (52361, 418889), (52363, 7917285601), (52387, 209549),
    (52433, 1677857), (52453, 209813)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_258_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52469 rows = true := by
  refine ⟨[
    (52501, 32749913797), (52529, 3151741), (52541, 630493),
    (52543, 210173), (52579, 210317), (52583, 103193716837)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_259_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52597 rows = true := by
  refine ⟨[
    (52609, 210437), (52639, 210557), (52673, 38523557357),
    (52691, 2529169), (52711, 989490893)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_260_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52725 rows = true := by
  refine ⟨[
    (52783, 923491369), (52807, 211229), (52813, 29364029),
    (52817, 135422789), (52837, 211349)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_261_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52853 rows = true := by
  refine ⟨[
    (52859, 3805849), (52861, 2537329), (52879, 1703126833),
    (52889, 31098733), (52919, 6617415113), (52963, 1652445601)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_262_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 52981 rows = true := by
  refine ⟨[
    (53069, 636829), (53087, 9283005169)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_263_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) 53109 rows = true := by
  refine ⟨[
    (53113, 212453), (53149, 20409217), (53201, 354957073),
    (53231, 39390941)], ?_⟩
  decide +kernel

theorem eleven_61390_block_10_checked {j : ℕ}
    (hLo : 240 ≤ j) (hHi : j < 264) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 10)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_240_checked, eleven_61390_slice_241_checked,
    eleven_61390_slice_242_checked, eleven_61390_slice_243_checked,
    eleven_61390_slice_244_checked, eleven_61390_slice_245_checked,
    eleven_61390_slice_246_checked, eleven_61390_slice_247_checked,
    eleven_61390_slice_248_checked, eleven_61390_slice_249_checked,
    eleven_61390_slice_250_checked, eleven_61390_slice_251_checked,
    eleven_61390_slice_252_checked, eleven_61390_slice_253_checked,
    eleven_61390_slice_254_checked, eleven_61390_slice_255_checked,
    eleven_61390_slice_256_checked, eleven_61390_slice_257_checked,
    eleven_61390_slice_258_checked, eleven_61390_slice_259_checked,
    eleven_61390_slice_260_checked, eleven_61390_slice_261_checked,
    eleven_61390_slice_262_checked, eleven_61390_slice_263_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
