import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_216_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47093 rows = true := by
  refine ⟨[
    (47119, 14135701), (47123, 2827381), (47147, 133542934561),
    (47149, 9052609), (47189, 377513)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_217_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47221 rows = true := by
  refine ⟨[
    (47237, 71989189), (47269, 11911789), (47279, 34092508669),
    (47287, 2837221), (47303, 3072424457), (47309, 9498133313),
    (47317, 7669896433), (47339, 568069)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_218_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47349 rows = true := by
  refine ⟨[
    (47353, 568237), (47363, 1515617), (47387, 379097),
    (47389, 568669), (47407, 2844421), (47459, 6074753)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_219_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47477 rows = true := by
  refine ⟨[
    (47497, 189989), (47507, 13111933), (47521, 25091089),
    (47533, 43274803729), (47543, 121329737), (47569, 44681751977),
    (47581, 2283889), (47591, 13135117), (47599, 32783335261)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_220_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47605 rows = true := by
  refine ⟨[
    (47609, 77697889), (47629, 8763737), (47639, 1864590461),
    (47659, 160134241), (47681, 72475121), (47711, 704214361),
    (47717, 9734269)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_221_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47733 rows = true := by
  refine ⟨[
    (47737, 2119713749), (47777, 6687633353), (47791, 573493),
    (47809, 191237), (47837, 54779105441), (47843, 12056437)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_222_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47861 rows = true := by
  refine ⟨[
    (47881, 679910201), (47903, 1724509), (47911, 574933),
    (47933, 3379276501), (47951, 56198573), (47963, 32231137),
    (47977, 7676321)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_223_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 47989 rows = true := by
  refine ⟨[
    (48023, 1536737), (48029, 960581), (48049, 1153177),
    (48109, 62541701)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_224_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 48117 rows = true := by
  refine ⟨[
    (48119, 11933513), (48121, 577453), (48131, 28878601),
    (48157, 192629), (48163, 512069017), (48179, 385433),
    (48187, 192749), (48193, 14457901), (48197, 3277397),
    (48221, 2138697793), (48239, 1404912637)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_225_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 48245 rows = true := by
  refine ⟨[
    (48259, 1158217), (48311, 386489), (48313, 579757),
    (48337, 773393), (48341, 580093), (48353, 2707769)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_226_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 48373 rows = true := by
  refine ⟨[
    (48397, 566244901), (48407, 132828809), (48409, 679275089),
    (48437, 9687401), (48449, 149804309), (48479, 177009433541),
    (48487, 489524753), (48491, 380557369)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_227_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 48501 rows = true := by
  refine ⟨[
    (48523, 36683389), (48539, 1553249), (48541, 2524133),
    (48571, 582853), (48589, 99704629), (48593, 25891516633),
    (48611, 73888721), (48619, 26971487489)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_228_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 48629 rows = true := by
  refine ⟨[
    (48647, 972941), (48649, 6434511337), (48673, 33292333),
    (48677, 1168249), (48679, 194717), (48733, 194933),
    (48751, 305961277)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_229_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 48757 rows = true := by
  refine ⟨[
    (48757, 195029), (48761, 21454841), (48781, 5463473),
    (48787, 3128027293), (48799, 195197), (48817, 1366877),
    (48847, 195389), (48869, 586429), (48871, 27758729)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_230_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 48885 rows = true := by
  refine ⟨[
    (48889, 44000101), (48907, 96122795941), (48953, 1762309),
    (48989, 5094857), (49003, 10584649)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_231_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49013 rows = true := by
  refine ⟨[
    (49019, 922145429), (49033, 588397), (49043, 588517),
    (49057, 8241577), (49103, 8052893), (49117, 22593821),
    (49121, 414384757), (49123, 167659353397), (49139, 12547348817)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_232_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49141 rows = true := by
  refine ⟨[
    (49157, 41291881), (49171, 74373104341), (49177, 196709),
    (49207, 1771453), (49211, 8661137), (49261, 4334969)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_233_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49269 rows = true := by
  refine ⟨[
    (49277, 32917037), (49279, 197117), (49333, 3157313),
    (49391, 592693), (49393, 197573)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_234_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49397 rows = true := by
  refine ⟨[
    (49409, 59883709), (49411, 5644119709), (49451, 2373649),
    (49459, 197837), (49477, 197909), (49481, 1781317)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_235_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49525 rows = true := by
  refine ⟨[
    (49529, 336400969), (49531, 1544970953), (49537, 1783333),
    (49547, 78418036901), (49549, 198197), (49597, 2380657),
    (49603, 198413), (49627, 4367177), (49633, 2180476957)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_236_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49653 rows = true := by
  refine ⟨[
    (49663, 595957), (49669, 4825442689), (49681, 1400010581),
    (49711, 61559915117), (49727, 5171609), (49739, 66371721601),
    (49741, 13363218097)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_237_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49781 rows = true := by
  refine ⟨[
    (49783, 59737210417), (49789, 49789001), (49811, 5778077),
    (49853, 18944141), (49871, 71215789), (49891, 798257)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_238_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 49909 rows = true := by
  refine ⟨[
    (49919, 399353), (49937, 56853673997), (49943, 998861),
    (49957, 145075129), (50033, 10807129)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_239_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) 50037 rows = true := by
  refine ⟨[
    (50051, 400409), (50053, 7207633), (50069, 141129089749),
    (50087, 96167041), (50093, 12022321), (50111, 601333),
    (50119, 5636583217)], ?_⟩
  decide +kernel

theorem eleven_61390_block_9_checked {j : ℕ}
    (hLo : 216 ≤ j) (hHi : j < 240) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 9)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_216_checked, eleven_61390_slice_217_checked,
    eleven_61390_slice_218_checked, eleven_61390_slice_219_checked,
    eleven_61390_slice_220_checked, eleven_61390_slice_221_checked,
    eleven_61390_slice_222_checked, eleven_61390_slice_223_checked,
    eleven_61390_slice_224_checked, eleven_61390_slice_225_checked,
    eleven_61390_slice_226_checked, eleven_61390_slice_227_checked,
    eleven_61390_slice_228_checked, eleven_61390_slice_229_checked,
    eleven_61390_slice_230_checked, eleven_61390_slice_231_checked,
    eleven_61390_slice_232_checked, eleven_61390_slice_233_checked,
    eleven_61390_slice_234_checked, eleven_61390_slice_235_checked,
    eleven_61390_slice_236_checked, eleven_61390_slice_237_checked,
    eleven_61390_slice_238_checked, eleven_61390_slice_239_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
