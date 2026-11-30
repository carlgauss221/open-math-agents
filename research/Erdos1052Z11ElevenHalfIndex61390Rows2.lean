import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_24_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 22517 rows = true := by
  refine ⟨[
    (22531, 10634633), (22541, 5139349), (22543, 90173),
    (22549, 90197), (22571, 180569), (22573, 28441981),
    (22619, 17731215053), (22621, 5700493), (22637, 112460617),
    (22639, 2567805937)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_25_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 22645 rows = true := by
  refine ⟨[
    (22651, 228956309), (22669, 15505597), (22697, 817093),
    (22709, 195933253), (22721, 6656162393), (22739, 166085657),
    (22751, 182009)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_26_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 22773 rows = true := by
  refine ⟨[
    (22787, 431130041), (22807, 91229), (22811, 55476353),
    (22817, 182537), (22859, 2468773), (22871, 47388713),
    (22877, 4026353)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_27_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 22901 rows = true := by
  refine ⟨[
    (22907, 224030461), (22921, 17371550849), (22937, 4757500793),
    (22961, 1653193), (22973, 275677), (23011, 94529189),
    (23017, 1039079449), (23021, 71733437), (23027, 552649)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_28_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23029 rows = true := by
  refine ⟨[
    (23039, 2396057), (23041, 645149), (23053, 115172789),
    (23057, 61977217), (23059, 92237), (23081, 237641977),
    (23131, 3145817), (23143, 14256089)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_29_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23157 rows = true := by
  refine ⟨[
    (23173, 92693), (23189, 463781), (23201, 464021),
    (23227, 371633), (23251, 1209053), (23269, 93077)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_30_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23285 rows = true := by
  refine ⟨[
    (23293, 722362517), (23297, 17332969), (23321, 186569),
    (23333, 195623873), (23357, 22609577), (23369, 64685393),
    (23371, 373937), (23399, 3474377117)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_31_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23413 rows = true := by
  refine ⟨[
    (23459, 12292517), (23473, 93893), (23509, 658253),
    (23537, 5366437), (23539, 96440318717)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_32_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23541 rows = true := by
  refine ⟨[
    (23557, 1130737), (23561, 14325089), (23563, 31668673),
    (23567, 1764696961), (23593, 849349), (23599, 94397),
    (23603, 2093586101), (23629, 661613)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_33_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23669 rows = true := by
  refine ⟨[
    (23669, 26320874761), (23671, 662789), (23677, 94709),
    (23689, 284269), (23741, 89157806077), (23743, 284917),
    (23753, 190309037), (23761, 992544493), (23773, 7226993),
    (23789, 285469)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_34_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23797 rows = true := by
  refine ⟨[
    (23801, 1690251817), (23813, 285757), (23827, 4670093),
    (23833, 285997), (23869, 13415428237), (23873, 477461),
    (23887, 10032541), (23899, 95597), (23909, 1721449),
    (23911, 1434661), (23917, 861013)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_35_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 23925 rows = true := by
  refine ⟨[
    (23929, 95717), (23957, 206413513), (23977, 21099761),
    (23981, 3084340297), (23993, 43585299913), (24007, 384113),
    (24019, 7713653813), (24023, 71972909), (24049, 4425017)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_36_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24053 rows = true := by
  refine ⟨[
    (24061, 17035189), (24071, 32318976293), (24077, 66934061),
    (24097, 674717), (24109, 5014673), (24113, 5401313),
    (24121, 289453), (24179, 2031037)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_37_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24181 rows = true := by
  refine ⟨[
    (24203, 484061), (24239, 155226557), (24247, 96989),
    (24251, 291013)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_38_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24309 rows = true := by
  refine ⟨[
    (24317, 23538857), (24329, 778529), (24337, 11816781677),
    (24373, 610787381), (24379, 2484317617), (24407, 1418437213),
    (24413, 585913), (24421, 4643408941)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_39_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24437 rows = true := by
  refine ⟨[
    (24443, 488861), (24527, 10791881)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_40_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24565 rows = true := by
  refine ⟨[
    (24593, 162215429), (24611, 1771993), (24631, 161382313),
    (24659, 115009577), (24677, 196922461), (24691, 17612781649)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_41_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24693 rows = true := by
  refine ⟨[
    (24697, 228793009), (24709, 98837), (24733, 296797),
    (24749, 65040373), (24767, 25163273), (24793, 99173),
    (24799, 19442417), (24809, 60732433)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_42_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24821 rows = true := by
  refine ⟨[
    (24847, 187346381), (24889, 27623604209), (24919, 598057),
    (24923, 498461), (24943, 299317)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_43_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 24949 rows = true := by
  refine ⟨[
    (24971, 316332629), (24989, 91959521), (25037, 200297),
    (25057, 272720389)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_44_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 25077 rows = true := by
  refine ⟨[
    (25111, 301333), (25117, 100469), (25127, 8111498141),
    (25153, 100613), (25183, 100733), (25189, 705293)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_45_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 25205 rows = true := by
  refine ⟨[
    (25229, 201833), (25237, 872291669), (25247, 908893),
    (25253, 808097), (25261, 15560777), (25303, 18319373),
    (25321, 192642169)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_46_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 25333 rows = true := by
  refine ⟨[
    (25343, 2331557), (25349, 17541509), (25367, 448691497),
    (25409, 11891413), (25411, 304933), (25439, 101552489),
    (25447, 101789), (25453, 92038049), (25457, 203657)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_47_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) 25461 rows = true := by
  refine ⟨[
    (25469, 5093801), (25541, 204329), (25577, 613849),
    (25579, 102317)], ?_⟩
  decide +kernel

theorem eleven_61390_block_1_checked {j : ℕ}
    (hLo : 24 ≤ j) (hHi : j < 48) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 1)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_24_checked, eleven_61390_slice_25_checked,
    eleven_61390_slice_26_checked, eleven_61390_slice_27_checked,
    eleven_61390_slice_28_checked, eleven_61390_slice_29_checked,
    eleven_61390_slice_30_checked, eleven_61390_slice_31_checked,
    eleven_61390_slice_32_checked, eleven_61390_slice_33_checked,
    eleven_61390_slice_34_checked, eleven_61390_slice_35_checked,
    eleven_61390_slice_36_checked, eleven_61390_slice_37_checked,
    eleven_61390_slice_38_checked, eleven_61390_slice_39_checked,
    eleven_61390_slice_40_checked, eleven_61390_slice_41_checked,
    eleven_61390_slice_42_checked, eleven_61390_slice_43_checked,
    eleven_61390_slice_44_checked, eleven_61390_slice_45_checked,
    eleven_61390_slice_46_checked, eleven_61390_slice_47_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
