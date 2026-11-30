import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_192_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44021 rows = true := by
  refine ⟨[
    (44021, 2379775261), (44029, 256424897), (44059, 176237),
    (44071, 705137), (44123, 882461), (44129, 4087581013),
    (44131, 12886253)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_193_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44149 rows = true := by
  refine ⟨[
    (44159, 14859503501), (44179, 12018455161), (44201, 7779377),
    (44203, 707249), (44207, 5304841), (44221, 4245217),
    (44249, 530989), (44257, 2044673401), (44263, 1770521),
    (44269, 12283230893)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_194_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44277 rows = true := by
  refine ⟨[
    (44279, 54020381), (44281, 1816406621), (44293, 177173),
    (44357, 263835437), (44371, 84304901), (44389, 5504237)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_195_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44405 rows = true := by
  refine ⟨[
    (44449, 209088097), (44453, 21159629), (44483, 407108417),
    (44491, 50827052293), (44497, 44876114441), (44501, 534013),
    (44531, 141074209)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_196_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44533 rows = true := by
  refine ⟨[
    (44533, 200398501), (44537, 1603333), (44543, 4097957),
    (44549, 297052733), (44563, 21924997), (44587, 178349),
    (44621, 892421), (44641, 161243293), (44647, 10179517),
    (44651, 53020204837), (44657, 3572561)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_197_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44661 rows = true := by
  refine ⟨[
    (44687, 9325640657), (44699, 357593), (44711, 536533),
    (44729, 32406697249), (44741, 126169621), (44753, 3222217),
    (44773, 8509556381), (44777, 4656809)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_198_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44789 rows = true := by
  refine ⟨[
    (44789, 22394501), (44809, 537709), (44839, 179357),
    (44843, 538117), (44851, 7188359473), (44887, 179549)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_199_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 44917 rows = true := by
  refine ⟨[
    (44927, 359417), (44953, 179813), (44983, 1079593),
    (44987, 18174749)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_200_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45045 rows = true := by
  refine ⟨[
    (45053, 15110776201), (45077, 114169042213), (45083, 23262829),
    (45119, 6245371981), (45121, 1804841), (45137, 2708221)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_201_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45173 rows = true := by
  refine ⟨[
    (45179, 77346449), (45181, 17530229), (45197, 129624997),
    (45233, 542797), (45247, 1377137693), (45263, 543157),
    (45281, 905621)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_202_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45301 rows = true := by
  refine ⟨[
    (45307, 2899649), (45317, 4592787317), (45319, 181277),
    (45329, 66180341), (45337, 725393), (45343, 114445733),
    (45403, 544837), (45413, 4177997)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_203_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45429 rows = true := by
  refine ⟨[
    (45481, 77135777), (45491, 2183569), (45497, 363977),
    (45503, 9282613), (45523, 728369), (45541, 5100593),
    (45553, 2368757)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_204_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45557 rows = true := by
  refine ⟨[
    (45613, 182453), (45659, 547909), (45673, 17173049)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_205_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45685 rows = true := by
  refine ⟨[
    (45697, 182789), (45707, 21939361), (45751, 2196049),
    (45779, 3296089)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_206_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45813 rows = true := by
  refine ⟨[
    (45827, 116583889), (45833, 9166601), (45887, 367097)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_207_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 45941 rows = true := by
  refine ⟨[
    (45949, 42084321509), (45953, 1167757637), (45971, 919421),
    (45979, 183917), (46051, 736817), (46061, 7001273)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_208_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46069 rows = true := by
  refine ⟨[
    (46073, 8293141), (46091, 368729), (46147, 1661293),
    (46183, 184733)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_209_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46197 rows = true := by
  refine ⟨[
    (46237, 184949), (46261, 313279493), (46271, 555253),
    (46279, 140688161), (46307, 663486697)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_210_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46325 rows = true := by
  refine ⟨[
    (46327, 652284161), (46337, 926741), (46441, 40049789581),
    (46447, 185789)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_211_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46453 rows = true := by
  refine ⟨[
    (46489, 185957), (46507, 132265909), (46549, 9682193),
    (46567, 36322261), (46573, 2980673)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_212_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46581 rows = true := by
  refine ⟨[
    (46591, 559093), (46601, 11743453), (46633, 114344117),
    (46639, 161930609), (46649, 3172133), (46663, 73914193),
    (46679, 1123656889), (46681, 578844401), (46687, 6722929),
    (46691, 10645549), (46703, 1179530969)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_213_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46709 rows = true := by
  refine ⟨[
    (46723, 131160618709), (46747, 87744492977), (46769, 935381),
    (46807, 879222689), (46811, 102796957), (46817, 83708797),
    (46819, 187277)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_214_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46837 rows = true := by
  refine ⟨[
    (46867, 187469), (46889, 12656466437), (46933, 9574333)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_215_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) 46965 rows = true := by
  refine ⟨[
    (46993, 94925861), (46997, 29138141), (47051, 3387673),
    (47057, 2564606501), (47087, 371233909)], ?_⟩
  decide +kernel

theorem eleven_61390_block_8_checked {j : ℕ}
    (hLo : 192 ≤ j) (hHi : j < 216) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 8)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_192_checked, eleven_61390_slice_193_checked,
    eleven_61390_slice_194_checked, eleven_61390_slice_195_checked,
    eleven_61390_slice_196_checked, eleven_61390_slice_197_checked,
    eleven_61390_slice_198_checked, eleven_61390_slice_199_checked,
    eleven_61390_slice_200_checked, eleven_61390_slice_201_checked,
    eleven_61390_slice_202_checked, eleven_61390_slice_203_checked,
    eleven_61390_slice_204_checked, eleven_61390_slice_205_checked,
    eleven_61390_slice_206_checked, eleven_61390_slice_207_checked,
    eleven_61390_slice_208_checked, eleven_61390_slice_209_checked,
    eleven_61390_slice_210_checked, eleven_61390_slice_211_checked,
    eleven_61390_slice_212_checked, eleven_61390_slice_213_checked,
    eleven_61390_slice_214_checked, eleven_61390_slice_215_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
