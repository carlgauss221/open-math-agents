import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_0_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 19445 rows = true := by
  refine ⟨[
    (19447, 3578249), (19457, 2334841), (19471, 15421033),
    (19507, 20677421), (19531, 6620540257), (19543, 78173),
    (19553, 851963317), (19559, 25817881), (19571, 202598993)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_1_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 19573 rows = true := by
  refine ⟨[
    (19577, 18558997), (19583, 391661), (19597, 313553),
    (19603, 470473), (19609, 78437), (19697, 65866769),
    (19699, 87463561)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_2_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 19701 rows = true := by
  refine ⟨[
    (19709, 630689), (19739, 236869), (19751, 158009),
    (19777, 4271833), (19793, 19238797), (19813, 792521)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_3_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 19829 rows = true := by
  refine ⟨[
    (19841, 294678533), (19853, 238237), (19867, 15568496413),
    (19889, 8044464053), (19913, 3504689), (19919, 637409),
    (19937, 1594961)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_4_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 19957 rows = true := by
  refine ⟨[
    (19961, 27256585813), (19973, 6982880369), (19979, 159833),
    (19991, 4238093), (19997, 159977), (20021, 160169),
    (20029, 15382273), (20071, 240853)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_5_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20085 rows = true := by
  refine ⟨[
    (20089, 1767833), (20101, 1635176149), (20107, 80429),
    (20143, 1530869), (20147, 4512929), (20161, 1040307601),
    (20173, 75769789), (20177, 340910593), (20183, 242197),
    (20201, 242413)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_6_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20213 rows = true := by
  refine ⟨[
    (20233, 80933), (20261, 52921733), (20269, 81077),
    (20287, 2440039213), (20323, 62269673), (20327, 539966429)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_7_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20341 rows = true := by
  refine ⟨[
    (20341, 2196829), (20353, 304806529), (20357, 8859122117),
    (20359, 2410912781), (20369, 2851661), (20389, 3914689),
    (20393, 1876157), (20399, 12647381), (20411, 1300017413),
    (20441, 1457443301), (20443, 81773)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_8_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20469 rows = true := by
  refine ⟨[
    (20477, 4586849), (20483, 491593), (20507, 164057),
    (20509, 82037), (20521, 1412501473), (20533, 1411109893),
    (20543, 739549), (20549, 493177), (20551, 575429),
    (20593, 8896177)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_9_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20597 rows = true := by
  refine ⟨[
    (20611, 1071773), (20627, 48762229), (20641, 247693),
    (20663, 247957), (20681, 45332753), (20693, 1624897133),
    (20707, 19878721), (20717, 8618273)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_10_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20725 rows = true := by
  refine ⟨[
    (20747, 497929), (20749, 82997), (20759, 42763541),
    (20771, 166169), (20773, 83093), (20789, 9230317),
    (20807, 166457)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_11_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20853 rows = true := by
  refine ⟨[
    (20873, 29556169), (20879, 417581), (20897, 4764517),
    (20899, 83597), (20929, 83717), (20959, 6790717)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_12_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 20981 rows = true := by
  refine ⟨[
    (20981, 15296156089), (20983, 335729), (21001, 25168270433),
    (21011, 168089), (21013, 84053), (21019, 840761),
    (21031, 1261861), (21059, 252709), (21061, 7402351793),
    (21067, 51066409), (21089, 30816512141)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_13_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 21109 rows = true := by
  refine ⟨[
    (21143, 253717), (21149, 2537881), (21157, 84629),
    (21163, 84653), (21191, 2966741), (21221, 763957)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_14_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 21237 rows = true := by
  refine ⟨[
    (21247, 10793477), (21277, 85109), (21317, 170537),
    (21319, 1279141), (21323, 255877), (21341, 256093),
    (21347, 180595621)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_15_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 21365 rows = true := by
  refine ⟨[
    (21377, 5301497), (21379, 2140636513), (21383, 1563867089),
    (21391, 342257), (21401, 256813), (21419, 1028113),
    (21433, 85733), (21467, 4675426733), (21487, 9110489)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_16_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 21493 rows = true := by
  refine ⟨[
    (21493, 75139529), (21503, 120674837), (21517, 4137460897),
    (21523, 258277), (21563, 193721993), (21569, 17270815957),
    (21577, 7508797), (21587, 15352760749), (21589, 86357),
    (21601, 1366652069), (21611, 14695481)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_17_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 21621 rows = true := by
  refine ⟨[
    (21647, 173177), (21661, 779797), (21673, 86693),
    (21701, 1302061), (21713, 33090613), (21727, 557167189),
    (21737, 1043377), (21739, 16782509)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_18_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 21749 rows = true := by
  refine ⟨[
    (21751, 9483437), (21767, 131559749), (21773, 86743633),
    (21787, 87149), (21859, 375974801)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_19_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 21877 rows = true := by
  refine ⟨[
    (21893, 437861), (21943, 25366109), (21997, 4482724637),
    (22003, 41277629)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_20_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 22005 rows = true := by
  refine ⟨[
    (22027, 1674053), (22031, 704993), (22039, 20892973),
    (22063, 22313988689), (22091, 4683293), (22093, 883721),
    (22109, 9303290329), (22123, 1681349)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_21_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 22133 rows = true := by
  refine ⟨[
    (22147, 88589), (22153, 18431297), (22157, 1240793),
    (22159, 51054337), (22171, 266053), (22193, 3486076441)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_22_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 22261 rows = true := by
  refine ⟨[
    (22271, 13257837217), (22273, 267277), (22277, 891971081),
    (22279, 534697), (22343, 536233), (22349, 41981076769),
    (22369, 21295289), (22381, 268573)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_23_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) 22389 rows = true := by
  refine ⟨[
    (22391, 268693), (22397, 11198501), (22409, 1319262649),
    (22441, 14927753201), (22453, 808309), (22469, 10005625453),
    (22481, 449621), (22511, 2071012001)], ?_⟩
  decide +kernel

theorem eleven_61390_block_0_checked {j : ℕ}
    (hLo : 0 ≤ j) (hHi : j < 24) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 0)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_0_checked, eleven_61390_slice_1_checked,
    eleven_61390_slice_2_checked, eleven_61390_slice_3_checked,
    eleven_61390_slice_4_checked, eleven_61390_slice_5_checked,
    eleven_61390_slice_6_checked, eleven_61390_slice_7_checked,
    eleven_61390_slice_8_checked, eleven_61390_slice_9_checked,
    eleven_61390_slice_10_checked, eleven_61390_slice_11_checked,
    eleven_61390_slice_12_checked, eleven_61390_slice_13_checked,
    eleven_61390_slice_14_checked, eleven_61390_slice_15_checked,
    eleven_61390_slice_16_checked, eleven_61390_slice_17_checked,
    eleven_61390_slice_18_checked, eleven_61390_slice_19_checked,
    eleven_61390_slice_20_checked, eleven_61390_slice_21_checked,
    eleven_61390_slice_22_checked, eleven_61390_slice_23_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
