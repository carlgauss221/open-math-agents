import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_120_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 34805 rows = true := by
  refine ⟨[
    (34807, 3793127633), (34819, 2228417), (34841, 3205373),
    (34843, 1180480841), (34847, 4746022013), (34849, 836377),
    (34871, 1673809), (34877, 7821376513), (34897, 139589),
    (34919, 163420921)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_121_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 34933 rows = true := by
  refine ⟨[
    (34961, 5323022017), (34981, 6837386261), (35027, 191247421),
    (35051, 420613), (35059, 981653)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_122_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35061 rows = true := by
  refine ⟨[
    (35081, 924454513), (35083, 140333), (35089, 147373801),
    (35099, 421189), (35171, 15053189)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_123_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35189 rows = true := by
  refine ⟨[
    (35201, 281609), (35221, 11338062553), (35227, 140909),
    (35251, 564017), (35279, 50419758989), (35291, 4839101921)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_124_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35317 rows = true := by
  refine ⟨[
    (35317, 141269), (35327, 282617), (35353, 141413),
    (35381, 424573), (35393, 1274149), (35401, 1274437),
    (35407, 87242849), (35419, 141677), (35437, 39978464173)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_125_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35445 rows = true := by
  refine ⟨[
    (35461, 411631289), (35491, 391110821), (35507, 284057),
    (35509, 36485071393), (35521, 1847093), (35531, 7106201),
    (35543, 1279549)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_126_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35573 rows = true := by
  refine ⟨[
    (35591, 12310072717), (35593, 111847158457), (35597, 284777),
    (35617, 142469), (35671, 1854893)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_127_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35701 rows = true := by
  refine ⟨[
    (35753, 2017756309), (35759, 429109), (35797, 3436513),
    (35801, 15752441), (35809, 5201758577)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_128_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35829 rows = true := by
  refine ⟨[
    (35837, 22218941), (35839, 1720273), (35851, 4015313),
    (35863, 573809), (35869, 888116441), (35879, 24110689),
    (35899, 430789), (35911, 88915637), (35923, 9483673),
    (35933, 1079139857), (35951, 30240974573)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_129_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 35957 rows = true := by
  refine ⟨[
    (35977, 143909), (35993, 74577497), (35999, 18863477),
    (36017, 288137), (36061, 1298197), (36083, 721661)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_130_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36085 rows = true := by
  refine ⟨[
    (36137, 875382689), (36151, 1446041), (36161, 767047133),
    (36209, 3568034861)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_131_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36213 rows = true := by
  refine ⟨[
    (36217, 579473), (36251, 652518001), (36263, 7252601),
    (36269, 725381), (36277, 145109), (36299, 290393),
    (36307, 3630701), (36319, 207454129)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_132_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36341 rows = true := by
  refine ⟨[
    (36341, 739466669), (36383, 528281161), (36389, 727781),
    (36457, 145829)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_133_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36469 rows = true := by
  refine ⟨[
    (36469, 1934753389), (36473, 195495281), (36493, 3503329),
    (36523, 146093), (36571, 438853), (36587, 731741)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_134_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36597 rows = true := by
  refine ⟨[
    (36599, 731981), (36607, 312770209), (36677, 60150281),
    (36691, 1761169), (36697, 880729), (36721, 440211349)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_135_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36725 rows = true := by
  refine ⟨[
    (36739, 9258229), (36749, 440989), (36767, 200159549),
    (36779, 20743357), (36787, 3291553613), (36791, 256359689),
    (36793, 441517), (36821, 71432741)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_136_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36853 rows = true := by
  refine ⟨[
    (36871, 20378896669), (36877, 8407957), (36887, 1327933),
    (36899, 15590122693), (36913, 86376421), (36923, 7089217),
    (36929, 738581), (36943, 147773), (36947, 13302989033),
    (36973, 19078069)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_137_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 36981 rows = true := by
  refine ⟨[
    (36997, 80801449), (37003, 148013), (37021, 444253),
    (37057, 44616629)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_138_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 37109 rows = true := by
  refine ⟨[
    (37117, 148469), (37123, 28064989), (37139, 297113),
    (37159, 891817), (37181, 16359641), (37199, 20207389577)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_139_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 37237 rows = true := by
  refine ⟨[
    (37253, 894073), (37277, 167299177), (37309, 1940069),
    (37313, 119998609), (37337, 66758557), (37357, 1793137),
    (37361, 38979179633)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_140_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 37365 rows = true := by
  refine ⟨[
    (37397, 15706741), (37423, 442339861)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_141_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 37493 rows = true := by
  refine ⟨[
    (37501, 301058029), (37511, 220864769), (37517, 66944884597),
    (37549, 11876298113), (37561, 1051709), (37573, 243923917)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_142_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 37621 rows = true := by
  refine ⟨[
    (37633, 506239117), (37643, 484691269), (37649, 5270861),
    (37691, 452293), (37717, 2766768253)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_143_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) 37749 rows = true := by
  refine ⟨[
    (37813, 605009), (37831, 3329129), (37847, 2081736389),
    (37853, 5299421)], ?_⟩
  decide +kernel

theorem eleven_61390_block_5_checked {j : ℕ}
    (hLo : 120 ≤ j) (hHi : j < 144) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 5)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_120_checked, eleven_61390_slice_121_checked,
    eleven_61390_slice_122_checked, eleven_61390_slice_123_checked,
    eleven_61390_slice_124_checked, eleven_61390_slice_125_checked,
    eleven_61390_slice_126_checked, eleven_61390_slice_127_checked,
    eleven_61390_slice_128_checked, eleven_61390_slice_129_checked,
    eleven_61390_slice_130_checked, eleven_61390_slice_131_checked,
    eleven_61390_slice_132_checked, eleven_61390_slice_133_checked,
    eleven_61390_slice_134_checked, eleven_61390_slice_135_checked,
    eleven_61390_slice_136_checked, eleven_61390_slice_137_checked,
    eleven_61390_slice_138_checked, eleven_61390_slice_139_checked,
    eleven_61390_slice_140_checked, eleven_61390_slice_141_checked,
    eleven_61390_slice_142_checked, eleven_61390_slice_143_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
