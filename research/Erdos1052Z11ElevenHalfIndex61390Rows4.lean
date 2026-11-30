import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_72_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 28661 rows = true := by
  refine ⟨[
    (28687, 114749), (28697, 8494313), (28703, 39306003013),
    (28723, 7582873), (28729, 4826473), (28753, 115013),
    (28771, 63332106209)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_73_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 28789 rows = true := by
  refine ⟨[
    (28789, 3109213), (28793, 30635753), (28813, 5005279109),
    (28817, 5071793), (28843, 10498853), (28867, 115469),
    (28871, 346453), (28879, 301496761), (28901, 685878533),
    (28909, 201553549)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_74_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 28917 rows = true := by
  refine ⟨[
    (28927, 20133193), (28933, 115733), (28949, 2431717),
    (28961, 1429746649), (29023, 14975869)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_75_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29045 rows = true := by
  refine ⟨[
    (29059, 6625453), (29063, 581261), (29077, 2035273693),
    (29101, 2115293489), (29129, 4893673)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_76_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29173 rows = true := by
  refine ⟨[
    (29173, 26372393), (29191, 4904089), (29209, 78864301),
    (29251, 8424289), (29269, 1756141)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_77_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29301 rows = true := by
  refine ⟨[
    (29333, 2053075337), (29347, 117389), (29363, 121093013),
    (29387, 15751433), (29401, 352813), (29411, 1189969061),
    (29423, 941537)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_78_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29429 rows = true := by
  refine ⟨[
    (29443, 117773), (29473, 14618609), (29501, 815289637),
    (29531, 4134341)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_79_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29557 rows = true := by
  refine ⟨[
    (29567, 7701257357), (29569, 354829), (29581, 1183241),
    (29587, 38463101), (29611, 58324549813), (29629, 355549),
    (29633, 2726237), (29641, 17547473), (29669, 317102273)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_80_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29685 rows = true := by
  refine ⟨[
    (29717, 19534291649), (29723, 713353), (29753, 16661681),
    (29761, 122615321), (29789, 238313), (29803, 2503453)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_81_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29813 rows = true := by
  refine ⟨[
    (29837, 137727593), (29863, 206174153), (29879, 597581),
    (29927, 25928393677)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_82_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 29941 rows = true := by
  refine ⟨[
    (29947, 32821913), (29959, 72261109), (29989, 5517977),
    (30011, 103352121889), (30013, 7563277), (30059, 6132037)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_83_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30069 rows = true := by
  refine ⟨[
    (30089, 522706109), (30097, 3202922741), (30103, 120413),
    (30109, 30711181), (30119, 240953), (30139, 120557),
    (30161, 514184729), (30169, 120677), (30181, 1569413),
    (30187, 120749)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_84_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30197 rows = true := by
  refine ⟨[
    (30211, 483377), (30223, 10880281), (30253, 121013),
    (30269, 9686081), (30307, 1091053)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_85_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30325 rows = true := by
  refine ⟨[
    (30341, 242729), (30367, 121469), (30427, 33419069473),
    (30431, 365173), (30449, 2435921)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_86_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30453 rows = true := by
  refine ⟨[
    (30469, 853133), (30517, 122069), (30529, 122117),
    (30539, 25858715017), (30553, 177085189), (30577, 2568469)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_87_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30581 rows = true := by
  refine ⟨[
    (30637, 8823457), (30643, 9683189), (30649, 122597),
    (30677, 1104373), (30689, 245513), (30697, 122789),
    (30707, 2579389)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_88_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30709 rows = true := by
  refine ⟨[
    (30763, 8490589), (30773, 56376137), (30781, 37261262369),
    (30809, 369709), (30817, 119816497), (30829, 155378161)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_89_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30837 rows = true := by
  refine ⟨[
    (30839, 246713), (30851, 2838293), (30871, 1234841),
    (30881, 64850101), (30893, 652830877), (30931, 78172906093),
    (30941, 37500493), (30949, 371389)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_90_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 30965 rows = true := by
  refine ⟨[
    (30971, 247769), (30977, 792391661), (30983, 371797),
    (31013, 744313), (31019, 1861141), (31033, 143744857),
    (31039, 2234809), (31051, 372613), (31063, 10064413),
    (31069, 124277), (31081, 372973), (31091, 621821)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_91_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 31093 rows = true := by
  refine ⟨[
    (31121, 12584087561), (31123, 124493), (31151, 2248728389),
    (31159, 373909), (31219, 519234409)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_92_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 31221 rows = true := by
  refine ⟨[
    (31223, 374677), (31231, 47346197), (31237, 587755393),
    (31247, 787299413), (31249, 5941434869), (31253, 1750169),
    (31259, 1875541), (31267, 68287129), (31271, 59665069),
    (31277, 2627269), (31319, 549084709), (31327, 435319993),
    (31337, 3959241929)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_93_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 31349 rows = true := by
  refine ⟨[
    (31357, 125429), (31391, 8910900389), (31393, 330003217),
    (31397, 251177), (31469, 847397233)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_94_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 31477 rows = true := by
  refine ⟨[
    (31481, 2287661309), (31489, 755737), (31573, 1095330517)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_95_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) 31605 rows = true := by
  refine ⟨[
    (31643, 89866121), (31649, 131659841), (31657, 1266281),
    (31663, 126653), (31667, 45853817), (31699, 13693969),
    (31721, 3425869), (31729, 3426733)], ?_⟩
  decide +kernel

theorem eleven_61390_block_3_checked {j : ℕ}
    (hLo : 72 ≤ j) (hHi : j < 96) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 3)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_72_checked, eleven_61390_slice_73_checked,
    eleven_61390_slice_74_checked, eleven_61390_slice_75_checked,
    eleven_61390_slice_76_checked, eleven_61390_slice_77_checked,
    eleven_61390_slice_78_checked, eleven_61390_slice_79_checked,
    eleven_61390_slice_80_checked, eleven_61390_slice_81_checked,
    eleven_61390_slice_82_checked, eleven_61390_slice_83_checked,
    eleven_61390_slice_84_checked, eleven_61390_slice_85_checked,
    eleven_61390_slice_86_checked, eleven_61390_slice_87_checked,
    eleven_61390_slice_88_checked, eleven_61390_slice_89_checked,
    eleven_61390_slice_90_checked, eleven_61390_slice_91_checked,
    eleven_61390_slice_92_checked, eleven_61390_slice_93_checked,
    eleven_61390_slice_94_checked, eleven_61390_slice_95_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
