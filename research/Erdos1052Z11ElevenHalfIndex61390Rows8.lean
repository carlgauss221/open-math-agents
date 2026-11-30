import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_168_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 40949 rows = true := by
  refine ⟨[
    (40949, 2004207857), (40961, 17203621), (40973, 18028121),
    (40993, 163973), (41017, 77276029), (41023, 164093),
    (41047, 55659733), (41051, 17734033), (41057, 40400089)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_169_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41077 rows = true := by
  refine ⟨[
    (41077, 164309), (41081, 4996764193), (41113, 657809),
    (41131, 2138813), (41141, 493693), (41161, 1152509),
    (41177, 4822485533), (41183, 65233873), (41189, 33445469),
    (41201, 2486727557)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_170_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41205 rows = true := by
  refine ⟨[
    (41227, 13613320309), (41231, 454695469), (41243, 2309609),
    (41257, 255133289), (41299, 495589)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_171_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41333 rows = true := by
  refine ⟨[
    (41333, 33066401), (41351, 2315657), (41387, 827741),
    (41389, 496669), (41399, 121713061), (41413, 2650433),
    (41453, 147572681)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_172_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41461 rows = true := by
  refine ⟨[
    (41479, 480824569), (41491, 92623512617), (41513, 65258437),
    (41521, 1162589), (41539, 166157), (41543, 7498677673),
    (41579, 239495041)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_173_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41589 rows = true := by
  refine ⟨[
    (41593, 170612988653), (41609, 36782357), (41617, 1498213),
    (41647, 5663993), (41659, 8498437), (41669, 3500197)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_174_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41717 rows = true := by
  refine ⟨[
    (41737, 166949), (41759, 4342937), (41761, 2014550641),
    (41777, 6517213), (41801, 41633797), (41809, 11037577),
    (41813, 849472909), (41843, 15063481)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_175_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41845 rows = true := by
  refine ⟨[
    (41849, 12698827957), (41893, 395134777), (41897, 1508293),
    (41911, 50472243793), (41941, 24192239857), (41947, 5216025557),
    (41959, 4456045801)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_176_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 41973 rows = true := by
  refine ⟨[
    (41999, 839981), (42013, 9806338357), (42017, 21008501),
    (42019, 1173338557), (42023, 1512829), (42073, 504877),
    (42083, 841661), (42089, 1489277177)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_177_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42101 rows = true := by
  refine ⟨[
    (42101, 51868433), (42131, 337049), (42157, 168629),
    (42179, 11992670713), (42193, 31366444973), (42221, 844421),
    (42223, 168893), (42227, 54050561)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_178_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42229 rows = true := by
  refine ⟨[
    (42283, 51246997), (42293, 177461429), (42299, 8967389),
    (42323, 17775661), (42331, 599914933), (42337, 46740049),
    (42349, 8809947169)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_179_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42357 rows = true := by
  refine ⟨[
    (42379, 32818297601), (42391, 6782561), (42397, 1187117),
    (42403, 88707077), (42457, 9680197), (42467, 615601633)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_180_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42485 rows = true := by
  refine ⟨[
    (42491, 2549461), (42499, 28348872953), (42509, 18873997),
    (42533, 4933829), (42557, 21278501), (42569, 8684077),
    (42577, 1021849), (42589, 11468025209), (42611, 4630963481)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_181_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42613 rows = true := by
  refine ⟨[
    (42649, 2622060521), (42667, 1536013), (42677, 40009004669),
    (42697, 29375537), (42703, 38168966273), (42709, 170837),
    (42719, 4442777)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_182_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42741 rows = true := by
  refine ⟨[
    (42751, 109784569), (42767, 17791073), (42773, 52354153),
    (42821, 9763189), (42841, 69432751429), (42863, 514357)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_183_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42869 rows = true := by
  refine ⟨[
    (42899, 343193), (42901, 2059249), (42923, 1030153),
    (42929, 515149)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_184_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 42997 rows = true := by
  refine ⟨[
    (43037, 470308337), (43051, 324432337), (43063, 8158026973),
    (43067, 20499893), (43103, 862061), (43117, 4950004069)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_185_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 43125 rows = true := by
  refine ⟨[
    (43133, 65734693), (43151, 1095172381), (43177, 5353949),
    (43201, 21593415037), (43207, 172829), (43223, 22648853)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_186_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 43253 rows = true := by
  refine ⟨[
    (43261, 28199942417), (43291, 2077969), (43313, 361230421),
    (43319, 346553), (43321, 693137)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_187_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 43381 rows = true := by
  refine ⟨[
    (43427, 73281499129), (43451, 1820075489), (43481, 29045309)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_188_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 43509 rows = true := by
  refine ⟨[
    (43517, 2088817), (43577, 348617), (43591, 523093),
    (43597, 174389), (43607, 177916561), (43613, 221379589),
    (43627, 721590581), (43633, 174533)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_189_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 43637 rows = true := by
  refine ⟨[
    (43691, 215309249), (43711, 71876270273), (43759, 28811275673)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_190_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 43765 rows = true := by
  refine ⟨[
    (43781, 8756201), (43789, 12240251593), (43793, 2452409),
    (43801, 95135773), (43867, 10703549)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_191_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) 43893 rows = true := by
  refine ⟨[
    (43913, 120145969), (43943, 72242293), (43961, 5627009),
    (43963, 175853), (43969, 7520457761), (43973, 14599037)], ?_⟩
  decide +kernel

theorem eleven_61390_block_7_checked {j : ℕ}
    (hLo : 168 ≤ j) (hHi : j < 192) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 7)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_168_checked, eleven_61390_slice_169_checked,
    eleven_61390_slice_170_checked, eleven_61390_slice_171_checked,
    eleven_61390_slice_172_checked, eleven_61390_slice_173_checked,
    eleven_61390_slice_174_checked, eleven_61390_slice_175_checked,
    eleven_61390_slice_176_checked, eleven_61390_slice_177_checked,
    eleven_61390_slice_178_checked, eleven_61390_slice_179_checked,
    eleven_61390_slice_180_checked, eleven_61390_slice_181_checked,
    eleven_61390_slice_182_checked, eleven_61390_slice_183_checked,
    eleven_61390_slice_184_checked, eleven_61390_slice_185_checked,
    eleven_61390_slice_186_checked, eleven_61390_slice_187_checked,
    eleven_61390_slice_188_checked, eleven_61390_slice_189_checked,
    eleven_61390_slice_190_checked, eleven_61390_slice_191_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
