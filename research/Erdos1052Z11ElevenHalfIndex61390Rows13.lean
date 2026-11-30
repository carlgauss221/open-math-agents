import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_288_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 56309 rows = true := by
  refine ⟨[
    (56359, 14079605381), (56377, 17138609), (56393, 676717),
    (56417, 45359269)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_289_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 56437 rows = true := by
  refine ⟨[
    (56437, 225749), (56489, 96372493561), (56501, 4068073),
    (56503, 226013), (56509, 428790293), (56527, 7009349),
    (56531, 28324066117), (56533, 226133)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_290_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 56565 rows = true := by
  refine ⟨[
    (56569, 678829), (56599, 226397), (56629, 13440779893),
    (56633, 9287813), (56659, 679909), (56671, 148904865973),
    (56681, 1813793), (56687, 2213513977)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_291_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 56693 rows = true := by
  refine ⟨[
    (56701, 1587629), (56711, 335275433), (56737, 15109970893),
    (56747, 6809641), (56767, 944375813), (56779, 4996553),
    (56807, 2045053), (56813, 7806106201)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_292_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 56821 rows = true := by
  refine ⟨[
    (56827, 152750977), (56873, 2499227113), (56897, 6726590929),
    (56921, 11384201), (56929, 118867753), (56941, 1012183217)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_293_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 56949 rows = true := by
  refine ⟨[
    (56957, 13669681), (56963, 69722713), (56989, 12427249297),
    (56993, 119685301), (56999, 2317123349), (57037, 2281481),
    (57041, 456329), (57047, 7617143629), (57073, 33102341)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_294_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57077 rows = true := by
  refine ⟨[
    (57089, 3425341), (57107, 2055853), (57119, 685429),
    (57139, 685669), (57143, 685717), (57163, 864990517),
    (57179, 686149), (57191, 2058877), (57193, 228773)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_295_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57205 rows = true := by
  refine ⟨[
    (57221, 10070897), (57251, 687013), (57259, 229037),
    (57269, 56352697), (57271, 18097637), (57301, 2979653),
    (57329, 1146581), (57331, 138511697)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_296_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57333 rows = true := by
  refine ⟨[
    (57367, 11702869), (57383, 183420398393), (57397, 229589),
    (57427, 5053577), (57457, 1378969)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_297_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57461 rows = true := by
  refine ⟨[
    (57467, 202743577), (57493, 689917), (57503, 690037),
    (57527, 6212917), (57529, 230117), (57559, 176192703721)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_298_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57589 rows = true := by
  refine ⟨[
    (57593, 1842977), (57641, 5533537), (57679, 692149),
    (57689, 692269), (57697, 2307881), (57709, 997211521)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_299_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57717 rows = true := by
  refine ⟨[
    (57719, 2770513), (57727, 1334879149), (57731, 1847393),
    (57773, 19873913), (57781, 693373), (57787, 18954137),
    (57793, 1339179397), (57839, 505050149)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_300_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57845 rows = true := by
  refine ⟨[
    (57899, 694789), (57943, 927089), (57947, 46357601)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_301_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 57973 rows = true := by
  refine ⟨[
    (57973, 231893), (57991, 4407317), (58013, 29238553),
    (58043, 696517)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_302_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58101 rows = true := by
  refine ⟨[
    (58109, 1859489), (58111, 5811101), (58147, 131412221),
    (58151, 232310686357), (58153, 1395673), (58169, 115311200813),
    (58199, 62992502437), (58217, 4608690589)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_303_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58229 rows = true := by
  refine ⟨[
    (58229, 2794993), (58231, 9316961), (58243, 494133613),
    (58271, 116542001), (58321, 337561949), (58337, 882055441)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_304_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58357 rows = true := by
  refine ⟨[
    (58367, 1400809), (58369, 233477), (58379, 1167581),
    (58391, 1167821), (58417, 233669), (58427, 467417),
    (58439, 633946273), (58451, 1880485573), (58453, 10135750201),
    (58477, 1637357), (58481, 999323329)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_305_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58485 rows = true := by
  refine ⟨[
    (58511, 45229705133), (58543, 702517), (58549, 234197),
    (58579, 234317), (58601, 5391293)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_306_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58613 rows = true := by
  refine ⟨[
    (58657, 234629), (58661, 911357297), (58733, 105012254681)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_307_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58741 rows = true := by
  refine ⟨[
    (58757, 356067421), (58771, 2350841), (58787, 470297)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_308_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58869 rows = true := by
  refine ⟨[
    (58907, 74828383961), (58909, 14845069), (58913, 4948693),
    (58937, 1445606737), (58963, 943409), (58979, 66292397),
    (58991, 185609282401)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_309_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 58997 rows = true := by
  refine ⟨[
    (58997, 123185737), (59029, 10861337), (59051, 6849917),
    (59063, 2126269), (59093, 709117), (59107, 236429),
    (59113, 203112269), (59119, 236477), (59123, 2915709869)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_310_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 59125 rows = true := by
  refine ⟨[
    (59141, 709693), (59149, 27208541), (59159, 121157633),
    (59183, 94219337), (59197, 739725713), (59207, 52338989),
    (59209, 5015475973), (59219, 14686313), (59221, 184295753),
    (59239, 225728550809)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_311_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) 59253 rows = true := by
  refine ⟨[
    (59263, 4673717233), (59273, 51837794881), (59341, 4183065773),
    (59357, 474857), (59369, 2849713), (59377, 237509)], ?_⟩
  decide +kernel

theorem eleven_61390_block_12_checked {j : ℕ}
    (hLo : 288 ≤ j) (hHi : j < 312) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 12)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_288_checked, eleven_61390_slice_289_checked,
    eleven_61390_slice_290_checked, eleven_61390_slice_291_checked,
    eleven_61390_slice_292_checked, eleven_61390_slice_293_checked,
    eleven_61390_slice_294_checked, eleven_61390_slice_295_checked,
    eleven_61390_slice_296_checked, eleven_61390_slice_297_checked,
    eleven_61390_slice_298_checked, eleven_61390_slice_299_checked,
    eleven_61390_slice_300_checked, eleven_61390_slice_301_checked,
    eleven_61390_slice_302_checked, eleven_61390_slice_303_checked,
    eleven_61390_slice_304_checked, eleven_61390_slice_305_checked,
    eleven_61390_slice_306_checked, eleven_61390_slice_307_checked,
    eleven_61390_slice_308_checked, eleven_61390_slice_309_checked,
    eleven_61390_slice_310_checked, eleven_61390_slice_311_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
