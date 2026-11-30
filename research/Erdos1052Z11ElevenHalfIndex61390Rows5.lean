import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel
import Erdos1052Z11ElevenHalfIndexWitnessCheck
import Erdos1052Z11ElevenHalfIndex61390Data
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve (indexSliceCheckFor)
open OMA.Erdos1052Z11ElevenHalfIndexWitnessCheck (elevenWitnessValidFor)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private theorem eleven_61390_slice_96_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 31733 rows = true := by
  refine ⟨[
    (31751, 635021), (31769, 5337193), (31771, 112850593),
    (31793, 3687989), (31799, 9539701), (31817, 5345257),
    (31859, 254873)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_97_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 31861 rows = true := by
  refine ⟨[
    (31873, 889001717), (31891, 388177253), (31973, 70468493),
    (31981, 10745617)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_98_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 31989 rows = true := by
  refine ⟨[
    (31991, 13436221), (32003, 768073), (32027, 13707557),
    (32051, 163331897), (32059, 128237), (32063, 21033329),
    (32077, 153328061), (32083, 1002144589)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_99_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 32117 rows = true := by
  refine ⟨[
    (32119, 128477), (32143, 66311137573), (32173, 8493673),
    (32189, 643781), (32203, 23865514489), (32213, 76151533),
    (32237, 4513181)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_100_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 32245 rows = true := by
  refine ⟨[
    (32251, 51988613), (32261, 7783675993), (32299, 129197),
    (32309, 6941007089), (32323, 129293), (32369, 847031993)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_101_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 32373 rows = true := by
  refine ⟨[
    (32377, 129509), (32401, 518417), (32429, 389149),
    (32479, 129917), (32491, 2249676841)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_102_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 32501 rows = true := by
  refine ⟨[
    (32507, 1806739061), (32531, 289135529), (32533, 1171189),
    (32537, 93659186129), (32561, 260489), (32563, 130253),
    (32569, 390829), (32573, 2297829713), (32587, 130349),
    (32603, 8868017), (32611, 521777), (32621, 14924759921)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_103_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 32629 rows = true := by
  refine ⟨[
    (32647, 130589), (32653, 1306121), (32687, 56875381),
    (32693, 3138529), (32707, 130829), (32719, 17799137),
    (32749, 41656729)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_104_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 32757 rows = true := by
  refine ⟨[
    (32771, 26610053), (32783, 1049057), (32789, 129844441),
    (32803, 393637), (32831, 45756170729), (32833, 393997),
    (32839, 131357), (32843, 18392081), (32869, 920333)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_105_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 32885 rows = true := by
  refine ⟨[
    (32887, 100634221), (32911, 3839923837), (32917, 1235309177),
    (32939, 15810721), (32941, 395293), (32969, 791257),
    (32971, 4005976501), (32983, 131933), (32993, 4953964937),
    (32999, 5411837)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_106_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33013 rows = true := by
  refine ⟨[
    (33013, 18355229), (33023, 792553), (33029, 238469381),
    (33049, 3304901), (33053, 1147335737), (33071, 661421),
    (33083, 34803317), (33091, 35473553), (33107, 4767409),
    (33113, 662261)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_107_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33141 rows = true := by
  refine ⟨[
    (33149, 265193), (33151, 577357817), (33161, 16243451597),
    (33181, 2236133953), (33211, 845419217), (33223, 132893),
    (33247, 132989)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_108_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33269 rows = true := by
  refine ⟨[
    (33289, 133157), (33311, 3063546049), (33331, 933269),
    (33343, 12403597), (33349, 44020681), (33353, 9205429),
    (33359, 410982881)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_109_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33397 rows = true := by
  refine ⟨[
    (33403, 400837), (33409, 801817), (33427, 48805960453),
    (33457, 11241553), (33469, 133877), (33479, 267833),
    (33487, 133949), (33493, 401917), (33521, 157146449)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_110_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33525 rows = true := by
  refine ⟨[
    (33529, 804697), (33563, 8040889289), (33581, 486252881),
    (33587, 119445985493), (33617, 268937)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_111_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33653 rows = true := by
  refine ⟨[
    (33739, 809737), (33751, 451993393), (33757, 1620337),
    (33767, 675341), (33769, 135077)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_112_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33781 rows = true := by
  refine ⟨[
    (33791, 8473836653), (33809, 11224589), (33811, 4057321),
    (33827, 242742553), (33851, 32824366873), (33871, 1636375753)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_113_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 33909 rows = true := by
  refine ⟨[
    (33937, 4208189), (33941, 51318793), (33967, 6114061),
    (33997, 111102197), (34031, 26952553), (34033, 136133)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_114_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 34037 rows = true := by
  refine ⟨[
    (34061, 681221), (34127, 4777781), (34147, 9151397)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_115_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 34165 rows = true := by
  refine ⟨[
    (34211, 376047313), (34217, 821209), (34259, 11845665913),
    (34261, 34286079053), (34267, 222050161), (34273, 2056381)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_116_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 34293 rows = true := by
  refine ⟨[
    (34301, 83767020917), (34313, 67054464601), (34319, 27180649),
    (34327, 26363137), (34337, 274697), (34351, 412212001),
    (34367, 91966093), (34369, 137477), (34381, 4675817)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_117_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 34421 rows = true := by
  refine ⟨[
    (34421, 17572884289), (34429, 2203457), (34469, 413629),
    (34483, 526072649), (34513, 414157), (34519, 7563803281),
    (34537, 2901109)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_118_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 34549 rows = true := by
  refine ⟨[
    (34589, 415069), (34607, 692141), (34613, 6785532521),
    (34631, 692621), (34651, 38125109261)], ?_⟩
  decide +kernel

private theorem eleven_61390_slice_119_checked :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) 34677 rows = true := by
  refine ⟨[
    (34693, 23924154029), (34703, 123542681), (34721, 4444289),
    (34747, 38777653), (34757, 39622981), (34759, 973253),
    (34763, 71333677)], ?_⟩
  decide +kernel

theorem eleven_61390_block_4_checked {j : ℕ}
    (hLo : 96 ≤ j) (hHi : j < 120) :
    ∃ rows, indexSliceCheckFor 61390 (extraElevenSurvivorBlock 4)
      (elevenWitnessValidFor 17) (19445 + 128 * j) rows = true := by
  interval_cases j
  exacts [
    eleven_61390_slice_96_checked, eleven_61390_slice_97_checked,
    eleven_61390_slice_98_checked, eleven_61390_slice_99_checked,
    eleven_61390_slice_100_checked, eleven_61390_slice_101_checked,
    eleven_61390_slice_102_checked, eleven_61390_slice_103_checked,
    eleven_61390_slice_104_checked, eleven_61390_slice_105_checked,
    eleven_61390_slice_106_checked, eleven_61390_slice_107_checked,
    eleven_61390_slice_108_checked, eleven_61390_slice_109_checked,
    eleven_61390_slice_110_checked, eleven_61390_slice_111_checked,
    eleven_61390_slice_112_checked, eleven_61390_slice_113_checked,
    eleven_61390_slice_114_checked, eleven_61390_slice_115_checked,
    eleven_61390_slice_116_checked, eleven_61390_slice_117_checked,
    eleven_61390_slice_118_checked, eleven_61390_slice_119_checked]

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
