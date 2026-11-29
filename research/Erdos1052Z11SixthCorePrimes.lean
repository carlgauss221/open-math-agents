import Erdos1052Z11ExtendedPurePrime
import Erdos1052Z11FifthCorePrimes
import Erdos1052Z11SixthSourcePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthCorePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_47 prime_53 from Erdos1052Z11Core46CandidatePrimes
open private prime_59 prime_61 prime_67 prime_71 from Erdos1052Z11Core46CandidatePrimes
open private prime_73 prime_79 prime_83 prime_89 from Erdos1052Z11Core46CandidatePrimes
open private prime_97 prime_101 prime_103 prime_107 from Erdos1052Z11Core46CandidatePrimes
open private prime_109 prime_113 prime_127 prime_131 from Erdos1052Z11Core46CandidatePrimes
open private prime_137 prime_139 prime_149 prime_151 from Erdos1052Z11Core46CandidatePrimes
open private prime_157 prime_163 prime_167 prime_179 from Erdos1052Z11Core46CandidatePrimes
open private prime_181 prime_191 prime_193 prime_197 from Erdos1052Z11Core46CandidatePrimes
open private prime_223 prime_229 prime_233 prime_239 from Erdos1052Z11Core46CandidatePrimes
open private prime_241 prime_251 prime_269 prime_313 from Erdos1052Z11Core46CandidatePrimes
open private prime_317 prime_337 prime_349 prime_383 from Erdos1052Z11Core46CandidatePrimes
open private prime_409 prime_419 prime_421 prime_431 from Erdos1052Z11Core46CandidatePrimes
open private prime_433 prime_439 prime_443 prime_463 from Erdos1052Z11Core46CandidatePrimes
open private prime_563 prime_599 prime_617 prime_619 from Erdos1052Z11Core46CandidatePrimes
open private prime_683 prime_829 prime_857 prime_947 from Erdos1052Z11Core46CandidatePrimes
open private prime_1069 prime_1103 prime_1181 prime_1499 from Erdos1052Z11Core46CandidatePrimes
open private prime_1549 prime_2741 prime_11593 prime_21893 from Erdos1052Z11Core46CandidatePrimes
open private prime_373 prime_449 prime_541 prime_613 from Erdos1052Z11FifthCorePrimes
open private prime_1483 prime_1973 prime_2153 prime_3911 from Erdos1052Z11FifthCorePrimes
open private prime_199 prime_389 prime_977 prime_1093 from Erdos1052Z11FifthSourcePrimes
open private prime_1789 from Erdos1052Z11FifthSourcePrimes
open private prime_173 prime_257 prime_271 prime_277 from Erdos1052Z11FourthHighCorePrimes
open private prime_293 prime_307 prime_331 prime_467 from Erdos1052Z11FourthHighCorePrimes
open private prime_547 prime_607 prime_787 prime_1223 from Erdos1052Z11FourthHighCorePrimes
open private prime_1297 prime_1759 prime_1823 prime_1867 from Erdos1052Z11FourthHighCorePrimes
open private prime_3469 prime_5077 prime_5849 from Erdos1052Z11FourthHighCorePrimes
open private prime_263 prime_509 prime_569 prime_577 from Erdos1052Z11SixthSourcePrimes
open private prime_647 prime_743 prime_773 prime_971 from Erdos1052Z11SixthSourcePrimes
open private prime_1049 prime_1097 prime_1553 prime_1567 from Erdos1052Z11SixthSourcePrimes
open private prime_1987 prime_3209 prime_5179 prime_6833 from Erdos1052Z11SixthSourcePrimes
open private prime_14081 from Erdos1052Z11SixthSourcePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1319 : Nat.Prime 1319 := by norm_num
private theorem prime_1487 : Nat.Prime 1487 := by norm_num
private theorem prime_1627 : Nat.Prime 1627 := by norm_num
private theorem prime_1709 : Nat.Prime 1709 := by norm_num
private theorem prime_1871 : Nat.Prime 1871 := by norm_num
private theorem prime_1931 : Nat.Prime 1931 := by norm_num
private theorem prime_2017 : Nat.Prime 2017 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by norm_num
private theorem prime_2207 : Nat.Prime 2207 := by norm_num
private theorem prime_2417 : Nat.Prime 2417 := by norm_num
private theorem prime_2677 : Nat.Prime 2677 := by norm_num
private theorem prime_2693 : Nat.Prime 2693 := by norm_num
private theorem prime_2803 : Nat.Prime 2803 := by norm_num
private theorem prime_2971 : Nat.Prime 2971 := by norm_num
private theorem prime_3319 : Nat.Prime 3319 := by norm_num
private theorem prime_3637 : Nat.Prime 3637 := by norm_num
private theorem prime_3797 : Nat.Prime 3797 := by norm_num
private theorem prime_3821 : Nat.Prime 3821 := by norm_num
private theorem prime_3881 : Nat.Prime 3881 := by norm_num
private theorem prime_3919 : Nat.Prime 3919 := by norm_num
private theorem prime_3967 : Nat.Prime 3967 := by norm_num
private theorem prime_4133 : Nat.Prime 4133 := by norm_num
private theorem prime_4139 : Nat.Prime 4139 := by norm_num
private theorem prime_4481 : Nat.Prime 4481 := by norm_num
private theorem prime_4679 : Nat.Prime 4679 := by norm_num
private theorem prime_4729 : Nat.Prime 4729 := by norm_num
private theorem prime_5009 : Nat.Prime 5009 := by norm_num
private theorem prime_5059 : Nat.Prime 5059 := by norm_num
private theorem prime_5119 : Nat.Prime 5119 := by norm_num
private theorem prime_5351 : Nat.Prime 5351 := by norm_num
private theorem prime_5381 : Nat.Prime 5381 := by norm_num
private theorem prime_5521 : Nat.Prime 5521 := by norm_num
private theorem prime_5693 : Nat.Prime 5693 := by norm_num
private theorem prime_5821 : Nat.Prime 5821 := by norm_num
private theorem prime_6047 : Nat.Prime 6047 := by norm_num
private theorem prime_6563 : Nat.Prime 6563 := by norm_num
private theorem prime_6599 : Nat.Prime 6599 := by norm_num
private theorem prime_6619 : Nat.Prime 6619 := by norm_num
private theorem prime_6673 : Nat.Prime 6673 := by norm_num
private theorem prime_6863 : Nat.Prime 6863 := by norm_num
private theorem prime_6899 : Nat.Prime 6899 := by norm_num
private theorem prime_7369 : Nat.Prime 7369 := by norm_num
private theorem prime_7573 : Nat.Prime 7573 := by norm_num
private theorem prime_8707 : Nat.Prime 8707 := by norm_num
private theorem prime_8941 : Nat.Prime 8941 := by norm_num
private theorem prime_9239 : Nat.Prime 9239 := by norm_num
private theorem prime_9241 : Nat.Prime 9241 := by norm_num
private theorem prime_9619 : Nat.Prime 9619 := by norm_num

private theorem prime_1571367447174874444857343 : Nat.Prime 1571367447174874444857343 :=
  Erdos1052Z11ExtendedPurePrime.extended_pure_prime

private theorem prime_8126233 : Nat.Prime 8126233 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 547, 619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_547
  · exact prime_619

private theorem prime_437861 : Nat.Prime 437861 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 5, 21893] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_21893

private theorem prime_488309592977 : Nat.Prime 488309592977 := by
  apply prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 2, 2, 2, 47, 1483, 437861] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_1483
  · exact prime_437861

private theorem prime_421899488332129 : Nat.Prime 421899488332129 := by
  apply prime_of_lucas_list (a := 7) (fuel := 49) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 3, 488309592977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_488309592977

private theorem prime_1254813997384964160260863 : Nat.Prime 1254813997384964160260863 := by
  apply prime_of_lucas_list (a := 3) (fuel := 81) (by decide +kernel)
    [2, 3, 61, 8126233, 421899488332129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_8126233
  · exact prime_421899488332129

private theorem prime_18127 : Nat.Prime 18127 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 19, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_53

private theorem prime_8447183 : Nat.Prime 8447183 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 233, 18127] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_233
  · exact prime_18127

private theorem prime_1377791971544535448930687 : Nat.Prime 1377791971544535448930687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 81) (by decide +kernel)
    [2, 3, 3, 7, 47, 101, 4139, 4679, 14081, 8447183] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_47
  · exact prime_101
  · exact prime_4139
  · exact prime_4679
  · exact prime_14081
  · exact prime_8447183

private theorem prime_75941 : Nat.Prime 75941 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 3797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_3797

private theorem prime_151883 : Nat.Prime 151883 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 75941] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_75941

private theorem prime_30529 : Nat.Prime 30529 := by
  apply prime_of_lucas_list (a := 13) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_53

private theorem prime_122117 : Nat.Prime 122117 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 30529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_30529

private theorem prime_10844966537 : Nat.Prime 10844966537 := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 17, 653, 122117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_653
  · exact prime_122117

private theorem prime_1631012930868015630123007 : Nat.Prime 1631012930868015630123007 := by
  apply prime_of_lucas_list (a := 5) (fuel := 81) (by decide +kernel)
    [2, 3, 7, 13, 647, 2803, 151883, 10844966537] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_647
  · exact prime_2803
  · exact prime_151883
  · exact prime_10844966537

private theorem prime_119549 : Nat.Prime 119549 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 11, 11, 13, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_13
  · exact prime_19

private theorem prime_16927 : Nat.Prime 16927 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 3, 7, 13, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_31

private theorem prime_417690653 : Nat.Prime 417690653 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 31, 199, 16927] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_199
  · exact prime_16927

private theorem prime_12646002210229 : Nat.Prime 12646002210229 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 2, 3, 3, 29, 29, 417690653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_29
  · exact prime_29
  · exact prime_417690653

private theorem prime_303504053045497 : Nat.Prime 303504053045497 := by
  apply prime_of_lucas_list (a := 5) (fuel := 49) (by decide +kernel)
    [2, 2, 2, 3, 12646002210229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_12646002210229

private theorem prime_1686099172564303536038911 : Nat.Prime 1686099172564303536038911 := by
  apply prime_of_lucas_list (a := 3) (fuel := 81) (by decide +kernel)
    [2, 3, 5, 1549, 119549, 303504053045497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1549
  · exact prime_119549
  · exact prime_303504053045497

private theorem prime_516283 : Nat.Prime 516283 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 13, 6619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_6619

private theorem prime_144559241 : Nat.Prime 144559241 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 5, 7, 516283] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_516283

private theorem prime_44607517 : Nat.Prime 44607517 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 19, 179, 1093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_179
  · exact prime_1093

private theorem prime_1605870613 : Nat.Prime 1605870613 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 3, 3, 44607517] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_44607517

private theorem prime_507455113709 : Nat.Prime 507455113709 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 2, 79, 1605870613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_79
  · exact prime_1605870613

private theorem prime_1725364309386117604118881 : Nat.Prime 1725364309386117604118881 := by
  apply prime_of_lucas_list (a := 11) (fuel := 81) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 5, 7, 7, 144559241, 507455113709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_144559241
  · exact prime_507455113709

private theorem prime_545483 : Nat.Prime 545483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 7, 47, 829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_47
  · exact prime_829

private theorem prime_2901047 : Nat.Prime 2901047 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 157, 9239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_157
  · exact prime_9239

private theorem prime_67141831769 : Nat.Prime 67141831769 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 11, 263, 2901047] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_263
  · exact prime_2901047

private theorem prime_1725369245707127747109217 : Nat.Prime 1725369245707127747109217 := by
  apply prime_of_lucas_list (a := 5) (fuel := 81) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 97, 5059, 545483, 67141831769] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_97
  · exact prime_5059
  · exact prime_545483
  · exact prime_67141831769

private theorem prime_330787 : Nat.Prime 330787 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 3, 17, 23, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_23
  · exact prime_47

private theorem prime_91121 : Nat.Prime 91121 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 5, 17, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_67

private theorem prime_8747617 : Nat.Prime 8747617 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 91121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_91121

private theorem prime_12703 : Nat.Prime 12703 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 29, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_73

private theorem prime_9226620803 : Nat.Prime 9226620803 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 7, 29, 1789, 12703] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29
  · exact prime_1789
  · exact prime_12703

private theorem prime_18453241607 : Nat.Prime 18453241607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 35) (by decide +kernel)
    [2, 9226620803] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_9226620803

private theorem prime_2242643034364510981495027 : Nat.Prime 2242643034364510981495027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 81) (by decide +kernel)
    [2, 3, 7, 330787, 8747617, 18453241607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_330787
  · exact prime_8747617
  · exact prime_18453241607

private theorem prime_2238161 : Nat.Prime 2238161 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 2, 5, 101, 277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_101
  · exact prime_277

private theorem prime_2820517811 : Nat.Prime 2820517811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 5, 11, 5009, 5119] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_5009
  · exact prime_5119

private theorem prime_628979447079520752157 : Nat.Prime 628979447079520752157 := by
  apply prime_of_lucas_list (a := 2) (fuel := 70) (by decide +kernel)
    [2, 2, 3, 19, 19, 23, 2238161, 2820517811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_19
  · exact prime_23
  · exact prime_2238161
  · exact prime_2820517811

private theorem prime_2509627993847287801106431 : Nat.Prime 2509627993847287801106431 := by
  apply prime_of_lucas_list (a := 12) (fuel := 82) (by decide +kernel)
    [2, 3, 5, 7, 19, 628979447079520752157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_628979447079520752157

private theorem prime_4847957 : Nat.Prime 4847957 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 47, 107, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_107
  · exact prime_241

private theorem prime_29087743 : Nat.Prime 29087743 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 3, 4847957] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4847957

private theorem prime_146807 : Nat.Prime 146807 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 11, 6673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_6673

private theorem prime_17099 : Nat.Prime 17099 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 83, 103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_83
  · exact prime_103

private theorem prime_30265231 : Nat.Prime 30265231 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 3, 5, 59, 17099] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_59
  · exact prime_17099

private theorem prime_222157388370851 : Nat.Prime 222157388370851 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 5, 5, 146807, 30265231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_146807
  · exact prime_30265231

private theorem prime_3450738447869656377342463 : Nat.Prime 3450738447869656377342463 := by
  apply prime_of_lucas_list (a := 5) (fuel := 82) (by decide +kernel)
    [2, 3, 89, 29087743, 222157388370851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_89
  · exact prime_29087743
  · exact prime_222157388370851

private theorem prime_34159 : Nat.Prime 34159 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 5693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5693

private theorem prime_3478801 : Nat.Prime 3478801 := by
  apply prime_of_lucas_list (a := 11) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 5, 13, 223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_13
  · exact prime_223

private theorem prime_20503829 : Nat.Prime 20503829 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 743, 6899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_743
  · exact prime_6899

private theorem prime_369068923 : Nat.Prime 369068923 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 20503829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_20503829

private theorem prime_1476275693 : Nat.Prime 1476275693 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 369068923] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_369068923

private theorem prime_534109613136745673 : Nat.Prime 534109613136745673 := by
  apply prime_of_lucas_list (a := 5) (fuel := 59) (by decide +kernel)
    [2, 2, 2, 13, 3478801, 1476275693] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_3478801
  · exact prime_1476275693

private theorem prime_3831376557779000043241471 : Nat.Prime 3831376557779000043241471 := by
  apply prime_of_lucas_list (a := 30) (fuel := 82) (by decide +kernel)
    [2, 3, 5, 7, 34159, 534109613136745673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_34159
  · exact prime_534109613136745673

private theorem prime_11981 : Nat.Prime 11981 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 5, 599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_599

private theorem prime_108217 : Nat.Prime 108217 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 3, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_167

private theorem prime_6434699 : Nat.Prime 6434699 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 829, 3881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_829
  · exact prime_3881

private theorem prime_3268492487653 : Nat.Prime 3268492487653 := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide +kernel)
    [2, 2, 3, 7, 6047, 6434699] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_6047
  · exact prime_6434699

private theorem prime_3991967090097243002645503 : Nat.Prime 3991967090097243002645503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 82) (by decide +kernel)
    [2, 3, 157, 11981, 108217, 3268492487653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_157
  · exact prime_11981
  · exact prime_108217
  · exact prime_3268492487653

private theorem prime_46933 : Nat.Prime 46933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 3911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3911

private theorem prime_3749077 : Nat.Prime 3749077 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 3, 223, 467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_223
  · exact prime_467

private theorem prime_14996309 : Nat.Prime 14996309 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 3749077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3749077

private theorem prime_1019749013 : Nat.Prime 1019749013 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 17, 14996309] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_14996309

private theorem prime_4351706402159323605860023 : Nat.Prime 4351706402159323605860023 := by
  apply prime_of_lucas_list (a := 3) (fuel := 82) (by decide +kernel)
    [2, 3, 11, 11, 233, 683, 787, 46933, 1019749013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_11
  · exact prime_233
  · exact prime_683
  · exact prime_787
  · exact prime_46933
  · exact prime_1019749013

private theorem prime_24421 : Nat.Prime 24421 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 5, 11, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_37

private theorem prime_2460138433 : Nat.Prime 2460138433 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 1867, 6863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1867
  · exact prime_6863

private theorem prime_4571237672707195751309311 : Nat.Prime 4571237672707195751309311 := by
  apply prime_of_lucas_list (a := 12) (fuel := 82) (by decide +kernel)
    [2, 3, 5, 17, 17, 757, 11593, 24421, 2460138433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_17
  · exact prime_757
  · exact prime_11593
  · exact prime_24421
  · exact prime_2460138433

private theorem prime_65053 : Nat.Prime 65053 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 3, 13, 139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_139

private theorem prime_260213 : Nat.Prime 260213 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 65053] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_65053

private theorem prime_520427 : Nat.Prime 520427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 260213] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_260213

private theorem prime_3122563 : Nat.Prime 3122563 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 520427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_520427

private theorem prime_8930530181 : Nat.Prime 8930530181 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 5, 11, 13, 3122563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_13
  · exact prime_3122563

private theorem prime_53583181087 : Nat.Prime 53583181087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 3, 8930530181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_8930530181

private theorem prime_162119 : Nat.Prime 162119 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 11, 7369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_7369

private theorem prime_136179961 : Nat.Prime 136179961 := by
  apply prime_of_lucas_list (a := 13) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 3, 5, 7, 162119] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_162119

private theorem prime_14218549728011 : Nat.Prime 14218549728011 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 5, 53, 197, 136179961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_53
  · exact prime_197
  · exact prime_136179961

private theorem prime_4571250749223168055967743 : Nat.Prime 4571250749223168055967743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 82) (by decide +kernel)
    [2, 3, 53583181087, 14218549728011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53583181087
  · exact prime_14218549728011

private theorem prime_17159 : Nat.Prime 17159 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 23, 373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_373

private theorem prime_34319 : Nat.Prime 34319 := by
  apply prime_of_lucas_list (a := 19) (fuel := 16) (by decide +kernel)
    [2, 17159] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_17159

private theorem prime_455992483 : Nat.Prime 455992483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 11, 2153, 3209] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_2153
  · exact prime_3209

private theorem prime_36929 : Nat.Prime 36929 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_577

private theorem prime_73859 : Nat.Prime 73859 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 36929] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_36929

private theorem prime_49027604201 : Nat.Prime 49027604201 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 5, 5, 3319, 73859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_3319
  · exact prime_73859

private theorem prime_4603458474050112194084863 : Nat.Prime 4603458474050112194084863 := by
  apply prime_of_lucas_list (a := 3) (fuel := 82) (by decide +kernel)
    [2, 3, 34319, 455992483, 49027604201] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_34319
  · exact prime_455992483
  · exact prime_49027604201

private theorem prime_10253 : Nat.Prime 10253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 11, 233] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_233

private theorem prime_20507 : Nat.Prime 20507 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 10253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_10253

private theorem prime_5767681 : Nat.Prime 5767681 := by
  apply prime_of_lucas_list (a := 14) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_751

private theorem prime_1007210133031 : Nat.Prime 1007210133031 := by
  apply prime_of_lucas_list (a := 6) (fuel := 40) (by decide +kernel)
    [2, 3, 5, 5821, 5767681] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5821
  · exact prime_5767681

private theorem prime_126908476761907 : Nat.Prime 126908476761907 := by
  apply prime_of_lucas_list (a := 3) (fuel := 47) (by decide +kernel)
    [2, 3, 3, 7, 1007210133031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_1007210133031

private theorem prime_265456237561555538599 : Nat.Prime 265456237561555538599 := by
  apply prime_of_lucas_list (a := 3) (fuel := 68) (by decide +kernel)
    [2, 3, 17, 20507, 126908476761907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_20507
  · exact prime_126908476761907

private theorem prime_4744764790175243696918527 : Nat.Prime 4744764790175243696918527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 82) (by decide +kernel)
    [2, 3, 3, 3, 331, 265456237561555538599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_331
  · exact prime_265456237561555538599

private theorem prime_440087 : Nat.Prime 440087 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 293, 751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_293
  · exact prime_751

private theorem prime_138883 : Nat.Prime 138883 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 79, 293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_293

private theorem prime_5555321 : Nat.Prime 5555321 := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 5, 138883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_138883

private theorem prime_2095752503260082941 : Nat.Prime 2095752503260082941 := by
  apply prime_of_lucas_list (a := 14) (fuel := 61) (by decide +kernel)
    [2, 2, 3, 5, 7, 13, 157, 440087, 5555321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_157
  · exact prime_440087
  · exact prime_5555321

private theorem prime_5019255989722787800875007 : Nat.Prime 5019255989722787800875007 := by
  apply prime_of_lucas_list (a := 6) (fuel := 83) (by decide +kernel)
    [2, 3, 7, 127, 449, 2095752503260082941] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_127
  · exact prime_449
  · exact prime_2095752503260082941

private theorem prime_436999 : Nat.Prime 436999 := by
  apply prime_of_lucas_list (a := 15) (fuel := 19) (by decide +kernel)
    [2, 3, 173, 421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_173
  · exact prime_421

private theorem prime_78659821 : Nat.Prime 78659821 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 3, 3, 5, 436999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_436999

private theorem prime_16231 : Nat.Prime 16231 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 5, 541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_541

private theorem prime_36282322933 : Nat.Prime 36282322933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 2, 3, 109, 1709, 16231] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_109
  · exact prime_1709
  · exact prime_16231

private theorem prime_11021997487718291422967 : Nat.Prime 11021997487718291422967 := by
  apply prime_of_lucas_list (a := 5) (fuel := 74) (by decide +kernel)
    [2, 1931, 78659821, 36282322933] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_1931
  · exact prime_78659821
  · exact prime_36282322933

private theorem prime_5488954748883709128637567 : Nat.Prime 5488954748883709128637567 := by
  apply prime_of_lucas_list (a := 5) (fuel := 83) (by decide +kernel)
    [2, 3, 83, 11021997487718291422967] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_11021997487718291422967

private theorem prime_13487 : Nat.Prime 13487 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 11, 613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_613

private theorem prime_52453 : Nat.Prime 52453 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 3, 31, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_47

private theorem prime_65356439 : Nat.Prime 65356439 := by
  apply prime_of_lucas_list (a := 11) (fuel := 26) (by decide +kernel)
    [2, 7, 89, 52453] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_89
  · exact prime_52453

private theorem prime_14593 : Nat.Prime 14593 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19

private theorem prime_321047 : Nat.Prime 321047 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 11, 14593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_14593

private theorem prime_91861178111 : Nat.Prime 91861178111 := by
  apply prime_of_lucas_list (a := 29) (fuel := 37) (by decide +kernel)
    [2, 5, 13, 31, 71, 321047] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_31
  · exact prime_71
  · exact prime_321047

private theorem prime_971665976116658455848277 : Nat.Prime 971665976116658455848277 := by
  apply prime_of_lucas_list (a := 2) (fuel := 80) (by decide +kernel)
    [2, 2, 3, 13487, 65356439, 91861178111] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13487
  · exact prime_65356439
  · exact prime_91861178111

private theorem prime_5829995856699950735089663 : Nat.Prime 5829995856699950735089663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 971665976116658455848277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_971665976116658455848277

private theorem prime_11491 : Nat.Prime 11491 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 5, 383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_383

private theorem prime_68947 : Nat.Prime 68947 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 11491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11491

private theorem prime_17021 : Nat.Prime 17021 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 5, 23, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_37

private theorem prime_1005056009 : Nat.Prime 1005056009 := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 11, 11, 61, 17021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_61
  · exact prime_17021

private theorem prime_35340754292786731 : Nat.Prime 35340754292786731 := by
  apply prime_of_lucas_list (a := 2) (fuel := 55) (by decide +kernel)
    [2, 3, 5, 17, 68947, 1005056009] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_68947
  · exact prime_1005056009

private theorem prime_2332489783323924247 : Nat.Prime 2332489783323924247 := by
  apply prime_of_lucas_list (a := 5) (fuel := 62) (by decide +kernel)
    [2, 3, 11, 35340754292786731] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_35340754292786731

private theorem prime_5941733159264131500474367 : Nat.Prime 5941733159264131500474367 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 3, 137, 1033, 2332489783323924247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_137
  · exact prime_1033
  · exact prime_2332489783323924247

private theorem prime_26933633 : Nat.Prime 26933633 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 11, 11, 37, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_37
  · exact prime_47

private theorem prime_19699 : Nat.Prime 19699 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 3, 7, 7, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_67

private theorem prime_196991 : Nat.Prime 196991 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 5, 19699] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19699

private theorem prime_89039933 : Nat.Prime 89039933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 113, 196991] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_113
  · exact prime_196991

private theorem prime_30629736953 : Nat.Prime 30629736953 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 43, 89039933] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_43
  · exact prime_89039933

private theorem prime_61259473907 : Nat.Prime 61259473907 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 30629736953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_30629736953

private theorem prime_8016244302962432260748287 : Nat.Prime 8016244302962432260748287 := by
  apply prime_of_lucas_list (a := 5) (fuel := 83) (by decide +kernel)
    [2, 3, 3, 31, 8707, 26933633, 61259473907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_8707
  · exact prime_26933633
  · exact prime_61259473907

private theorem prime_18481 : Nat.Prime 18481 := by
  apply prime_of_lucas_list (a := 13) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 7, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11

private theorem prime_5120382823 : Nat.Prime 5120382823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 3, 61, 757, 18481] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_757
  · exact prime_18481

private theorem prime_101051 : Nat.Prime 101051 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 5, 5, 43, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_43
  · exact prime_47

private theorem prime_267401 : Nat.Prime 267401 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 5, 5, 7, 191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_191

private theorem prime_23778601836881 : Nat.Prime 23778601836881 := by
  apply prime_of_lucas_list (a := 7) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 2, 5, 11, 101051, 267401] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_101051
  · exact prime_267401

private theorem prime_1461066532806260643540757 : Nat.Prime 1461066532806260643540757 := by
  apply prime_of_lucas_list (a := 2) (fuel := 81) (by decide +kernel)
    [2, 2, 3, 5120382823, 23778601836881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5120382823
  · exact prime_23778601836881

private theorem prime_8766399196837563861244543 : Nat.Prime 8766399196837563861244543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 1461066532806260643540757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1461066532806260643540757

private theorem prime_11031983 : Nat.Prime 11031983 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 13, 13, 127, 257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_13
  · exact prime_127
  · exact prime_257

private theorem prime_137909 : Nat.Prime 137909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 23, 1499] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_1499

private theorem prime_77338871 : Nat.Prime 77338871 := by
  apply prime_of_lucas_list (a := 11) (fuel := 27) (by decide +kernel)
    [2, 5, 7, 743, 1487] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_743
  · exact prime_1487

private theorem prime_746600845251731 : Nat.Prime 746600845251731 := by
  apply prime_of_lucas_list (a := 6) (fuel := 50) (by decide +kernel)
    [2, 5, 7, 137909, 77338871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_137909
  · exact prime_77338871

private theorem prime_9142501494189027094956031 : Nat.Prime 9142501494189027094956031 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 5, 37, 11031983, 746600845251731] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_11031983
  · exact prime_746600845251731

private theorem prime_22720961 : Nat.Prime 22720961 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 19, 37, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_37
  · exact prime_101

private theorem prime_14296884631 : Nat.Prime 14296884631 := by
  apply prime_of_lucas_list (a := 6) (fuel := 34) (by decide +kernel)
    [2, 3, 5, 7, 269, 337, 751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_269
  · exact prime_337
  · exact prime_751

private theorem prime_10099 : Nat.Prime 10099 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 3, 3, 3, 11, 17] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_17

private theorem prime_302971 : Nat.Prime 302971 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 5, 10099] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_10099

private theorem prime_10038511966094325575989423 : Nat.Prime 10038511966094325575989423 := by
  apply prime_of_lucas_list (a := 5) (fuel := 84) (by decide +kernel)
    [2, 3, 17, 302971, 22720961, 14296884631] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_302971
  · exact prime_22720961
  · exact prime_14296884631

private theorem prime_25741 : Nat.Prime 25741 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 5, 11, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_13

private theorem prime_270719 : Nat.Prime 270719 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 7, 61, 317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_61
  · exact prime_317

private theorem prime_541439 : Nat.Prime 541439 := by
  apply prime_of_lucas_list (a := 13) (fuel := 20) (by decide +kernel)
    [2, 270719] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_270719

private theorem prime_6497269 : Nat.Prime 6497269 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 541439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_541439

private theorem prime_2365005917 : Nat.Prime 2365005917 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 7, 13, 6497269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_6497269

private theorem prime_11233557110137749323644927 : Nat.Prime 11233557110137749323644927 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 3, 509, 3967, 5077, 25741, 2365005917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_509
  · exact prime_3967
  · exact prime_5077
  · exact prime_25741
  · exact prime_2365005917

private theorem prime_34392121 : Nat.Prime 34392121 := by
  apply prime_of_lucas_list (a := 19) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 5, 7, 7, 5849] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_5849

private theorem prime_814663897 : Nat.Prime 814663897 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 3, 43, 191, 4133] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_191
  · exact prime_4133

private theorem prime_1276388888139894443573 : Nat.Prime 1276388888139894443573 := by
  apply prime_of_lucas_list (a := 2) (fuel := 71) (by decide +kernel)
    [2, 2, 7, 1627, 34392121, 814663897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_1627
  · exact prime_34392121
  · exact prime_814663897

private theorem prime_12751124992517545491294271 : Nat.Prime 12751124992517545491294271 := by
  apply prime_of_lucas_list (a := 15) (fuel := 84) (by decide +kernel)
    [2, 3, 3, 3, 5, 37, 1276388888139894443573] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_1276388888139894443573

private theorem prime_55399 : Nat.Prime 55399 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 3, 7, 1319] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1319

private theorem prime_664789 : Nat.Prime 664789 := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 55399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_55399

private theorem prime_70393 : Nat.Prime 70393 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 3, 7, 419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_419

private theorem prime_166409053 : Nat.Prime 166409053 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 197, 70393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_197
  · exact prime_70393

private theorem prime_1664090531 : Nat.Prime 1664090531 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 5, 166409053] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_166409053

private theorem prime_13275228960155509 : Nat.Prime 13275228960155509 := by
  apply prime_of_lucas_list (a := 10) (fuel := 54) (by decide +kernel)
    [2, 2, 3, 664789, 1664090531] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_664789
  · exact prime_1664090531

private theorem prime_310669164914482448054531 : Nat.Prime 310669164914482448054531 := by
  apply prime_of_lucas_list (a := 10) (fuel := 79) (by decide +kernel)
    [2, 5, 11, 79, 2693, 13275228960155509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_79
  · exact prime_2693
  · exact prime_13275228960155509

private theorem prime_13048104926408262818290303 : Nat.Prime 13048104926408262818290303 := by
  apply prime_of_lucas_list (a := 5) (fuel := 84) (by decide +kernel)
    [2, 3, 7, 310669164914482448054531] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_310669164914482448054531

private theorem prime_22066021 : Nat.Prime 22066021 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 5, 53, 257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_53
  · exact prime_257

private theorem prime_13127 : Nat.Prime 13127 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 6563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_6563

private theorem prime_341303 : Nat.Prime 341303 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 13, 13127] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_13127

private theorem prime_83648245884973643249 : Nat.Prime 83648245884973643249 := by
  apply prime_of_lucas_list (a := 3) (fuel := 67) (by decide +kernel)
    [2, 2, 2, 2, 443, 1567, 341303, 22066021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_443
  · exact prime_1567
  · exact prime_341303
  · exact prime_22066021

private theorem prime_14601470505189229218258943 : Nat.Prime 14601470505189229218258943 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 47, 619, 83648245884973643249] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_619
  · exact prime_83648245884973643249

private theorem prime_31147 : Nat.Prime 31147 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 29, 179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_179

private theorem prime_10816107221 : Nat.Prime 10816107221 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 5, 97, 179, 31147] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_97
  · exact prime_179
  · exact prime_31147

private theorem prime_38219 : Nat.Prime 38219 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 97, 197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_197

private theorem prime_1452323 : Nat.Prime 1452323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 19, 38219] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_38219

private theorem prime_456029423 : Nat.Prime 456029423 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 157, 1452323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_157
  · exact prime_1452323

private theorem prime_44999159343949 : Nat.Prime 44999159343949 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 3, 2741, 456029423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2741
  · exact prime_456029423

private theorem prime_14601471969570492046671871 : Nat.Prime 14601471969570492046671871 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 5, 10816107221, 44999159343949] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_10816107221
  · exact prime_44999159343949

private theorem prime_41669 : Nat.Prime 41669 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 11, 947] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_947

private theorem prime_3016918939 : Nat.Prime 3016918939 := by
  apply prime_of_lucas_list (a := 10) (fuel := 32) (by decide +kernel)
    [2, 3, 11, 1097, 41669] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_1097
  · exact prime_41669

private theorem prime_1772273 : Nat.Prime 1772273 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 257, 431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_257
  · exact prime_431

private theorem prime_42534553 : Nat.Prime 42534553 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 1772273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1772273

private theorem prime_167841346139 : Nat.Prime 167841346139 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 1973, 42534553] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_1973
  · exact prime_42534553

private theorem prime_16032488606509182822907903 : Nat.Prime 16032488606509182822907903 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 3, 1759, 3016918939, 167841346139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1759
  · exact prime_3016918939
  · exact prime_167841346139

private theorem prime_1169191 : Nat.Prime 1169191 := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 5, 11, 1181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_1181

private theorem prime_35075731 : Nat.Prime 35075731 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 3, 5, 1169191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1169191

private theorem prime_25523 : Nat.Prime 25523 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 7, 1823] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1823

private theorem prime_11731 : Nat.Prime 11731 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 5, 17, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_23

private theorem prime_777202213 : Nat.Prime 777202213 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 3, 5521, 11731] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5521
  · exact prime_11731

private theorem prime_77640186570509687 : Nat.Prime 77640186570509687 := by
  apply prime_of_lucas_list (a := 5) (fuel := 57) (by decide +kernel)
    [2, 19, 103, 25523, 777202213] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_103
  · exact prime_25523
  · exact prime_777202213

private theorem prime_16339717793622061884637183 : Nat.Prime 16339717793622061884637183 := by
  apply prime_of_lucas_list (a := 5) (fuel := 84) (by decide +kernel)
    [2, 3, 35075731, 77640186570509687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_35075731
  · exact prime_77640186570509687

private theorem prime_2510891 : Nat.Prime 2510891 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 5, 257, 977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_257
  · exact prime_977

private theorem prime_96029371 : Nat.Prime 96029371 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 3, 3, 5, 23, 23, 2017] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_23
  · exact prime_2017

private theorem prime_459353 : Nat.Prime 459353 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 67, 857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_67
  · exact prime_857

private theorem prime_20211533 : Nat.Prime 20211533 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 11, 459353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_459353

private theorem prime_40423067 : Nat.Prime 40423067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 20211533] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_20211533

private theorem prime_565922939 : Nat.Prime 565922939 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 7, 40423067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_40423067

private theorem prime_18830780822963431883669503 : Nat.Prime 18830780822963431883669503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 23, 2510891, 96029371, 565922939] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_2510891
  · exact prime_96029371
  · exact prime_565922939

private theorem prime_149759 : Nat.Prime 149759 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 7, 19, 563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_563

private theorem prime_17827 : Nat.Prime 17827 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 2971] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2971

private theorem prime_106963 : Nat.Prime 106963 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 17827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17827

private theorem prime_4088471 : Nat.Prime 4088471 := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide +kernel)
    [2, 5, 107, 3821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_107
  · exact prime_3821

private theorem prime_49061653 : Nat.Prime 49061653 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 4088471] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4088471

private theorem prime_19479097012963031910017641 : Nat.Prime 19479097012963031910017641 := by
  apply prime_of_lucas_list (a := 17) (fuel := 85) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 11, 11, 569, 106963, 149759, 49061653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_11
  · exact prime_569
  · exact prime_106963
  · exact prime_149759
  · exact prime_49061653

private theorem prime_1350331 : Nat.Prime 1350331 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 5, 19, 23, 103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_23
  · exact prime_103

private theorem prime_30293 : Nat.Prime 30293 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 7573] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7573

private theorem prime_14722399 : Nat.Prime 14722399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 30293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_30293

private theorem prime_21911 : Nat.Prime 21911 := by
  apply prime_of_lucas_list (a := 13) (fuel := 15) (by decide +kernel)
    [2, 5, 7, 313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_313

private theorem prime_14549 : Nat.Prime 14549 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3637] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3637

private theorem prime_168317497393 : Nat.Prime 168317497393 := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 2, 3, 11, 14549, 21911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_14549
  · exact prime_21911

private theorem prime_20077023960127395231432703 : Nat.Prime 20077023960127395231432703 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 1350331, 14722399, 168317497393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1350331
  · exact prime_14722399
  · exact prime_168317497393

private theorem prime_52571 : Nat.Prime 52571 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 5, 7, 751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_751

private theorem prime_99779759 : Nat.Prime 99779759 := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide +kernel)
    [2, 13, 73, 52571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_73
  · exact prime_52571

private theorem prime_17863 : Nat.Prime 17863 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 3, 13, 229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_229

private theorem prime_71453 : Nat.Prime 71453 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 17863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17863

private theorem prime_3397590151 : Nat.Prime 3397590151 := by
  apply prime_of_lucas_list (a := 12) (fuel := 32) (by decide +kernel)
    [2, 3, 5, 5, 317, 71453] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_317
  · exact prime_71453

private theorem prime_9292284011927444422691 : Nat.Prime 9292284011927444422691 := by
  apply prime_of_lucas_list (a := 2) (fuel := 73) (by decide +kernel)
    [2, 5, 2741, 99779759, 3397590151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2741
  · exact prime_99779759
  · exact prime_3397590151

private theorem prime_23137787189699336612500591 : Nat.Prime 23137787189699336612500591 := by
  apply prime_of_lucas_list (a := 6) (fuel := 85) (by decide +kernel)
    [2, 3, 5, 83, 9292284011927444422691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_83
  · exact prime_9292284011927444422691

private theorem prime_62351 : Nat.Prime 62351 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 5, 5, 29, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_29
  · exact prime_43

private theorem prime_122929 : Nat.Prime 122929 := by
  apply prime_of_lucas_list (a := 19) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 3, 13, 197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_197

private theorem prime_2609501 : Nat.Prime 2609501 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 5, 5, 5, 17, 307] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_17
  · exact prime_307

private theorem prime_160621 : Nat.Prime 160621 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 5, 2677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2677

private theorem prime_23766864597505683662305483 : Nat.Prime 23766864597505683662305483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 3, 137, 62351, 122929, 160621, 2609501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_137
  · exact prime_62351
  · exact prime_122929
  · exact prime_160621
  · exact prime_2609501

private theorem prime_37273 : Nat.Prime 37273 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 1553] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1553

private theorem prime_16027391 : Nat.Prime 16027391 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 5, 43, 37273] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_37273

private theorem prime_15137 : Nat.Prime 15137 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 11, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_43

private theorem prime_37993871 : Nat.Prime 37993871 := by
  apply prime_of_lucas_list (a := 13) (fuel := 26) (by decide +kernel)
    [2, 5, 251, 15137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_251
  · exact prime_15137

private theorem prime_8534939847705782977 : Nat.Prime 8534939847705782977 := by
  apply prime_of_lucas_list (a := 5) (fuel := 63) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 73, 16027391, 37993871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_16027391
  · exact prime_37993871

private theorem prime_29202859994955285037481983 : Nat.Prime 29202859994955285037481983 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 433, 439, 8534939847705782977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_433
  · exact prime_439
  · exact prime_8534939847705782977

private theorem prime_406547 : Nat.Prime 406547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 7, 71, 409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_71
  · exact prime_409

private theorem prime_10570223 : Nat.Prime 10570223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 13, 406547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_406547

private theorem prime_147983123 : Nat.Prime 147983123 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 7, 10570223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_10570223

private theorem prime_6040373 : Nat.Prime 6040373 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 13, 17, 6833] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_17
  · exact prime_6833

private theorem prime_37631523791 : Nat.Prime 37631523791 := by
  apply prime_of_lucas_list (a := 11) (fuel := 36) (by decide +kernel)
    [2, 5, 7, 89, 6040373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_89
  · exact prime_6040373

private theorem prime_32909782966851204869084521 : Nat.Prime 32909782966851204869084521 := by
  apply prime_of_lucas_list (a := 21) (fuel := 85) (by decide +kernel)
    [2, 2, 2, 3, 5, 11, 11, 11, 37, 147983123, 37631523791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_11
  · exact prime_11
  · exact prime_37
  · exact prime_147983123
  · exact prime_37631523791

private theorem prime_14407 : Nat.Prime 14407 := by
  apply prime_of_lucas_list (a := 19) (fuel := 14) (by decide +kernel)
    [2, 3, 7, 7, 7, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_7

private theorem prime_8674453 : Nat.Prime 8674453 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 41, 653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_41
  · exact prime_653

private theorem prime_1873283 : Nat.Prime 1873283 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 239, 3919] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_239
  · exact prime_3919

private theorem prime_15014727733419877 : Nat.Prime 15014727733419877 := by
  apply prime_of_lucas_list (a := 2) (fuel := 54) (by decide +kernel)
    [2, 2, 3, 7, 11, 1873283, 8674453] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_1873283
  · exact prime_8674453

private theorem prime_34813654710003973467766783 : Nat.Prime 34813654710003973467766783 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 8941, 14407, 15014727733419877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_8941
  · exact prime_14407
  · exact prime_15014727733419877

private theorem prime_25969 : Nat.Prime 25969 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_541

private theorem prime_18313 : Nat.Prime 18313 := by
  apply prime_of_lucas_list (a := 10) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 7, 109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_109

private theorem prime_342410613841 : Nat.Prime 342410613841 := by
  apply prime_of_lucas_list (a := 17) (fuel := 39) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 5, 18313, 25969] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_18313
  · exact prime_25969

private theorem prime_310969 : Nat.Prime 310969 := by
  apply prime_of_lucas_list (a := 22) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_617

private theorem prime_57218297 : Nat.Prime 57218297 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 23, 310969] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_310969

private theorem prime_282543950587 : Nat.Prime 282543950587 := by
  apply prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 3, 823, 57218297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_823
  · exact prime_57218297

private theorem prime_36570005976756108379824127 : Nat.Prime 36570005976756108379824127 := by
  apply prime_of_lucas_list (a := 5) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 3, 7, 282543950587, 342410613841] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_282543950587
  · exact prime_342410613841

private theorem prime_12707003 : Nat.Prime 12707003 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 7, 11, 109, 757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_109
  · exact prime_757

private theorem prime_29917 : Nat.Prime 29917 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 3, 277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_277

private theorem prime_2991701 : Nat.Prime 2991701 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 5, 5, 29917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_29917

private theorem prime_77681 : Nat.Prime 77681 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 5, 971] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_971

private theorem prime_20973871 : Nat.Prime 20973871 := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide +kernel)
    [2, 3, 3, 3, 5, 77681] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_77681

private theorem prime_64431731713 : Nat.Prime 64431731713 := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 20973871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_20973871

private theorem prime_44089343087818259057983903 : Nat.Prime 44089343087818259057983903 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 2991701, 12707003, 64431731713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2991701
  · exact prime_12707003
  · exact prime_64431731713

private theorem prime_30881 : Nat.Prime 30881 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 5, 193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_193

private theorem prime_7596727 : Nat.Prime 7596727 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 3, 41, 30881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_30881

private theorem prime_18329 : Nat.Prime 18329 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 29, 79] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_79

private theorem prime_1246373 : Nat.Prime 1246373 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 17, 18329] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_18329

private theorem prime_285593909221 : Nat.Prime 285593909221 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 2, 3, 3, 5, 19, 67, 1246373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_67
  · exact prime_1246373

private theorem prime_47533865212625286581977087 : Nat.Prime 47533865212625286581977087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 3, 7, 149, 389, 7596727, 285593909221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_149
  · exact prime_389
  · exact prime_7596727
  · exact prime_285593909221

private theorem prime_93337957 : Nat.Prime 93337957 := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide +kernel)
    [2, 2, 3, 3, 17, 19, 23, 349] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_19
  · exact prime_23
  · exact prime_349

private theorem prime_224000269 : Nat.Prime 224000269 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 3469, 5381] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3469
  · exact prime_5381

private theorem prime_1712981 : Nat.Prime 1712981 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 5, 41, 2089] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_41
  · exact prime_2089

private theorem prime_133612519 : Nat.Prime 133612519 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 3, 13, 1712981] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_1712981

private theorem prime_50283614423194285887193087 : Nat.Prime 50283614423194285887193087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 93337957, 133612519, 224000269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_93337957
  · exact prime_133612519
  · exact prime_224000269

private theorem prime_147517 : Nat.Prime 147517 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 19, 647] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_647

private theorem prime_12391429 : Nat.Prime 12391429 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 3, 7, 147517] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_147517

private theorem prime_12768121 : Nat.Prime 12768121 := by
  apply prime_of_lucas_list (a := 31) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 29, 1223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_1223

private theorem prime_16272050909789 : Nat.Prime 16272050909789 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 2, 37, 79, 109, 12768121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_37
  · exact prime_79
  · exact prime_109
  · exact prime_12768121

private theorem prime_55211815162542928411664383 : Nat.Prime 55211815162542928411664383 := by
  apply prime_of_lucas_list (a := 5) (fuel := 86) (by decide +kernel)
    [2, 3, 47, 971, 12391429, 16272050909789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_971
  · exact prime_12391429
  · exact prime_16272050909789

private theorem prime_83412941 : Nat.Prime 83412941 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 5, 13, 31, 79, 131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_31
  · exact prime_79
  · exact prime_131

private theorem prime_148331 : Nat.Prime 148331 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 5, 7, 13, 163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_163

private theorem prime_296663 : Nat.Prime 296663 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 148331] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_148331

private theorem prime_4153283 : Nat.Prime 4153283 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 7, 296663] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_296663

private theorem prime_77031082080979292657 : Nat.Prime 77031082080979292657 := by
  apply prime_of_lucas_list (a := 3) (fuel := 67) (by decide +kernel)
    [2, 2, 2, 2, 13, 1069, 4153283, 83412941] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_1069
  · exact prime_4153283
  · exact prime_83412941

private theorem prime_57949404614371588155763903 : Nat.Prime 57949404614371588155763903 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 19, 6599, 77031082080979292657] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_6599
  · exact prime_77031082080979292657

private theorem prime_4346347969 : Nat.Prime 4346347969 := by
  apply prime_of_lucas_list (a := 11) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 37, 109, 1871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_37
  · exact prime_109
  · exact prime_1871

private theorem prime_671519 : Nat.Prime 671519 := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide +kernel)
    [2, 71, 4729] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_4729

private theorem prime_355905071 : Nat.Prime 355905071 := by
  apply prime_of_lucas_list (a := 7) (fuel := 29) (by decide +kernel)
    [2, 5, 53, 671519] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_53
  · exact prime_671519

private theorem prime_3093774564995301599 : Nat.Prime 3093774564995301599 := by
  apply prime_of_lucas_list (a := 11) (fuel := 62) (by decide +kernel)
    [2, 355905071, 4346347969] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_355905071
  · exact prime_4346347969

private theorem prime_1544010072152205169012931 : Nat.Prime 1544010072152205169012931 := by
  apply prime_of_lucas_list (a := 6) (fuel := 81) (by decide +kernel)
    [2, 5, 11, 13, 349, 3093774564995301599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_13
  · exact prime_349
  · exact prime_3093774564995301599

private theorem prime_64848423030392617098543103 : Nat.Prime 64848423030392617098543103 := by
  apply prime_of_lucas_list (a := 6) (fuel := 86) (by decide +kernel)
    [2, 3, 7, 1544010072152205169012931] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1544010072152205169012931

private theorem prime_7622227693151 : Nat.Prime 7622227693151 := by
  apply prime_of_lucas_list (a := 11) (fuel := 43) (by decide +kernel)
    [2, 5, 5, 7, 23, 79, 1297, 9241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_79
  · exact prime_1297
  · exact prime_9241

private theorem prime_381111384657551 : Nat.Prime 381111384657551 := by
  apply prime_of_lucas_list (a := 7) (fuel := 49) (by decide +kernel)
    [2, 5, 5, 7622227693151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7622227693151

private theorem prime_8837973010208607691 : Nat.Prime 8837973010208607691 := by
  apply prime_of_lucas_list (a := 2) (fuel := 63) (by decide +kernel)
    [2, 3, 5, 773, 381111384657551] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_773
  · exact prime_381111384657551

private theorem prime_67839944983386884709023743 : Nat.Prime 67839944983386884709023743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 7, 19, 9619, 8837973010208607691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_9619
  · exact prime_8837973010208607691

private theorem prime_97553 : Nat.Prime 97553 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 7, 13, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_67

private theorem prime_1263908521 : Nat.Prime 1263908521 := by
  apply prime_of_lucas_list (a := 19) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 7, 17, 163, 181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_163
  · exact prime_181

private theorem prime_67559 : Nat.Prime 67559 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 17, 1987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_1987

private theorem prime_1024660749242869 : Nat.Prime 1024660749242869 := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide +kernel)
    [2, 2, 3, 67559, 1263908521] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_67559
  · exact prime_1263908521

private theorem prime_8330491891344524971 : Nat.Prime 8330491891344524971 := by
  apply prime_of_lucas_list (a := 2) (fuel := 63) (by decide +kernel)
    [2, 3, 5, 271, 1024660749242869] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_271
  · exact prime_1024660749242869

private theorem prime_73139802792869920004636671 : Nat.Prime 73139802792869920004636671 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 5, 97553, 8330491891344524971] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_97553
  · exact prime_8330491891344524971

private theorem prime_20441 : Nat.Prime 20441 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 5, 7, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_73

private theorem prime_48341 : Nat.Prime 48341 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 5, 2417] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_2417

private theorem prime_1256867 : Nat.Prime 1256867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 13, 48341] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_48341

private theorem prime_7203491 : Nat.Prime 7203491 := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide +kernel)
    [2, 5, 7, 7, 61, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_61
  · exact prime_241

private theorem prime_14406983 : Nat.Prime 14406983 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 7203491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7203491

private theorem prime_518651389 : Nat.Prime 518651389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 3, 3, 14406983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_14406983

private theorem prime_75916245853132440301534207 : Nat.Prime 75916245853132440301534207 := by
  apply prime_of_lucas_list (a := 7) (fuel := 86) (by decide +kernel)
    [2, 3, 29, 137, 239, 20441, 1256867, 518651389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_137
  · exact prime_239
  · exact prime_20441
  · exact prime_1256867
  · exact prime_518651389

private theorem prime_39709 : Nat.Prime 39709 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 3, 1103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1103

private theorem prime_182107 : Nat.Prime 182107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 67, 151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_67
  · exact prime_151

private theorem prime_10776679 : Nat.Prime 10776679 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 3, 11, 269, 607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_269
  · exact prime_607

private theorem prime_43106717 : Nat.Prime 43106717 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 10776679] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_10776679

private theorem prime_84954017586173066574036991 : Nat.Prime 84954017586173066574036991 := by
  apply prime_of_lucas_list (a := 6) (fuel := 87) (by decide +kernel)
    [2, 3, 5, 7, 463, 2803, 39709, 182107, 43106717] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_463
  · exact prime_2803
  · exact prime_39709
  · exact prime_182107
  · exact prime_43106717

private theorem prime_24181 : Nat.Prime 24181 := by
  apply prime_of_lucas_list (a := 17) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 5, 13, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_31

private theorem prime_33661273 : Nat.Prime 33661273 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 313, 4481] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_313
  · exact prime_4481

private theorem prime_108991 : Nat.Prime 108991 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 5, 7, 173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_173

private theorem prime_214930253 : Nat.Prime 214930253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 17, 29, 108991] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_29
  · exact prime_108991

private theorem prime_18401468540849 : Nat.Prime 18401468540849 := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 2, 5351, 214930253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5351
  · exact prime_214930253

private theorem prime_89868713992021607878971823 : Nat.Prime 89868713992021607878971823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 24181, 33661273, 18401468540849] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_24181
  · exact prime_33661273
  · exact prime_18401468540849

private theorem prime_50933147 : Nat.Prime 50933147 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 11, 1049, 2207] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1049
  · exact prime_2207

private theorem prime_12973 : Nat.Prime 12973 := by
  apply prime_of_lucas_list (a := 14) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 23, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_47

private theorem prime_58108381 : Nat.Prime 58108381 := by
  apply prime_of_lucas_list (a := 10) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 5, 11, 17, 5179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_17
  · exact prime_5179

private theorem prime_6581023433204491 : Nat.Prime 6581023433204491 := by
  apply prime_of_lucas_list (a := 2) (fuel := 53) (by decide +kernel)
    [2, 3, 3, 5, 97, 12973, 58108381] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_97
  · exact prime_12973
  · exact prime_58108381

private theorem prime_90501903162139235714057791 : Nat.Prime 90501903162139235714057791 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 3, 5, 50933147, 6581023433204491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_50933147
  · exact prime_6581023433204491

private def newCorePrimes : Finset ℕ :=
  {1254813997384964160260863, 1377791971544535448930687, 1571367447174874444857343, 1631012930868015630123007,
    1686099172564303536038911, 1725364309386117604118881, 1725369245707127747109217, 2242643034364510981495027,
    2509627993847287801106431, 3450738447869656377342463, 3831376557779000043241471, 3991967090097243002645503,
    4351706402159323605860023, 4571237672707195751309311, 4571250749223168055967743, 4603458474050112194084863,
    4744764790175243696918527, 5019255989722787800875007, 5488954748883709128637567, 5829995856699950735089663,
    5941733159264131500474367, 8016244302962432260748287, 8766399196837563861244543, 9142501494189027094956031,
    10038511966094325575989423, 11233557110137749323644927, 12751124992517545491294271, 13048104926408262818290303,
    14601470505189229218258943, 14601471969570492046671871, 16032488606509182822907903, 16339717793622061884637183,
    18830780822963431883669503, 19479097012963031910017641, 20077023960127395231432703, 23137787189699336612500591,
    23766864597505683662305483, 29202859994955285037481983, 32909782966851204869084521, 34813654710003973467766783,
    36570005976756108379824127, 44089343087818259057983903, 47533865212625286581977087, 50283614423194285887193087,
    55211815162542928411664383, 57949404614371588155763903, 64848423030392617098543103, 67839944983386884709023743,
    73139802792869920004636671, 75916245853132440301534207, 84954017586173066574036991, 89868713992021607878971823,
    90501903162139235714057791}

private theorem prime_of_mem_newCorePrimes {p : ℕ} (hp : p ∈ newCorePrimes) : p.Prime := by
  simp only [newCorePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact prime_1254813997384964160260863
  · exact prime_1377791971544535448930687
  · exact prime_1571367447174874444857343
  · exact prime_1631012930868015630123007
  · exact prime_1686099172564303536038911
  · exact prime_1725364309386117604118881
  · exact prime_1725369245707127747109217
  · exact prime_2242643034364510981495027
  · exact prime_2509627993847287801106431
  · exact prime_3450738447869656377342463
  · exact prime_3831376557779000043241471
  · exact prime_3991967090097243002645503
  · exact prime_4351706402159323605860023
  · exact prime_4571237672707195751309311
  · exact prime_4571250749223168055967743
  · exact prime_4603458474050112194084863
  · exact prime_4744764790175243696918527
  · exact prime_5019255989722787800875007
  · exact prime_5488954748883709128637567
  · exact prime_5829995856699950735089663
  · exact prime_5941733159264131500474367
  · exact prime_8016244302962432260748287
  · exact prime_8766399196837563861244543
  · exact prime_9142501494189027094956031
  · exact prime_10038511966094325575989423
  · exact prime_11233557110137749323644927
  · exact prime_12751124992517545491294271
  · exact prime_13048104926408262818290303
  · exact prime_14601470505189229218258943
  · exact prime_14601471969570492046671871
  · exact prime_16032488606509182822907903
  · exact prime_16339717793622061884637183
  · exact prime_18830780822963431883669503
  · exact prime_19479097012963031910017641
  · exact prime_20077023960127395231432703
  · exact prime_23137787189699336612500591
  · exact prime_23766864597505683662305483
  · exact prime_29202859994955285037481983
  · exact prime_32909782966851204869084521
  · exact prime_34813654710003973467766783
  · exact prime_36570005976756108379824127
  · exact prime_44089343087818259057983903
  · exact prime_47533865212625286581977087
  · exact prime_50283614423194285887193087
  · exact prime_55211815162542928411664383
  · exact prime_57949404614371588155763903
  · exact prime_64848423030392617098543103
  · exact prime_67839944983386884709023743
  · exact prime_73139802792869920004636671
  · exact prime_75916245853132440301534207
  · exact prime_84954017586173066574036991
  · exact prime_89868713992021607878971823
  · exact prime_90501903162139235714057791

/-- The union of the supported candidates in the two sixth-prime windows. -/
def sixthCorePrimes : Finset ℕ :=
  {177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303,
    342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207,
    498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303,
    842465452428012702013, 891203123142730227457, 921302829984080986111, 935394667426513682431,
    942757631008264484863, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511,
    1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671,
    1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983,
    3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 5185181805469602894847,
    6493253910922105192447, 6586324892829310687651, 7542082625862726303871, 8439961874473915773151,
    9803234355525965987071, 9803234355530954362111, 10884592478940280645777, 10953302443211727306751,
    10970302006087645134847, 11514279657385052751871, 13479447061990845223993, 17383762203182467708417,
    17856397159012483403551, 18505519322966204489971, 19606468684492554823507, 27869410607018449829887,
    28518499930082815921663, 30168330516741023596543, 39212932150208625594367, 43881208024350580539391,
    45363262387468670484607, 45546842034530097485311, 45546842632128360292351, 52312028114205820387327,
    60336654983836014215167, 71425588636049933614207, 87762156118087246450687, 96363567882850084585471,
    101141889185838745468927, 103892062574753683079167, 107835577906855462346497, 114073671855294082177663,
    148273919618275713844207, 156608692452209862791167, 165925815675259499577343, 228147346695684972445471,
    241345950371531281301503, 249497943131077687665343, 264999785091355018394623, 296547835363798594927867,
    313703467884924846486031, 331851631195988541304831, 331851635704416170934271, 371358322303947430166527,
    407753232717003907530751, 415567061348713106505727, 442706750321874050220031, 456295952696918576534533,
    540157559966330609481727, 560660694985880372854783, 593095678509320931910591, 627406998753661823172607,
    658515961526949865406407, 742716643947270102843391, 742716644607516903211183, 753362440862735168443087,
    785683723539058710806527, 836992449827293126197247, 884853459267654991628287, 1159193297435673647611903,
    1176923785993362137022463, 1176923801435214492729343, 1184353236669837087358207, 1254813997384964160260863,
    1377791971544535448930687, 1571367447174874444857343, 1631012930868015630123007, 1686099172564303536038911,
    1725364309386117604118881, 1725369245707127747109217, 2242643034364510981495027, 2509627993847287801106431,
    3450738447869656377342463, 3831376557779000043241471, 3991967090097243002645503, 4351706402159323605860023,
    4571237672707195751309311, 4571250749223168055967743, 4603458474050112194084863, 4744764790175243696918527,
    5019255989722787800875007, 5488954748883709128637567, 5829995856699950735089663, 5941733159264131500474367,
    8016244302962432260748287, 8766399196837563861244543, 9142501494189027094956031, 10038511966094325575989423,
    11233557110137749323644927, 12751124992517545491294271, 13048104926408262818290303, 14601470505189229218258943,
    14601471969570492046671871, 16032488606509182822907903, 16339717793622061884637183, 18830780822963431883669503,
    19479097012963031910017641, 20077023960127395231432703, 23137787189699336612500591, 23766864597505683662305483,
    29202859994955285037481983, 32909782966851204869084521, 34813654710003973467766783, 36570005976756108379824127,
    44089343087818259057983903, 47533865212625286581977087, 50283614423194285887193087, 55211815162542928411664383,
    57949404614371588155763903, 64848423030392617098543103, 67839944983386884709023743, 73139802792869920004636671,
    75916245853132440301534207, 84954017586173066574036991, 89868713992021607878971823, 90501903162139235714057791}

/-- Every supported candidate in the two windows is prime. -/
theorem prime_of_mem_sixthCorePrimes {p : ℕ} (hp : p ∈ sixthCorePrimes) : p.Prime := by
  have covered : sixthCorePrimes ⊆ (Erdos1052Z11FifthCorePrimes.fifthCorePrimes ∪
      Erdos1052Z11SixthSourcePrimes.sixthSourcePrimes) ∪ newCorePrimes := by decide +kernel
  rcases Finset.mem_union.mp (covered hp) with hOld | hNew
  · rcases Finset.mem_union.mp hOld with hFifth | hSource
    · exact Erdos1052Z11FifthCorePrimes.prime_of_mem_fifthCorePrimes hFifth
    · exact Erdos1052Z11SixthSourcePrimes.prime_of_mem_sixthSourcePrimes hSource
  · exact prime_of_mem_newCorePrimes hNew

end OMA.Erdos1052Z11SixthCorePrimes
