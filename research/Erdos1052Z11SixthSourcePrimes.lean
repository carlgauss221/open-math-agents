import Erdos1052Z11FifthCorePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthSourcePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_47 prime_53 from Erdos1052Z11Core46CandidatePrimes
open private prime_59 prime_61 prime_67 prime_71 from Erdos1052Z11Core46CandidatePrimes
open private prime_73 prime_79 prime_83 prime_89 from Erdos1052Z11Core46CandidatePrimes
open private prime_97 prime_101 prime_113 prime_127 from Erdos1052Z11Core46CandidatePrimes
open private prime_131 prime_137 prime_139 prime_149 from Erdos1052Z11Core46CandidatePrimes
open private prime_151 prime_157 prime_163 prime_167 from Erdos1052Z11Core46CandidatePrimes
open private prime_181 prime_193 prime_197 prime_227 from Erdos1052Z11Core46CandidatePrimes
open private prime_239 prime_241 prime_251 prime_269 from Erdos1052Z11Core46CandidatePrimes
open private prime_281 prime_311 prime_317 prime_349 from Erdos1052Z11Core46CandidatePrimes
open private prime_359 prime_367 prime_383 prime_409 from Erdos1052Z11Core46CandidatePrimes
open private prime_421 prime_433 prime_439 prime_463 from Erdos1052Z11Core46CandidatePrimes
open private prime_499 prime_563 prime_617 prime_619 from Erdos1052Z11Core46CandidatePrimes
open private prime_643 prime_709 prime_859 prime_919 from Erdos1052Z11Core46CandidatePrimes
open private prime_1063 prime_1069 prime_1117 prime_1409 from Erdos1052Z11Core46CandidatePrimes
open private prime_2161 prime_7193 from Erdos1052Z11Core46CandidatePrimes
open private prime_373 prime_541 prime_1153 prime_1663 from Erdos1052Z11FifthCorePrimes
open private prime_1901 prime_1973 prime_2029 prime_3109 from Erdos1052Z11FifthCorePrimes
open private prime_9473 prime_9839 prime_18287 prime_194771 from Erdos1052Z11FifthCorePrimes
open private prime_62714177 prime_214594871 prime_6310385609462899 prime_38303231731981055737 from Erdos1052Z11FifthCorePrimes
open private prime_199 prime_379 prime_479 prime_677 from Erdos1052Z11FifthSourcePrimes
open private prime_701 prime_1303 prime_1789 prime_2039 from Erdos1052Z11FifthSourcePrimes
open private prime_2903 prime_18749 prime_319819 prime_206667947 from Erdos1052Z11FifthSourcePrimes
open private prime_37334247421 prime_202821614261393 from Erdos1052Z11FifthSourcePrimes
open private prime_173 prime_257 prime_271 prime_277 from Erdos1052Z11FourthHighCorePrimes
open private prime_293 prime_307 prime_491 prime_503 from Erdos1052Z11FourthHighCorePrimes
open private prime_547 prime_607 prime_787 prime_887 from Erdos1052Z11FourthHighCorePrimes
open private prime_1237 prime_1297 prime_1759 prime_1951 from Erdos1052Z11FourthHighCorePrimes
open private prime_2617 prime_4423 prime_5077 prime_85447 from Erdos1052Z11FourthHighCorePrimes
open private prime_1536428917 prime_4872376796015887 prime_144076765221992514913 from Erdos1052Z11FourthHighCorePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_967 : Nat.Prime 967 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1019 : Nat.Prime 1019 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1031 : Nat.Prime 1031 := by norm_num
private theorem prime_1039 : Nat.Prime 1039 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1097 : Nat.Prime 1097 := by norm_num
private theorem prime_1151 : Nat.Prime 1151 := by norm_num
private theorem prime_1163 : Nat.Prime 1163 := by norm_num
private theorem prime_1201 : Nat.Prime 1201 := by norm_num
private theorem prime_1213 : Nat.Prime 1213 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1259 : Nat.Prime 1259 := by norm_num
private theorem prime_1277 : Nat.Prime 1277 := by norm_num
private theorem prime_1361 : Nat.Prime 1361 := by norm_num
private theorem prime_1367 : Nat.Prime 1367 := by norm_num
private theorem prime_1453 : Nat.Prime 1453 := by norm_num
private theorem prime_1493 : Nat.Prime 1493 := by norm_num
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
private theorem prime_1553 : Nat.Prime 1553 := by norm_num
private theorem prime_1567 : Nat.Prime 1567 := by norm_num
private theorem prime_1601 : Nat.Prime 1601 := by norm_num
private theorem prime_1697 : Nat.Prime 1697 := by norm_num
private theorem prime_1741 : Nat.Prime 1741 := by norm_num
private theorem prime_1753 : Nat.Prime 1753 := by norm_num
private theorem prime_1783 : Nat.Prime 1783 := by norm_num
private theorem prime_1811 : Nat.Prime 1811 := by norm_num
private theorem prime_1877 : Nat.Prime 1877 := by norm_num
private theorem prime_1913 : Nat.Prime 1913 := by norm_num
private theorem prime_1987 : Nat.Prime 1987 := by norm_num
private theorem prime_1997 : Nat.Prime 1997 := by norm_num
private theorem prime_2179 : Nat.Prime 2179 := by norm_num
private theorem prime_2273 : Nat.Prime 2273 := by norm_num
private theorem prime_2297 : Nat.Prime 2297 := by norm_num
private theorem prime_2377 : Nat.Prime 2377 := by norm_num
private theorem prime_2389 : Nat.Prime 2389 := by norm_num
private theorem prime_2437 : Nat.Prime 2437 := by norm_num
private theorem prime_2579 : Nat.Prime 2579 := by norm_num
private theorem prime_2609 : Nat.Prime 2609 := by norm_num
private theorem prime_2633 : Nat.Prime 2633 := by norm_num
private theorem prime_2671 : Nat.Prime 2671 := by norm_num
private theorem prime_2777 : Nat.Prime 2777 := by norm_num
private theorem prime_2833 : Nat.Prime 2833 := by norm_num
private theorem prime_2953 : Nat.Prime 2953 := by norm_num
private theorem prime_3023 : Nat.Prime 3023 := by norm_num
private theorem prime_3037 : Nat.Prime 3037 := by norm_num
private theorem prime_3137 : Nat.Prime 3137 := by norm_num
private theorem prime_3167 : Nat.Prime 3167 := by norm_num
private theorem prime_3191 : Nat.Prime 3191 := by norm_num
private theorem prime_3209 : Nat.Prime 3209 := by norm_num
private theorem prime_3529 : Nat.Prime 3529 := by norm_num
private theorem prime_3533 : Nat.Prime 3533 := by norm_num
private theorem prime_3571 : Nat.Prime 3571 := by norm_num
private theorem prime_3863 : Nat.Prime 3863 := by norm_num
private theorem prime_4057 : Nat.Prime 4057 := by norm_num
private theorem prime_4289 : Nat.Prime 4289 := by norm_num
private theorem prime_4363 : Nat.Prime 4363 := by norm_num
private theorem prime_4373 : Nat.Prime 4373 := by norm_num
private theorem prime_4517 : Nat.Prime 4517 := by norm_num
private theorem prime_4519 : Nat.Prime 4519 := by norm_num
private theorem prime_4957 : Nat.Prime 4957 := by norm_num
private theorem prime_4973 : Nat.Prime 4973 := by norm_num
private theorem prime_5171 : Nat.Prime 5171 := by norm_num
private theorem prime_5179 : Nat.Prime 5179 := by norm_num
private theorem prime_5237 : Nat.Prime 5237 := by norm_num
private theorem prime_5507 : Nat.Prime 5507 := by norm_num
private theorem prime_5519 : Nat.Prime 5519 := by norm_num
private theorem prime_5527 : Nat.Prime 5527 := by norm_num
private theorem prime_5737 : Nat.Prime 5737 := by norm_num
private theorem prime_5981 : Nat.Prime 5981 := by norm_num
private theorem prime_6011 : Nat.Prime 6011 := by norm_num
private theorem prime_6053 : Nat.Prime 6053 := by norm_num
private theorem prime_6257 : Nat.Prime 6257 := by norm_num
private theorem prime_6367 : Nat.Prime 6367 := by norm_num
private theorem prime_6637 : Nat.Prime 6637 := by norm_num
private theorem prime_6833 : Nat.Prime 6833 := by norm_num
private theorem prime_6857 : Nat.Prime 6857 := by norm_num
private theorem prime_6907 : Nat.Prime 6907 := by norm_num
private theorem prime_7211 : Nat.Prime 7211 := by norm_num
private theorem prime_7307 : Nat.Prime 7307 := by norm_num
private theorem prime_7489 : Nat.Prime 7489 := by norm_num
private theorem prime_7559 : Nat.Prime 7559 := by norm_num
private theorem prime_8039 : Nat.Prime 8039 := by norm_num
private theorem prime_8753 : Nat.Prime 8753 := by norm_num
private theorem prime_8821 : Nat.Prime 8821 := by norm_num
private theorem prime_9137 : Nat.Prime 9137 := by norm_num
private theorem prime_9319 : Nat.Prime 9319 := by norm_num
private theorem prime_9719 : Nat.Prime 9719 := by norm_num
private theorem prime_9907 : Nat.Prime 9907 := by norm_num

private theorem prime_1149339649797187947661 : Nat.Prime 1149339649797187947661 :=
  Erdos1052Z11SuppliesFirstSieve.q_prime_of_mem_pairCandidates (b := 0) (p := 574669824898593973831) (by decide +kernel)

private theorem prime_17520646718308761651703 : Nat.Prime 17520646718308761651703 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_35041293895100411982967 : Nat.Prime 35041293895100411982967 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_53917788955420250865421 : Nat.Prime 53917788955420250865421 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_57036999860165631842623 : Nat.Prime 57036999860165631842623 :=
  Erdos1052Z11FourthHighSourcePrime.high_source_prime

private theorem prime_60336660955433136406351 : Nat.Prime 60336660955433136406351 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_87762416054060474957647 : Nat.Prime 87762416054060474957647 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_114073999773451109268991 : Nat.Prime 114073999773451109268991 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_117926762237962366222207 : Nat.Prime 117926762237962366222207 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_239461034749679768948911 : Nat.Prime 239461034749679768948911 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_255308116139494302809983 : Nat.Prime 255308116139494302809983 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_271981677421906042716751 : Nat.Prime 271981677421906042716751 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_371358321973635051420991 : Nat.Prime 371358321973635051420991 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_571404709088399468910847 : Nat.Prime 571404709088399468910847 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_791219425227363033347071 : Nat.Prime 791219425227363033347071 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_855944496988117465063423 : Nat.Prime 855944496988117465063423 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_1186191341455798014309631 : Nat.Prime 1186191341455798014309631 :=
  Erdos1052Z11FifthSourcePrimes.prime_of_mem_fifthSourcePrimes (by decide +kernel)

private theorem prime_217733 : Nat.Prime 217733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 29, 1877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_1877

private theorem prime_63142571 : Nat.Prime 63142571 := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide +kernel)
    [2, 5, 29, 217733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_217733

private theorem prime_210643616857 : Nat.Prime 210643616857 := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 3, 139, 63142571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_139
  · exact prime_63142571

private theorem prime_89312893547369 : Nat.Prime 89312893547369 := by
  apply prime_of_lucas_list (a := 3) (fuel := 47) (by decide +kernel)
    [2, 2, 2, 53, 210643616857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_53
  · exact prime_210643616857

private theorem prime_9194717198377503581287 : Nat.Prime 9194717198377503581287 := by
  apply prime_of_lucas_list (a := 7) (fuel := 73) (by decide +kernel)
    [2, 3, 131, 227, 577, 89312893547369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131
  · exact prime_227
  · exact prime_577
  · exact prime_89312893547369

private theorem prime_91093684069060194970621 : Nat.Prime 91093684069060194970621 := by
  apply prime_of_lucas_list (a := 2) (fuel := 77) (by decide +kernel)
    [2, 2, 3, 3, 3, 5, 491, 2617, 85447, 1536428917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_491
  · exact prime_2617
  · exact prime_85447
  · exact prime_1536428917

private theorem prime_17627 : Nat.Prime 17627 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 7, 1259] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1259

private theorem prime_18296827 : Nat.Prime 18296827 := by
  apply prime_of_lucas_list (a := 12) (fuel := 25) (by decide +kernel)
    [2, 3, 173, 17627] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_173
  · exact prime_17627

private theorem prime_419567 : Nat.Prime 419567 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 7, 23, 1303] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_23
  · exact prime_1303

private theorem prime_269020486463 : Nat.Prime 269020486463 := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide +kernel)
    [2, 7, 13, 13, 271, 419567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_13
  · exact prime_271
  · exact prime_419567

private theorem prime_29533327801616117407 : Nat.Prime 29533327801616117407 := by
  apply prime_of_lucas_list (a := 5) (fuel := 65) (by decide +kernel)
    [2, 3, 18296827, 269020486463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_18296827
  · exact prime_269020486463

private theorem prime_140165173746470093213623 : Nat.Prime 140165173746470093213623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 77) (by decide +kernel)
    [2, 3, 7, 113, 29533327801616117407] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_113
  · exact prime_29533327801616117407

private theorem prime_202283778371677490937853 : Nat.Prime 202283778371677490937853 := by
  apply prime_of_lucas_list (a := 2) (fuel := 78) (by decide +kernel)
    [2, 2, 3, 3, 3, 13, 144076765221992514913] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_144076765221992514913

private theorem prime_235853524475924732444413 : Nat.Prime 235853524475924732444413 := by
  apply prime_of_lucas_list (a := 2) (fuel := 78) (by decide +kernel)
    [2, 2, 3, 3, 101, 319819, 202821614261393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_101
  · exact prime_319819
  · exact prime_202821614261393

private theorem prime_296547839236551427688413 : Nat.Prime 296547839236551427688413 := by
  apply prime_of_lucas_list (a := 5) (fuel := 78) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 37, 5077, 4872376796015887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_37
  · exact prime_5077
  · exact prime_4872376796015887

private theorem prime_19634291 : Nat.Prime 19634291 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 5, 13, 89, 1697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_89
  · exact prime_1697

private theorem prime_745471 : Nat.Prime 745471 := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 3, 5, 11, 251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_251

private theorem prime_2199139451 : Nat.Prime 2199139451 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 5, 5, 59, 745471] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_59
  · exact prime_745471

private theorem prime_17593115609 : Nat.Prime 17593115609 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 2199139451] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2199139451

private theorem prime_2322291260389 : Nat.Prime 2322291260389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 2, 3, 11, 17593115609] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_17593115609

private theorem prime_331851635537959957370323 : Nat.Prime 331851635537959957370323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 79) (by decide +kernel)
    [2, 3, 1213, 19634291, 2322291260389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1213
  · exact prime_19634291
  · exact prime_2322291260389

private theorem prime_543963354843812085433501 : Nat.Prime 543963354843812085433501 := by
  apply prime_of_lucas_list (a := 6) (fuel := 79) (by decide +kernel)
    [2, 2, 3, 5, 5, 5, 47, 206667947, 37334247421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_47
  · exact prime_206667947
  · exact prime_37334247421

private theorem prime_36067 : Nat.Prime 36067 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 3, 6011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_6011

private theorem prime_32318063 : Nat.Prime 32318063 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 7, 569, 4057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_569
  · exact prime_4057

private theorem prime_153395010093883601 : Nat.Prime 153395010093883601 := by
  apply prime_of_lucas_list (a := 3) (fuel := 58) (by decide +kernel)
    [2, 2, 2, 2, 5, 5, 7, 47, 36067, 32318063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_47
  · exact prime_36067
  · exact prime_32318063

private theorem prime_306790020187767203 : Nat.Prime 306790020187767203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 153395010093883601] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_153395010093883601

private theorem prime_593095670727597189855691 : Nat.Prime 593095670727597189855691 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 5, 13, 4957, 306790020187767203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_4957
  · exact prime_306790020187767203

private theorem prime_627406935769849692972061 : Nat.Prime 627406935769849692972061 := by
  apply prime_of_lucas_list (a := 2) (fuel := 80) (by decide +kernel)
    [2, 2, 3, 3, 5, 7, 13, 38303231731981055737] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_38303231731981055737

private theorem prime_663703262391977082609661 : Nat.Prime 663703262391977082609661 := by
  apply prime_of_lucas_list (a := 6) (fuel := 80) (by decide +kernel)
    [2, 2, 3, 3, 3, 5, 194771, 6310385609462899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_194771
  · exact prime_6310385609462899

private theorem prime_4744001 : Nat.Prime 4744001 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 5, 5, 593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_5
  · exact prime_5
  · exact prime_593

private theorem prime_117443 : Nat.Prime 117443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 13, 4517] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_4517

private theorem prime_67185851897 : Nat.Prime 67185851897 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 43, 1663, 117443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_43
  · exact prime_1663
  · exact prime_117443

private theorem prime_770908455605585512674931 : Nat.Prime 770908455605585512674931 := by
  apply prime_of_lucas_list (a := 10) (fuel := 80) (by decide +kernel)
    [2, 3, 5, 37, 2179, 4744001, 67185851897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_37
  · exact prime_2179
  · exact prime_4744001
  · exact prime_67185851897

private theorem prime_885413500643748100440061 : Nat.Prime 885413500643748100440061 := by
  apply prime_of_lucas_list (a := 10) (fuel := 80) (by decide +kernel)
    [2, 2, 3, 3, 5, 317, 1153, 62714177, 214594871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_317
  · exact prime_1153
  · exact prime_62714177
  · exact prime_214594871

private theorem prime_738114217 : Nat.Prime 738114217 := by
  apply prime_of_lucas_list (a := 10) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 3, 7, 31, 239, 593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_239
  · exact prime_593

private theorem prime_2952456869 : Nat.Prime 2952456869 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 738114217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_738114217

private theorem prime_14387 : Nat.Prime 14387 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 7193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7193

private theorem prime_120620609 : Nat.Prime 120620609 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 131, 14387] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_131
  · exact prime_14387

private theorem prime_32567564431 : Nat.Prime 32567564431 := by
  apply prime_of_lucas_list (a := 12) (fuel := 35) (by decide +kernel)
    [2, 3, 3, 3, 5, 120620609] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_120620609

private theorem prime_1254813997507323646333951 : Nat.Prime 1254813997507323646333951 := by
  apply prime_of_lucas_list (a := 15) (fuel := 81) (by decide +kernel)
    [2, 3, 3, 5, 5, 29, 2952456869, 32567564431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_29
  · exact prime_2952456869
  · exact prime_32567564431

private theorem prime_65963 : Nat.Prime 65963 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 13, 43, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_43
  · exact prime_59

private theorem prime_131927 : Nat.Prime 131927 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 65963] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_65963

private theorem prime_791563 : Nat.Prime 791563 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 3, 131927] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_131927

private theorem prime_3166253 : Nat.Prime 3166253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 791563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_791563

private theorem prime_360851 : Nat.Prime 360851 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 5, 5, 7, 1031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_1031

private theorem prime_2886809 : Nat.Prime 2886809 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 360851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_360851

private theorem prime_7396004659 : Nat.Prime 7396004659 := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide +kernel)
    [2, 3, 7, 61, 2886809] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_61
  · exact prime_2886809

private theorem prime_29584018637 : Nat.Prime 29584018637 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 2, 7396004659] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7396004659

private theorem prime_1327406542818340180588543 : Nat.Prime 1327406542818340180588543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 81) (by decide +kernel)
    [2, 3, 3, 607, 1297, 3166253, 29584018637] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_607
  · exact prime_1297
  · exact prime_3166253
  · exact prime_29584018637

private theorem prime_1707521 : Nat.Prime 1707521 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 23, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_5
  · exact prime_23
  · exact prime_29

private theorem prime_18121 : Nat.Prime 18121 := by
  apply prime_of_lucas_list (a := 23) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 5, 151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_151

private theorem prime_25768063 : Nat.Prime 25768063 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 3, 3, 79, 18121] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_79
  · exact prime_18121

private theorem prime_103493302149421 : Nat.Prime 103493302149421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 2, 3, 3, 5, 53, 421, 25768063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_53
  · exact prime_421
  · exact prime_25768063

private theorem prime_1571367446443149456572173 : Nat.Prime 1571367446443149456572173 := by
  apply prime_of_lucas_list (a := 5) (fuel := 81) (by decide +kernel)
    [2, 2, 3, 3, 13, 19, 1707521, 103493302149421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_19
  · exact prime_1707521
  · exact prime_103493302149421

private theorem prime_18899 : Nat.Prime 18899 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 11, 859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_859

private theorem prime_3013721 : Nat.Prime 3013721 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 5, 59, 1277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_59
  · exact prime_1277

private theorem prime_235070239 : Nat.Prime 235070239 := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide +kernel)
    [2, 3, 13, 3013721] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_3013721

private theorem prime_13634073863 : Nat.Prime 13634073863 := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide +kernel)
    [2, 29, 235070239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_235070239

private theorem prime_3379970359077504400541 : Nat.Prime 3379970359077504400541 := by
  apply prime_of_lucas_list (a := 2) (fuel := 72) (by decide +kernel)
    [2, 2, 5, 617, 1063, 18899, 13634073863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_617
  · exact prime_1063
  · exact prime_18899
  · exact prime_13634073863

private theorem prime_304197332316975396048691 : Nat.Prime 304197332316975396048691 := by
  apply prime_of_lucas_list (a := 2) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 5, 3379970359077504400541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_3379970359077504400541

private theorem prime_1825183993901852376292147 : Nat.Prime 1825183993901852376292147 := by
  apply prime_of_lucas_list (a := 2) (fuel := 81) (by decide +kernel)
    [2, 3, 304197332316975396048691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_304197332316975396048691

private theorem prime_38977 : Nat.Prime 38977 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 7, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_7
  · exact prime_29

private theorem prime_2104759 : Nat.Prime 2104759 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 3, 3, 38977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_38977

private theorem prime_1748563 : Nat.Prime 1748563 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 113, 2579] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_113
  · exact prime_2579

private theorem prime_36289676503 : Nat.Prime 36289676503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 3, 3, 1153, 1748563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1153
  · exact prime_1748563

private theorem prime_96893436263011 : Nat.Prime 96893436263011 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 3, 5, 89, 36289676503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_89
  · exact prime_36289676503

private theorem prime_581360617578067 : Nat.Prime 581360617578067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide +kernel)
    [2, 3, 96893436263011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_96893436263011

private theorem prime_1886828195807397859555327 : Nat.Prime 1886828195807397859555327 := by
  apply prime_of_lucas_list (a := 3) (fuel := 81) (by decide +kernel)
    [2, 3, 257, 2104759, 581360617578067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_257
  · exact prime_2104759
  · exact prime_581360617578067

private theorem prime_10037 : Nat.Prime 10037 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 13, 193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_193

private theorem prime_541999 : Nat.Prime 541999 := by
  apply prime_of_lucas_list (a := 15) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 3, 10037] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_10037

private theorem prime_92927 : Nat.Prime 92927 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 97, 479] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_97
  · exact prime_479

private theorem prime_827979571 : Nat.Prime 827979571 := by
  apply prime_of_lucas_list (a := 10) (fuel := 30) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 11, 92927] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_92927

private theorem prime_45313932571109863 : Nat.Prime 45313932571109863 := by
  apply prime_of_lucas_list (a := 3) (fuel := 56) (by decide +kernel)
    [2, 3, 11, 19, 19, 2297, 827979571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_19
  · exact prime_2297
  · exact prime_827979571

private theorem prime_1915688278889500021618687 : Nat.Prime 1915688278889500021618687 := by
  apply prime_of_lucas_list (a := 6) (fuel := 81) (by decide +kernel)
    [2, 3, 13, 541999, 45313932571109863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_541999
  · exact prime_45313932571109863

private theorem prime_1636819 : Nat.Prime 1636819 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 23, 29, 409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_29
  · exact prime_409

private theorem prime_59443 : Nat.Prime 59443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 9907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_9907

private theorem prime_951089 : Nat.Prime 951089 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 59443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_59443

private theorem prime_46702816376731 : Nat.Prime 46702816376731 := by
  apply prime_of_lucas_list (a := 7) (fuel := 46) (by decide +kernel)
    [2, 3, 5, 951089, 1636819] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_951089
  · exact prime_1636819

private theorem prime_4007999086443015062897 : Nat.Prime 4007999086443015062897 := by
  apply prime_of_lucas_list (a := 3) (fuel := 72) (by decide +kernel)
    [2, 2, 2, 2, 7, 563, 1361, 46702816376731] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_563
  · exact prime_1361
  · exact prime_46702816376731

private theorem prime_1995983545048621501322707 : Nat.Prime 1995983545048621501322707 := by
  apply prime_of_lucas_list (a := 7) (fuel := 81) (by decide +kernel)
    [2, 3, 83, 4007999086443015062897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_83
  · exact prime_4007999086443015062897

private theorem prime_2629021 : Nat.Prime 2629021 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 5, 43, 1019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_1019

private theorem prime_6829649 : Nat.Prime 6829649 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 2, 7, 17, 17, 211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_17
  · exact prime_211

private theorem prime_11813 : Nat.Prime 11813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 2953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2953

private theorem prime_23627 : Nat.Prime 23627 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 11813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_11813

private theorem prime_1425180641 : Nat.Prime 1425180641 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 2, 2, 5, 13, 29, 23627] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_29
  · exact prime_23627

private theorem prime_1995983545048621501322743 : Nat.Prime 1995983545048621501322743 := by
  apply prime_of_lucas_list (a := 17) (fuel := 81) (by decide +kernel)
    [2, 3, 13, 2629021, 6829649, 1425180641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_2629021
  · exact prime_6829649
  · exact prime_1425180641

private theorem prime_69809 : Nat.Prime 69809 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 2, 4363] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_4363

private theorem prime_420323 : Nat.Prime 420323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 7, 7, 4289] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_4289

private theorem prime_238669487153 : Nat.Prime 238669487153 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 2, 23, 1543, 420323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_1543
  · exact prime_420323

private theorem prime_2242643004939868120804147 : Nat.Prime 2242643004939868120804147 := by
  apply prime_of_lucas_list (a := 5) (fuel := 81) (by decide +kernel)
    [2, 3, 41, 181, 3023, 69809, 238669487153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_181
  · exact prime_3023
  · exact prime_69809
  · exact prime_238669487153

private theorem prime_155863 : Nat.Prime 155863 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 7, 1237] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_1237

private theorem prime_94141253 : Nat.Prime 94141253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 151, 155863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_151
  · exact prime_155863

private theorem prime_1543099 : Nat.Prime 1543099 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 43, 5981] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_5981

private theorem prime_2496153976777 : Nat.Prime 2496153976777 := by
  apply prime_of_lucas_list (a := 7) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 7489, 1543099] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7489
  · exact prime_1543099

private theorem prime_44178319854287300137229 : Nat.Prime 44178319854287300137229 := by
  apply prime_of_lucas_list (a := 2) (fuel := 76) (by decide +kernel)
    [2, 2, 47, 94141253, 2496153976777] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_94141253
  · exact prime_2496153976777

private theorem prime_2650699191257238008233741 : Nat.Prime 2650699191257238008233741 := by
  apply prime_of_lucas_list (a := 2) (fuel := 82) (by decide +kernel)
    [2, 2, 3, 5, 44178319854287300137229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_44178319854287300137229

private theorem prime_862811 : Nat.Prime 862811 := by
  apply prime_of_lucas_list (a := 10) (fuel := 20) (by decide +kernel)
    [2, 5, 13, 6637] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_6637

private theorem prime_5891175940547 : Nat.Prime 5891175940547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 13, 13, 31, 167, 677, 4973] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_13
  · exact prime_31
  · exact prime_167
  · exact prime_677
  · exact prime_4973

private theorem prime_259211741384069 : Nat.Prime 259211741384069 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 11, 5891175940547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_5891175940547

private theorem prime_6221081793217657 : Nat.Prime 6221081793217657 := by
  apply prime_of_lucas_list (a := 5) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 3, 259211741384069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_259211741384069

private theorem prime_3059542147760114316681391 : Nat.Prime 3059542147760114316681391 := by
  apply prime_of_lucas_list (a := 31) (fuel := 82) (by decide +kernel)
    [2, 3, 5, 19, 862811, 6221081793217657] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_862811
  · exact prime_6221081793217657

private theorem prime_94847 : Nat.Prime 94847 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 47, 1009] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_47
  · exact prime_1009

private theorem prime_67901 : Nat.Prime 67901 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 5, 7, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_97

private theorem prime_530171009 : Nat.Prime 530171009 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 61, 67901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_61
  · exact prime_67901

private theorem prime_201140518762493 : Nat.Prime 201140518762493 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 94847, 530171009] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_94847
  · exact prime_530171009

private theorem prime_3541654002574992401758207 : Nat.Prime 3541654002574992401758207 := by
  apply prime_of_lucas_list (a := 3) (fuel := 82) (by decide +kernel)
    [2, 3, 3, 3, 3, 7, 13, 13, 79, 1163, 201140518762493] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_13
  · exact prime_79
  · exact prime_1163
  · exact prime_201140518762493

private theorem prime_26783 : Nat.Prime 26783 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 7, 1913] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1913

private theorem prime_9549532217 : Nat.Prime 9549532217 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 7, 6367, 26783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_6367
  · exact prime_26783

private theorem prime_39451 : Nat.Prime 39451 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 5, 5, 263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_263

private theorem prime_15073 : Nat.Prime 15073 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_157

private theorem prime_52604771 : Nat.Prime 52604771 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 5, 349, 15073] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_349
  · exact prime_15073

private theorem prime_4150621641443 : Nat.Prime 4150621641443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 39451, 52604771] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_39451
  · exact prime_52604771

private theorem prime_3567284557698361578221791 : Nat.Prime 3567284557698361578221791 := by
  apply prime_of_lucas_list (a := 13) (fuel := 82) (by decide +kernel)
    [2, 3, 3, 5, 9549532217, 4150621641443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_9549532217
  · exact prime_4150621641443

private theorem prime_10573441 : Nat.Prime 10573441 := by
  apply prime_of_lucas_list (a := 11) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 3, 5, 5507] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_5
  · exact prime_5507

private theorem prime_16253 : Nat.Prime 16253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 17, 239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_239

private theorem prime_662339 : Nat.Prime 662339 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 61, 61, 89] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_61
  · exact prime_61
  · exact prime_89

private theorem prime_1324679 : Nat.Prime 1324679 := by
  apply prime_of_lucas_list (a := 11) (fuel := 21) (by decide +kernel)
    [2, 662339] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_662339

private theorem prime_86120031149 : Nat.Prime 86120031149 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 2, 16253, 1324679] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_16253
  · exact prime_1324679

private theorem prime_14123685108437 : Nat.Prime 14123685108437 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 2, 41, 86120031149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_86120031149

private theorem prime_19179964377257447 : Nat.Prime 19179964377257447 := by
  apply prime_of_lucas_list (a := 7) (fuel := 55) (by decide +kernel)
    [2, 7, 97, 14123685108437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_97
  · exact prime_14123685108437

private theorem prime_3650367991050600437972287 : Nat.Prime 3650367991050600437972287 := by
  apply prime_of_lucas_list (a := 3) (fuel := 82) (by decide +kernel)
    [2, 3, 3, 10573441, 19179964377257447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_10573441
  · exact prime_19179964377257447

private theorem prime_125141 : Nat.Prime 125141 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 6257] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_6257

private theorem prime_152293 : Nat.Prime 152293 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 7, 7, 7, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_37

private theorem prime_906751 : Nat.Prime 906751 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 5, 5, 5, 13, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_13
  · exact prime_31

private theorem prime_41710547 : Nat.Prime 41710547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 23, 906751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_906751

private theorem prime_510197954079978179 : Nat.Prime 510197954079978179 := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 7, 5737, 152293, 41710547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_5737
  · exact prime_152293
  · exact prime_41710547

private theorem prime_4980041209378758845262643 : Nat.Prime 4980041209378758845262643 := by
  apply prime_of_lucas_list (a := 2) (fuel := 83) (by decide +kernel)
    [2, 3, 13, 125141, 510197954079978179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_125141
  · exact prime_510197954079978179

private theorem prime_61909 : Nat.Prime 61909 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 7, 11, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_67

private theorem prime_18448883 : Nat.Prime 18448883 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 149, 61909] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_149
  · exact prime_61909

private theorem prime_47848185043 : Nat.Prime 47848185043 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 3, 7, 367, 1741, 1783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_367
  · exact prime_1741
  · exact prime_1783

private theorem prime_191392740173 : Nat.Prime 191392740173 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 2, 47848185043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_47848185043

private theorem prime_5019255987694575602150911 : Nat.Prime 5019255987694575602150911 := by
  apply prime_of_lucas_list (a := 7) (fuel := 83) (by decide +kernel)
    [2, 3, 5, 7, 7, 967, 18448883, 191392740173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_967
  · exact prime_18448883
  · exact prime_191392740173

private theorem prime_871517 : Nat.Prime 871517 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 23, 9473] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_9473

private theorem prime_10391 : Nat.Prime 10391 := by
  apply prime_of_lucas_list (a := 19) (fuel := 14) (by decide +kernel)
    [2, 5, 1039] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1039

private theorem prime_62347 : Nat.Prime 62347 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 10391] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_10391

private theorem prime_12149 : Nat.Prime 12149 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3037] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3037

private theorem prime_971921 : Nat.Prime 971921 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 5, 12149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_12149

private theorem prime_484770868697 : Nat.Prime 484770868697 := by
  apply prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 2, 2, 62347, 971921] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_62347
  · exact prime_971921

private theorem prime_2908625212183 : Nat.Prime 2908625212183 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 3, 484770868697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_484770868697

private theorem prime_141955313866581130217 : Nat.Prime 141955313866581130217 := by
  apply prime_of_lucas_list (a := 3) (fuel := 67) (by decide +kernel)
    [2, 2, 2, 7, 871517, 2908625212183] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_871517
  · exact prime_2908625212183

private theorem prime_5019255987694575602212687 : Nat.Prime 5019255987694575602212687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 71, 83, 141955313866581130217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_71
  · exact prime_83
  · exact prime_141955313866581130217

private theorem prime_22937 : Nat.Prime 22937 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 47, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_61

private theorem prime_137623 : Nat.Prime 137623 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 3, 22937] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_22937

private theorem prime_72588150367 : Nat.Prime 72588150367 := by
  apply prime_of_lucas_list (a := 3) (fuel := 37) (by decide +kernel)
    [2, 3, 17, 5171, 137623] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_5171
  · exact prime_137623

private theorem prime_38567 : Nat.Prime 38567 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 11, 1753] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1753

private theorem prime_1465547 : Nat.Prime 1465547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 19, 38567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_38567

private theorem prime_717130251323 : Nat.Prime 717130251323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 19, 79, 163, 1465547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_79
  · exact prime_163
  · exact prime_1465547

private theorem prime_5309626168607359317925183 : Nat.Prime 5309626168607359317925183 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 17, 72588150367, 717130251323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_72588150367
  · exact prime_717130251323

private theorem prime_10009 : Nat.Prime 10009 := by
  apply prime_of_lucas_list (a := 11) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 3, 139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_139

private theorem prime_60509 : Nat.Prime 60509 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 7, 2161] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_2161

private theorem prime_121019 : Nat.Prime 121019 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 60509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_60509

private theorem prime_38726081 : Nat.Prime 38726081 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 121019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_121019

private theorem prime_33641 : Nat.Prime 33641 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 5, 29, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_29

private theorem prime_201847 : Nat.Prime 201847 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 3, 33641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_33641

private theorem prime_1211083 : Nat.Prime 1211083 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 201847] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_201847

private theorem prime_38335621283 : Nat.Prime 38335621283 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 7, 7, 17, 19, 1211083] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_17
  · exact prime_19
  · exact prime_1211083

private theorem prime_5616794627116874309042047 : Nat.Prime 5616794627116874309042047 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 3, 3, 7, 10009, 38726081, 38335621283] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_10009
  · exact prime_38726081
  · exact prime_38335621283

private theorem prime_14153 : Nat.Prime 14153 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 29, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_61

private theorem prime_26965144781 : Nat.Prime 26965144781 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 2, 5, 7, 31, 439, 14153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_31
  · exact prime_439
  · exact prime_14153

private theorem prime_59473 : Nat.Prime 59473 := by
  apply prime_of_lucas_list (a := 10) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 7, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_59

private theorem prime_39406194849181 : Nat.Prime 39406194849181 := by
  apply prime_of_lucas_list (a := 6) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 5, 19, 31, 18749, 59473] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_31
  · exact prime_18749
  · exact prime_59473

private theorem prime_6375562496258772745646167 : Nat.Prime 6375562496258772745646167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 26965144781, 39406194849181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_26965144781
  · exact prime_39406194849181

private theorem prime_35543 : Nat.Prime 35543 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 13, 1367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1367

private theorem prime_1492807 : Nat.Prime 1492807 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 7, 35543] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_35543

private theorem prime_44784211 : Nat.Prime 44784211 := by
  apply prime_of_lucas_list (a := 15) (fuel := 26) (by decide +kernel)
    [2, 3, 5, 1492807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1492807

private theorem prime_16421 : Nat.Prime 16421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 5, 821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_821

private theorem prime_287137607 : Nat.Prime 287137607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 7, 1249, 16421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1249
  · exact prime_16421

private theorem prime_8169883094490750468410167 : Nat.Prime 8169883094490750468410167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 83) (by decide +kernel)
    [2, 3, 3, 3863, 9137, 44784211, 287137607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3863
  · exact prime_9137
  · exact prime_44784211
  · exact prime_287137607

private theorem prime_168991 : Nat.Prime 168991 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 43, 131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_131

private theorem prime_1344487 : Nat.Prime 1344487 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 3, 11, 13, 1567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_1567

private theorem prime_10271 : Nat.Prime 10271 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 5, 13, 79] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_79

private theorem prime_607605942989 : Nat.Prime 607605942989 := by
  apply prime_of_lucas_list (a := 3) (fuel := 40) (by decide +kernel)
    [2, 2, 11, 10271, 1344487] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_10271
  · exact prime_1344487

private theorem prime_8970572019759472483216591 : Nat.Prime 8970572019759472483216591 := by
  apply prime_of_lucas_list (a := 7) (fuel := 83) (by decide +kernel)
    [2, 3, 5, 7, 643, 647, 168991, 607605942989] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_643
  · exact prime_647
  · exact prime_168991
  · exact prime_607605942989

private theorem prime_16937 : Nat.Prime 16937 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 29, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_73

private theorem prime_304867 : Nat.Prime 304867 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 3, 16937] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_16937

private theorem prime_1829203 : Nat.Prime 1829203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 304867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_304867

private theorem prime_94353219403755181 : Nat.Prime 94353219403755181 := by
  apply prime_of_lucas_list (a := 10) (fuel := 57) (by decide +kernel)
    [2, 2, 3, 5, 11, 293, 359, 743, 1829203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_293
  · exact prime_359
  · exact prime_743
  · exact prime_1829203

private theorem prime_8970572137458044237769523 : Nat.Prime 8970572137458044237769523 := by
  apply prime_of_lucas_list (a := 2) (fuel := 83) (by decide +kernel)
    [2, 3, 3, 773, 6833, 94353219403755181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_773
  · exact prime_6833
  · exact prime_94353219403755181

private theorem prime_68863 : Nat.Prime 68863 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 23, 499] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_499

private theorem prime_1771375783 : Nat.Prime 1771375783 := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide +kernel)
    [2, 3, 11, 97, 271, 1021] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_97
  · exact prime_271
  · exact prime_1021

private theorem prime_1645681 : Nat.Prime 1645681 := by
  apply prime_of_lucas_list (a := 13) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 6857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_6857

private theorem prime_802975488234800661797 : Nat.Prime 802975488234800661797 := by
  apply prime_of_lucas_list (a := 2) (fuel := 70) (by decide +kernel)
    [2, 2, 68863, 1645681, 1771375783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_68863
  · exact prime_1645681
  · exact prime_1771375783

private theorem prime_9206916948100224388164403 : Nat.Prime 9206916948100224388164403 := by
  apply prime_of_lucas_list (a := 2) (fuel := 83) (by decide +kernel)
    [2, 3, 3, 7, 7, 13, 802975488234800661797] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_13
  · exact prime_802975488234800661797

private theorem prime_34068396988081 : Nat.Prime 34068396988081 := by
  apply prime_of_lucas_list (a := 41) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 7, 7, 13, 17, 61, 379] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_61
  · exact prime_379

private theorem prime_9273546379485389180895223 : Nat.Prime 9273546379485389180895223 := by
  apply prime_of_lucas_list (a := 6) (fuel := 83) (by decide +kernel)
    [2, 3, 13, 293, 2777, 4289, 34068396988081] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_293
  · exact prime_2777
  · exact prime_4289
  · exact prime_34068396988081

private theorem prime_1958639 : Nat.Prime 1958639 := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide +kernel)
    [2, 11, 17, 5237] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_5237

private theorem prime_1003757 : Nat.Prime 1003757 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 13, 97, 199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_97
  · exact prime_199

private theorem prime_20344146877 : Nat.Prime 20344146877 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 2, 3, 3, 563, 1003757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_563
  · exact prime_1003757

private theorem prime_10377555076940688227544271 : Nat.Prime 10377555076940688227544271 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 5, 17, 257, 1987, 1958639, 20344146877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_257
  · exact prime_1987
  · exact prime_1958639
  · exact prime_20344146877

private theorem prime_28729 : Nat.Prime 28729 := by
  apply prime_of_lucas_list (a := 22) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 7, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_19

private theorem prime_25033 : Nat.Prime 25033 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 7, 149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_149

private theorem prime_3855083 : Nat.Prime 3855083 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 7, 11, 25033] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_25033

private theorem prime_2736477205258957 : Nat.Prime 2736477205258957 := by
  apply prime_of_lucas_list (a := 2) (fuel := 52) (by decide +kernel)
    [2, 2, 3, 29, 71, 28729, 3855083] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_71
  · exact prime_28729
  · exact prime_3855083

private theorem prime_10945908821035829 : Nat.Prime 10945908821035829 := by
  apply prime_of_lucas_list (a := 2) (fuel := 54) (by decide +kernel)
    [2, 2, 2736477205258957] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2736477205258957

private theorem prime_10602796765028952032934967 : Nat.Prime 10602796765028952032934967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 3, 7, 7, 113, 9719, 10945908821035829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_113
  · exact prime_9719
  · exact prime_10945908821035829

private theorem prime_250267 : Nat.Prime 250267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 53, 787] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_787

private theorem prime_7776796759 : Nat.Prime 7776796759 := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide +kernel)
    [2, 3, 5179, 250267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5179
  · exact prime_250267

private theorem prime_3477827 : Nat.Prime 3477827 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 11, 17, 17, 547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_17
  · exact prime_547

private theorem prime_87815131751 : Nat.Prime 87815131751 := by
  apply prime_of_lucas_list (a := 7) (fuel := 37) (by decide +kernel)
    [2, 5, 5, 5, 101, 3477827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_101
  · exact prime_3477827

private theorem prime_11022335772356283591445261 : Nat.Prime 11022335772356283591445261 := by
  apply prime_of_lucas_list (a := 6) (fuel := 84) (by decide +kernel)
    [2, 2, 3, 5, 269, 7776796759, 87815131751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_269
  · exact prime_7776796759
  · exact prime_87815131751

private theorem prime_18793811 : Nat.Prime 18793811 := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide +kernel)
    [2, 5, 7, 383, 701] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_383
  · exact prime_701

private theorem prime_26111 : Nat.Prime 26111 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 5, 7, 373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_373

private theorem prime_8491036091 : Nat.Prime 8491036091 := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide +kernel)
    [2, 5, 31, 1049, 26111] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_1049
  · exact prime_26111

private theorem prime_72241735062229 : Nat.Prime 72241735062229 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 2, 3, 709, 8491036091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_709
  · exact prime_8491036091

private theorem prime_11233589239702460305485007 : Nat.Prime 11233589239702460305485007 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 7, 197, 18793811, 72241735062229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_197
  · exact prime_18793811
  · exact prime_72241735062229

private theorem prime_47087 : Nat.Prime 47087 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 13, 1811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1811

private theorem prime_17899039441291 : Nat.Prime 17899039441291 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 3, 5, 7, 7, 79, 101, 173, 8821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_79
  · exact prime_101
  · exact prime_173
  · exact prime_8821

private theorem prime_53493282093821239549991 : Nat.Prime 53493282093821239549991 := by
  apply prime_of_lucas_list (a := 13) (fuel := 76) (by decide +kernel)
    [2, 5, 11, 577, 47087, 17899039441291] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_577
  · exact prime_47087
  · exact prime_17899039441291

private theorem prime_11233589239702460305498111 : Nat.Prime 11233589239702460305498111 := by
  apply prime_of_lucas_list (a := 3) (fuel := 84) (by decide +kernel)
    [2, 3, 5, 7, 53493282093821239549991] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_53493282093821239549991

private theorem prime_2283077 : Nat.Prime 2283077 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 2, 71, 8039] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_71
  · exact prime_8039

private theorem prime_223741547 : Nat.Prime 223741547 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 7, 7, 2283077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_2283077

private theorem prime_195631549526277061 : Nat.Prime 195631549526277061 := by
  apply prime_of_lucas_list (a := 13) (fuel := 58) (by decide +kernel)
    [2, 2, 3, 5, 7, 1021, 2039, 223741547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_1021
  · exact prime_2039
  · exact prime_223741547

private theorem prime_80543856518562581338433 : Nat.Prime 80543856518562581338433 := by
  apply prime_of_lucas_list (a := 3) (fuel := 77) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 7, 919, 195631549526277061] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_919
  · exact prime_195631549526277061

private theorem prime_13048104756007138176826147 : Nat.Prime 13048104756007138176826147 := by
  apply prime_of_lucas_list (a := 2) (fuel := 84) (by decide +kernel)
    [2, 3, 3, 3, 3, 80543856518562581338433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_80543856518562581338433

private theorem prime_10139 : Nat.Prime 10139 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 37, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_137

private theorem prime_471605447 : Nat.Prime 471605447 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 13, 1789, 10139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1789
  · exact prime_10139

private theorem prime_3772843577 : Nat.Prime 3772843577 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 471605447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_471605447

private theorem prime_5586313662095129 : Nat.Prime 5586313662095129 := by
  apply prime_of_lucas_list (a := 3) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 59, 3137, 3772843577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_59
  · exact prime_3137
  · exact prime_3772843577

private theorem prime_167589409862853871 : Nat.Prime 167589409862853871 := by
  apply prime_of_lucas_list (a := 3) (fuel := 58) (by decide +kernel)
    [2, 3, 5, 5586313662095129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5586313662095129

private theorem prime_13695111951809879441014783 : Nat.Prime 13695111951809879441014783 := by
  apply prime_of_lucas_list (a := 6) (fuel := 84) (by decide +kernel)
    [2, 3, 47, 181, 1601, 167589409862853871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_181
  · exact prime_1601
  · exact prime_167589409862853871

private theorem prime_1356869 : Nat.Prime 1356869 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 127, 2671] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_127
  · exact prime_2671

private theorem prime_8673106649 : Nat.Prime 8673106649 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 17, 47, 1356869] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_47
  · exact prime_1356869

private theorem prime_310721 : Nat.Prime 310721 := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 971] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_971

private theorem prime_621443 : Nat.Prime 621443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 310721] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_310721

private theorem prime_44856136063117 : Nat.Prime 44856136063117 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 2, 3, 3, 3, 7, 307, 311, 621443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_307
  · exact prime_311
  · exact prime_621443

private theorem prime_16339766181373686927327187 : Nat.Prime 16339766181373686927327187 := by
  apply prime_of_lucas_list (a := 2) (fuel := 84) (by decide +kernel)
    [2, 3, 7, 8673106649, 44856136063117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_8673106649
  · exact prime_44856136063117

private theorem prime_24709 : Nat.Prime 24709 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 29, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_71

private theorem prime_37811 : Nat.Prime 37811 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 5, 19, 199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_199

private theorem prime_345436456193 : Nat.Prime 345436456193 := by
  apply prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 127, 281, 37811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_2
  · exact prime_127
  · exact prime_281
  · exact prime_37811

private theorem prime_17284992449924083934638093 : Nat.Prime 17284992449924083934638093 := by
  apply prime_of_lucas_list (a := 5) (fuel := 84) (by decide +kernel)
    [2, 2, 3, 7, 139, 251, 691, 24709, 345436456193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_139
  · exact prime_251
  · exact prime_691
  · exact prime_24709
  · exact prime_345436456193

private theorem prime_73433 : Nat.Prime 73433 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 67, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_67
  · exact prime_137

private theorem prime_932119 : Nat.Prime 932119 := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide +kernel)
    [2, 3, 11, 29, 487] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_29
  · exact prime_487

private theorem prime_352340983 : Nat.Prime 352340983 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 3, 7, 932119] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_932119

private theorem prime_49801 : Nat.Prime 49801 := by
  apply prime_of_lucas_list (a := 13) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 5, 5, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_83

private theorem prime_14541893 : Nat.Prime 14541893 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 73, 49801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_73
  · exact prime_49801

private theorem prime_9772152097 : Nat.Prime 9772152097 := by
  apply prime_of_lucas_list (a := 10) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 7, 14541893] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_14541893

private theorem prime_21238504685082634939750573 : Nat.Prime 21238504685082634939750573 := by
  apply prime_of_lucas_list (a := 5) (fuel := 85) (by decide +kernel)
    [2, 2, 3, 7, 73433, 352340983, 9772152097] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_73433
  · exact prime_352340983
  · exact prime_9772152097

private theorem prime_20161 : Nat.Prime 20161 := by
  apply prime_of_lucas_list (a := 13) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_5
  · exact prime_7

private theorem prime_208273561 : Nat.Prime 208273561 := by
  apply prime_of_lucas_list (a := 23) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 3, 5, 11, 83, 1901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_83
  · exact prime_1901

private theorem prime_856805803197215029 : Nat.Prime 856805803197215029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 60) (by decide +kernel)
    [2, 2, 3, 47, 2273, 3209, 208273561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_47
  · exact prime_2273
  · exact prime_3209
  · exact prime_208273561

private theorem prime_23319983427649720469553151 : Nat.Prime 23319983427649720469553151 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 3, 5, 5, 20161, 856805803197215029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_20161
  · exact prime_856805803197215029

private theorem prime_14081 : Nat.Prime 14081 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 5, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_5
  · exact prime_11

private theorem prime_13841629 : Nat.Prime 13841629 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 3, 167, 6907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_167
  · exact prime_6907

private theorem prime_3898079558981 : Nat.Prime 3898079558981 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 2, 5, 14081, 13841629] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_14081
  · exact prime_13841629

private theorem prime_4414130719476258667 : Nat.Prime 4414130719476258667 := by
  apply prime_of_lucas_list (a := 2) (fuel := 62) (by decide +kernel)
    [2, 3, 79, 2389, 3898079558981] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_2389
  · exact prime_3898079558981

private theorem prime_24476337182972976403480333 : Nat.Prime 24476337182972976403480333 := by
  apply prime_of_lucas_list (a := 2) (fuel := 85) (by decide +kernel)
    [2, 2, 3, 173, 2671, 4414130719476258667] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_173
  · exact prime_2671
  · exact prime_4414130719476258667

private theorem prime_70501 : Nat.Prime 70501 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 5, 5, 5, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_47

private theorem prime_36660521 : Nat.Prime 36660521 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 5, 13, 70501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_70501

private theorem prime_722077 : Nat.Prime 722077 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 19, 3167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_3167

private theorem prime_82316779 : Nat.Prime 82316779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 3, 19, 722077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_722077

private theorem prime_27605907945161120219346943 : Nat.Prime 27605907945161120219346943 := by
  apply prime_of_lucas_list (a := 5) (fuel := 85) (by decide +kernel)
    [2, 3, 101, 1997, 7559, 36660521, 82316779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_101
  · exact prime_1997
  · exact prime_7559
  · exact prime_36660521
  · exact prime_82316779

private theorem prime_14676817 : Nat.Prime 14676817 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 3, 7, 11, 11, 19, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_11
  · exact prime_19
  · exact prime_19

private theorem prime_8010841 : Nat.Prime 8010841 := by
  apply prime_of_lucas_list (a := 23) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 3, 5, 241, 277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_241
  · exact prime_277

private theorem prime_769040737 : Nat.Prime 769040737 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 8010841] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_8010841

private theorem prime_11238761330519 : Nat.Prime 11238761330519 := by
  apply prime_of_lucas_list (a := 7) (fuel := 44) (by decide +kernel)
    [2, 7307, 769040737] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7307
  · exact prime_769040737

private theorem prime_29202943942003483972947967 : Nat.Prime 29202943942003483972947967 := by
  apply prime_of_lucas_list (a := 5) (fuel := 85) (by decide +kernel)
    [2, 3, 19, 1553, 14676817, 11238761330519] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_1553
  · exact prime_14676817
  · exact prime_11238761330519

private theorem prime_19211 : Nat.Prime 19211 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 5, 17, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_113

private theorem prime_65327 : Nat.Prime 65327 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 89, 367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_89
  · exact prime_367

private theorem prime_9145781 : Nat.Prime 9145781 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 2, 5, 7, 65327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_65327

private theorem prime_105871 : Nat.Prime 105871 := by
  apply prime_of_lucas_list (a := 17) (fuel := 17) (by decide +kernel)
    [2, 3, 5, 3529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_3529

private theorem prime_4870067 : Nat.Prime 4870067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 23, 105871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_105871

private theorem prime_178162264949309 : Nat.Prime 178162264949309 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 4870067, 9145781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4870067
  · exact prime_9145781

private theorem prime_32679532362730743741292051 : Nat.Prime 32679532362730743741292051 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 5, 5, 53, 1201, 19211, 178162264949309] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_53
  · exact prime_1201
  · exact prime_19211
  · exact prime_178162264949309

private theorem prime_12251659181 : Nat.Prime 12251659181 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 5, 71, 1973, 4373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_71
  · exact prime_1973
  · exact prime_4373

private theorem prime_23071 : Nat.Prime 23071 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 5, 769] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_769

private theorem prime_4160208863 : Nat.Prime 4160208863 := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide +kernel)
    [2, 29, 3109, 23071] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_3109
  · exact prime_23071

private theorem prime_628147638735063747305773 : Nat.Prime 628147638735063747305773 := by
  apply prime_of_lucas_list (a := 2) (fuel := 80) (by decide +kernel)
    [2, 2, 3, 13, 79, 4160208863, 12251659181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_79
  · exact prime_4160208863
  · exact prime_12251659181

private theorem prime_33919972491693442354511743 : Nat.Prime 33919972491693442354511743 := by
  apply prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 3, 628147638735063747305773] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_628147638735063747305773

private theorem prime_1172903 : Nat.Prime 1172903 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 67, 8753] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_8753

private theorem prime_2345807 : Nat.Prime 2345807 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 1172903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1172903

private theorem prime_22036661 : Nat.Prime 22036661 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 5, 31, 35543] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_35543

private theorem prime_46094689 : Nat.Prime 46094689 := by
  apply prime_of_lucas_list (a := 17) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 29, 5519] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_29
  · exact prime_5519

private theorem prime_37958123424615855290093791 : Nat.Prime 37958123424615855290093791 := by
  apply prime_of_lucas_list (a := 7) (fuel := 85) (by decide +kernel)
    [2, 3, 3, 3, 5, 59, 2345807, 22036661, 46094689] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_59
  · exact prime_2345807
  · exact prime_22036661
  · exact prime_46094689

private theorem prime_152791 : Nat.Prime 152791 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 11, 463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_463

private theorem prime_93199 : Nat.Prime 93199 := by
  apply prime_of_lucas_list (a := 7) (fuel := 17) (by decide +kernel)
    [2, 3, 7, 7, 317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_317

private theorem prime_64279 : Nat.Prime 64279 := by
  apply prime_of_lucas_list (a := 29) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 3571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3571

private theorem prime_68135741 : Nat.Prime 68135741 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 5, 53, 64279] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_53
  · exact prime_64279

private theorem prime_36520757177 : Nat.Prime 36520757177 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 67, 68135741] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_67
  · exact prime_68135741

private theorem prime_138334477973881845690539 : Nat.Prime 138334477973881845690539 := by
  apply prime_of_lucas_list (a := 2) (fuel := 77) (by decide +kernel)
    [2, 7, 19, 93199, 152791, 36520757177] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_93199
  · exact prime_152791
  · exact prime_36520757177

private theorem prime_39840329656477971558875233 : Nat.Prime 39840329656477971558875233 := by
  apply prime_of_lucas_list (a := 5) (fuel := 86) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 138334477973881845690539] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_138334477973881845690539

private theorem prime_18077 : Nat.Prime 18077 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 4519] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_4519

private theorem prime_213679035619393 : Nat.Prime 213679035619393 := by
  apply prime_of_lucas_list (a := 13) (fuel := 48) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 7, 1453, 6053, 18077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_7
  · exact prime_1453
  · exact prime_6053
  · exact prime_18077

private theorem prime_5128296854865433 : Nat.Prime 5128296854865433 := by
  apply prime_of_lucas_list (a := 5) (fuel := 53) (by decide +kernel)
    [2, 2, 2, 3, 213679035619393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_213679035619393

private theorem prime_123079124516770393 : Nat.Prime 123079124516770393 := by
  apply prime_of_lucas_list (a := 5) (fuel := 57) (by decide +kernel)
    [2, 2, 2, 3, 5128296854865433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5128296854865433

private theorem prime_1476949494201244717 : Nat.Prime 1476949494201244717 := by
  apply prime_of_lucas_list (a := 2) (fuel := 61) (by decide +kernel)
    [2, 2, 3, 123079124516770393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_123079124516770393

private theorem prime_42476887265389505509064527 : Nat.Prime 42476887265389505509064527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 7, 31, 37, 199, 1476949494201244717] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_37
  · exact prime_199
  · exact prime_1476949494201244717

private theorem prime_1375688428561 : Nat.Prime 1375688428561 := by
  apply prime_of_lucas_list (a := 7) (fuel := 41) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 3, 5, 71, 541, 5527] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_71
  · exact prime_541
  · exact prime_5527

private theorem prime_14423 : Nat.Prime 14423 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 7211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7211

private theorem prime_1775759761 : Nat.Prime 1775759761 := by
  apply prime_of_lucas_list (a := 22) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 3, 5, 19, 14423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_14423

private theorem prime_2359833821838140738167687 : Nat.Prime 2359833821838140738167687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 81) (by decide +kernel)
    [2, 3, 7, 23, 1775759761, 1375688428561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_23
  · exact prime_1775759761
  · exact prime_1375688428561

private theorem prime_42477008793086533287018367 : Nat.Prime 42477008793086533287018367 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 2359833821838140738167687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2359833821838140738167687

private theorem prime_255457 : Nat.Prime 255457 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_887

private theorem prime_1460369 : Nat.Prime 1460369 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 7, 13, 17, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_59

private theorem prime_7129877 : Nat.Prime 7129877 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 13, 31, 4423] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_31
  · exact prime_4423

private theorem prime_58517414818297669103 : Nat.Prime 58517414818297669103 := by
  apply prime_of_lucas_list (a := 5) (fuel := 66) (by decide +kernel)
    [2, 11, 255457, 1460369, 7129877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_255457
  · exact prime_1460369
  · exact prime_7129877

private theorem prime_7489058748445735691801941 : Nat.Prime 7489058748445735691801941 := by
  apply prime_of_lucas_list (a := 10) (fuel := 83) (by decide +kernel)
    [2, 2, 3, 3, 3, 3, 5, 79, 58517414818297669103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_79
  · exact prime_58517414818297669103

private theorem prime_44934352490674414150811647 : Nat.Prime 44934352490674414150811647 := by
  apply prime_of_lucas_list (a := 6) (fuel := 86) (by decide +kernel)
    [2, 3, 7489058748445735691801941] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7489058748445735691801941

private theorem prime_11329 : Nat.Prime 11329 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_59

private theorem prime_60427 : Nat.Prime 60427 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 3, 3, 373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_373

private theorem prime_227464251285000019 : Nat.Prime 227464251285000019 := by
  apply prime_of_lucas_list (a := 10) (fuel := 58) (by decide +kernel)
    [2, 3, 23, 59, 67, 2377, 2903, 60427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_59
  · exact prime_67
  · exact prime_2377
  · exact prime_2903
  · exact prime_60427

private theorem prime_49338141158757472811195647 : Nat.Prime 49338141158757472811195647 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3191, 11329, 227464251285000019] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3191
  · exact prime_11329
  · exact prime_227464251285000019

private theorem prime_10859273 : Nat.Prime 10859273 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 557, 2437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_557
  · exact prime_2437

private theorem prime_568891 : Nat.Prime 568891 := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 3, 5, 7, 7, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_43

private theorem prime_87381292371979 : Nat.Prime 87381292371979 := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide +kernel)
    [2, 3, 11, 31, 37, 2029, 568891] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_31
  · exact prime_37
  · exact prime_2029
  · exact prime_568891

private theorem prime_52111542413472831843761107 : Nat.Prime 52111542413472831843761107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 113, 10859273, 87381292371979] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_113
  · exact prime_10859273
  · exact prime_87381292371979

private theorem prime_37277 : Nat.Prime 37277 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 9319] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_9319

private theorem prime_17321 : Nat.Prime 17321 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 5, 433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_433

private theorem prime_346421 : Nat.Prime 346421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 5, 17321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17321

private theorem prime_21493 : Nat.Prime 21493 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 3, 199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_199

private theorem prime_128959 : Nat.Prime 128959 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 21493] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_21493

private theorem prime_46425241 : Nat.Prime 46425241 := by
  apply prime_of_lucas_list (a := 23) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 128959] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_128959

private theorem prime_3381893105887 : Nat.Prime 3381893105887 := by
  apply prime_of_lucas_list (a := 7) (fuel := 42) (by decide +kernel)
    [2, 3, 3, 3, 19, 71, 46425241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_71
  · exact prime_46425241

private theorem prime_53192736038273885736525823 : Nat.Prime 53192736038273885736525823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 7, 29, 37277, 346421, 3381893105887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_37277
  · exact prime_346421
  · exact prime_3381893105887

private theorem prime_24767 : Nat.Prime 24767 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 7, 29, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29
  · exact prime_61

private theorem prime_36217 : Nat.Prime 36217 := by
  apply prime_of_lucas_list (a := 19) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 3, 503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_503

private theorem prime_14704103 : Nat.Prime 14704103 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 7, 29, 36217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_29
  · exact prime_36217

private theorem prime_29408207 : Nat.Prime 29408207 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 14704103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_14704103

private theorem prime_1958633 : Nat.Prime 1958633 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 13, 37, 509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_37
  · exact prime_509

private theorem prime_3917267 : Nat.Prime 3917267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 1958633] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_1958633

private theorem prime_66491690059 : Nat.Prime 66491690059 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 3, 3, 23, 41, 3917267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_23
  · exact prime_41
  · exact prime_3917267

private theorem prime_58405887880410622697925427 : Nat.Prime 58405887880410622697925427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 67, 24767, 29408207, 66491690059] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_67
  · exact prime_24767
  · exact prime_29408207
  · exact prime_66491690059

private theorem prime_764369 : Nat.Prime 764369 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 11, 43, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_43
  · exact prime_101

private theorem prime_836219687 : Nat.Prime 836219687 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 547, 764369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_547
  · exact prime_764369

private theorem prime_179471 : Nat.Prime 179471 := by
  apply prime_of_lucas_list (a := 13) (fuel := 18) (by decide +kernel)
    [2, 5, 131, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_131
  · exact prime_137

private theorem prime_787518749 : Nat.Prime 787518749 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 1097, 179471] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_1097
  · exact prime_179471

private theorem prime_373283887027 : Nat.Prime 373283887027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 3, 79, 787518749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_787518749

private theorem prime_58405887884006967945723391 : Nat.Prime 58405887884006967945723391 := by
  apply prime_of_lucas_list (a := 15) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 5, 7, 11, 836219687, 373283887027] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_836219687
  · exact prime_373283887027

private theorem prime_13235777 : Nat.Prime 13235777 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 73, 2833] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_73
  · exact prime_2833

private theorem prime_4939933 : Nat.Prime 4939933 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 211, 1951] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_211
  · exact prime_1951

private theorem prime_372767344181 : Nat.Prime 372767344181 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 2, 5, 7, 7, 7, 11, 4939933] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_11
  · exact prime_4939933

private theorem prime_61302024895918020850961203 : Nat.Prime 61302024895918020850961203 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 19, 73, 1493, 13235777, 372767344181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_73
  · exact prime_1493
  · exact prime_13235777
  · exact prime_372767344181

private theorem prime_30245087 : Nat.Prime 30245087 := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide +kernel)
    [2, 29, 53, 9839] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_53
  · exact prime_9839

private theorem prime_18181 : Nat.Prime 18181 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 5, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_101

private theorem prime_3689130337 : Nat.Prime 3689130337 := by
  apply prime_of_lucas_list (a := 11) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 73, 149, 3533] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_149
  · exact prime_3533

private theorem prime_670720786569971 : Nat.Prime 670720786569971 := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide +kernel)
    [2, 5, 18181, 3689130337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_18181
  · exact prime_3689130337

private theorem prime_71203889984235387733494271 : Nat.Prime 71203889984235387733494271 := by
  apply prime_of_lucas_list (a := 3) (fuel := 86) (by decide +kernel)
    [2, 3, 3, 3, 5, 13, 30245087, 670720786569971] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_30245087
  · exact prime_670720786569971

private theorem prime_59797 : Nat.Prime 59797 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 3, 11, 151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_151

private theorem prime_7175323 : Nat.Prime 7175323 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 3, 3, 7, 11, 31, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_31
  · exact prime_167

private theorem prime_17333 : Nat.Prime 17333 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 7, 619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_619

private theorem prime_348497299 : Nat.Prime 348497299 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 1117, 17333] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1117
  · exact prime_17333

private theorem prime_10002322739810309 : Nat.Prime 10002322739810309 := by
  apply prime_of_lucas_list (a := 2) (fuel := 54) (by decide +kernel)
    [2, 2, 7175323, 348497299] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7175323
  · exact prime_348497299

private theorem prime_78480260269363954720879423 : Nat.Prime 78480260269363954720879423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 87) (by decide +kernel)
    [2, 3, 19, 1151, 59797, 10002322739810309] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_1151
  · exact prime_59797
  · exact prime_10002322739810309

private theorem prime_28181 : Nat.Prime 28181 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 5, 1409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_1409

private theorem prime_40597 : Nat.Prime 40597 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 17, 199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_199

private theorem prime_3285980791 : Nat.Prime 3285980791 := by
  apply prime_of_lucas_list (a := 6) (fuel := 32) (by decide +kernel)
    [2, 3, 5, 23, 83, 181, 317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_83
  · exact prime_181
  · exact prime_317

private theorem prime_533603848688909 : Nat.Prime 533603848688909 := by
  apply prime_of_lucas_list (a := 2) (fuel := 49) (by decide +kernel)
    [2, 2, 40597, 3285980791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_40597
  · exact prime_3285980791

private theorem prime_80307866039808001878569791 : Nat.Prime 80307866039808001878569791 := by
  apply prime_of_lucas_list (a := 13) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 5, 7, 7, 7, 173, 28181, 533603848688909] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_173
  · exact prime_28181
  · exact prime_533603848688909

private theorem prime_704687 : Nat.Prime 704687 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 463, 761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_463
  · exact prime_761

private theorem prime_147089 : Nat.Prime 147089 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 29, 317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_317

private theorem prime_2828521471 : Nat.Prime 2828521471 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 3, 5, 641, 147089] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_641
  · exact prime_147089

private theorem prime_87823276023035245826490367 : Nat.Prime 87823276023035245826490367 := by
  apply prime_of_lucas_list (a := 5) (fuel := 87) (by decide +kernel)
    [2, 3, 1069, 2609, 2633, 704687, 2828521471] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1069
  · exact prime_2609
  · exact prime_2633
  · exact prime_704687
  · exact prime_2828521471

private theorem prime_83177 : Nat.Prime 83177 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 37, 281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_37
  · exact prime_281

private theorem prime_10627 : Nat.Prime 10627 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 3, 7, 11, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_23

private theorem prime_7071375833 : Nat.Prime 7071375833 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 10627, 83177] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_10627
  · exact prime_83177

private theorem prime_99289 : Nat.Prime 99289 := by
  apply prime_of_lucas_list (a := 26) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_197

private theorem prime_14297617 : Nat.Prime 14297617 := by
  apply prime_of_lucas_list (a := 10) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 99289] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_99289

private theorem prime_13697117087 : Nat.Prime 13697117087 := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide +kernel)
    [2, 479, 14297617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_479
  · exact prime_14297617

private theorem prime_95067730554074187268772863 : Nat.Prime 95067730554074187268772863 := by
  apply prime_of_lucas_list (a := 5) (fuel := 87) (by decide +kernel)
    [2, 3, 3, 31, 1759, 7071375833, 13697117087] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_1759
  · exact prime_7071375833
  · exact prime_13697117087

private theorem prime_147031 : Nat.Prime 147031 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 13, 13, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_13
  · exact prime_29

private theorem prime_54695533 : Nat.Prime 54695533 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 31, 147031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_147031

private theorem prime_375761 : Nat.Prime 375761 := by
  apply prime_of_lucas_list (a := 12) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 5, 7, 11, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_61

private theorem prime_187880501 : Nat.Prime 187880501 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 5, 5, 5, 375761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_375761

private theorem prime_897936465571827643541 : Nat.Prime 897936465571827643541 := by
  apply prime_of_lucas_list (a := 2) (fuel := 70) (by decide +kernel)
    [2, 2, 5, 17, 257, 54695533, 187880501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_257
  · exact prime_54695533
  · exact prime_187880501

private theorem prime_98523384875472072704605603 : Nat.Prime 98523384875472072704605603 := by
  apply prime_of_lucas_list (a := 2) (fuel := 87) (by decide +kernel)
    [2, 3, 18287, 897936465571827643541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_18287
  · exact prime_897936465571827643541

/-- The sixth-prime values in the two supplying pair tables. -/
def sixthSourcePrimes : Finset ℕ :=
  {1149339649797187947661, 9194717198377503581287, 17520646718308761651703, 35041293895100411982967,
    53917788955420250865421, 57036999860165631842623, 60336660955433136406351, 87762416054060474957647,
    91093684069060194970621, 114073999773451109268991, 117926762237962366222207, 140165173746470093213623,
    202283778371677490937853, 235853524475924732444413, 239461034749679768948911, 255308116139494302809983,
    271981677421906042716751, 296547839236551427688413, 331851635537959957370323, 371358321973635051420991,
    543963354843812085433501, 571404709088399468910847, 593095670727597189855691, 627406935769849692972061,
    663703262391977082609661, 770908455605585512674931, 791219425227363033347071, 855944496988117465063423,
    885413500643748100440061, 1186191341455798014309631, 1254813997507323646333951, 1327406542818340180588543,
    1571367446443149456572173, 1825183993901852376292147, 1886828195807397859555327, 1915688278889500021618687,
    1995983545048621501322707, 1995983545048621501322743, 2242643004939868120804147, 2650699191257238008233741,
    3059542147760114316681391, 3541654002574992401758207, 3567284557698361578221791, 3650367991050600437972287,
    4980041209378758845262643, 5019255987694575602150911, 5019255987694575602212687, 5309626168607359317925183,
    5616794627116874309042047, 6375562496258772745646167, 8169883094490750468410167, 8970572019759472483216591,
    8970572137458044237769523, 9206916948100224388164403, 9273546379485389180895223, 10377555076940688227544271,
    10602796765028952032934967, 11022335772356283591445261, 11233589239702460305485007, 11233589239702460305498111,
    13048104756007138176826147, 13695111951809879441014783, 16339766181373686927327187, 17284992449924083934638093,
    21238504685082634939750573, 23319983427649720469553151, 24476337182972976403480333, 27605907945161120219346943,
    29202943942003483972947967, 32679532362730743741292051, 33919972491693442354511743, 37958123424615855290093791,
    39840329656477971558875233, 42476887265389505509064527, 42477008793086533287018367, 44934352490674414150811647,
    49338141158757472811195647, 52111542413472831843761107, 53192736038273885736525823, 58405887880410622697925427,
    58405887884006967945723391, 61302024895918020850961203, 71203889984235387733494271, 78480260269363954720879423,
    80307866039808001878569791, 87823276023035245826490367, 95067730554074187268772863, 98523384875472072704605603}

/-- Every listed supplying candidate is prime. -/
theorem prime_of_mem_sixthSourcePrimes {p : ℕ} (hp : p ∈ sixthSourcePrimes) : p.Prime := by
  simp only [sixthSourcePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_1149339649797187947661
  · exact prime_9194717198377503581287
  · exact prime_17520646718308761651703
  · exact prime_35041293895100411982967
  · exact prime_53917788955420250865421
  · exact prime_57036999860165631842623
  · exact prime_60336660955433136406351
  · exact prime_87762416054060474957647
  · exact prime_91093684069060194970621
  · exact prime_114073999773451109268991
  · exact prime_117926762237962366222207
  · exact prime_140165173746470093213623
  · exact prime_202283778371677490937853
  · exact prime_235853524475924732444413
  · exact prime_239461034749679768948911
  · exact prime_255308116139494302809983
  · exact prime_271981677421906042716751
  · exact prime_296547839236551427688413
  · exact prime_331851635537959957370323
  · exact prime_371358321973635051420991
  · exact prime_543963354843812085433501
  · exact prime_571404709088399468910847
  · exact prime_593095670727597189855691
  · exact prime_627406935769849692972061
  · exact prime_663703262391977082609661
  · exact prime_770908455605585512674931
  · exact prime_791219425227363033347071
  · exact prime_855944496988117465063423
  · exact prime_885413500643748100440061
  · exact prime_1186191341455798014309631
  · exact prime_1254813997507323646333951
  · exact prime_1327406542818340180588543
  · exact prime_1571367446443149456572173
  · exact prime_1825183993901852376292147
  · exact prime_1886828195807397859555327
  · exact prime_1915688278889500021618687
  · exact prime_1995983545048621501322707
  · exact prime_1995983545048621501322743
  · exact prime_2242643004939868120804147
  · exact prime_2650699191257238008233741
  · exact prime_3059542147760114316681391
  · exact prime_3541654002574992401758207
  · exact prime_3567284557698361578221791
  · exact prime_3650367991050600437972287
  · exact prime_4980041209378758845262643
  · exact prime_5019255987694575602150911
  · exact prime_5019255987694575602212687
  · exact prime_5309626168607359317925183
  · exact prime_5616794627116874309042047
  · exact prime_6375562496258772745646167
  · exact prime_8169883094490750468410167
  · exact prime_8970572019759472483216591
  · exact prime_8970572137458044237769523
  · exact prime_9206916948100224388164403
  · exact prime_9273546379485389180895223
  · exact prime_10377555076940688227544271
  · exact prime_10602796765028952032934967
  · exact prime_11022335772356283591445261
  · exact prime_11233589239702460305485007
  · exact prime_11233589239702460305498111
  · exact prime_13048104756007138176826147
  · exact prime_13695111951809879441014783
  · exact prime_16339766181373686927327187
  · exact prime_17284992449924083934638093
  · exact prime_21238504685082634939750573
  · exact prime_23319983427649720469553151
  · exact prime_24476337182972976403480333
  · exact prime_27605907945161120219346943
  · exact prime_29202943942003483972947967
  · exact prime_32679532362730743741292051
  · exact prime_33919972491693442354511743
  · exact prime_37958123424615855290093791
  · exact prime_39840329656477971558875233
  · exact prime_42476887265389505509064527
  · exact prime_42477008793086533287018367
  · exact prime_44934352490674414150811647
  · exact prime_49338141158757472811195647
  · exact prime_52111542413472831843761107
  · exact prime_53192736038273885736525823
  · exact prime_58405887880410622697925427
  · exact prime_58405887884006967945723391
  · exact prime_61302024895918020850961203
  · exact prime_71203889984235387733494271
  · exact prime_78480260269363954720879423
  · exact prime_80307866039808001878569791
  · exact prime_87823276023035245826490367
  · exact prime_95067730554074187268772863
  · exact prime_98523384875472072704605603

end OMA.Erdos1052Z11SixthSourcePrimes
