import Erdos1052Z11FourthHighCorePrimes
import Erdos1052Z11FourthHighSourcePrime
import Erdos1052Z11SuppliesFirstSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthSourcePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_47 prime_59 from Erdos1052Z11Core46CandidatePrimes
open private prime_61 prime_67 prime_73 prime_79 from Erdos1052Z11Core46CandidatePrimes
open private prime_83 prime_89 prime_101 prime_109 from Erdos1052Z11Core46CandidatePrimes
open private prime_131 prime_137 prime_151 prime_181 from Erdos1052Z11Core46CandidatePrimes
open private prime_197 prime_227 prime_229 prime_269 from Erdos1052Z11Core46CandidatePrimes
open private prime_313 prime_337 prime_383 prime_397 from Erdos1052Z11Core46CandidatePrimes
open private prime_419 prime_463 prime_683 prime_857 from Erdos1052Z11Core46CandidatePrimes
open private prime_1087 prime_2161 prime_2203 from Erdos1052Z11Core46CandidatePrimes
open private prime_257 prime_293 prime_1061 from Erdos1052Z11FourthHighCorePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_701 : Nat.Prime 701 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_941 : Nat.Prime 941 := by norm_num
private theorem prime_977 : Nat.Prime 977 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1187 : Nat.Prime 1187 := by norm_num
private theorem prime_1193 : Nat.Prime 1193 := by norm_num
private theorem prime_1303 : Nat.Prime 1303 := by norm_num
private theorem prime_1789 : Nat.Prime 1789 := by norm_num
private theorem prime_2039 : Nat.Prime 2039 := by norm_num
private theorem prime_2903 : Nat.Prime 2903 := by norm_num
private theorem prime_2939 : Nat.Prime 2939 := by norm_num
private theorem prime_3019 : Nat.Prime 3019 := by norm_num
private theorem prime_3461 : Nat.Prime 3461 := by norm_num
private theorem prime_3853 : Nat.Prime 3853 := by norm_num
private theorem prime_4463 : Nat.Prime 4463 := by norm_num
private theorem prime_5807 : Nat.Prime 5807 := by norm_num
private theorem prime_6089 : Nat.Prime 6089 := by norm_num
private theorem prime_6827 : Nat.Prime 6827 := by norm_num
private theorem prime_7103 : Nat.Prime 7103 := by norm_num
private theorem prime_8527 : Nat.Prime 8527 := by norm_num

private theorem prime_1149339649797187947661 : Nat.Prime 1149339649797187947661 :=
  Erdos1052Z11SuppliesFirstSieve.q_prime_of_mem_pairCandidates (b := 0) (p := 574669824898593973831) (by decide +kernel)

private theorem prime_57036999860165631842623 : Nat.Prime 57036999860165631842623 :=
  Erdos1052Z11FourthHighSourcePrime.high_source_prime

private theorem prime_15427 : Nat.Prime 15427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 3, 3, 857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_857

private theorem prime_268244677 : Nat.Prime 268244677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 3, 3, 7, 23, 15427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_23
  · exact prime_15427

private theorem prime_11833 : Nat.Prime 11833 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 17, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_29

private theorem prime_4685869 : Nat.Prime 4685869 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 3, 11, 11833] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_11833

private theorem prime_674765137 : Nat.Prime 674765137 := by
  apply prime_of_lucas_list (a := 10) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 4685869] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_4685869

private theorem prime_17520646718308761651703 : Nat.Prime 17520646718308761651703 := by
  apply prime_of_lucas_list (a := 5) (fuel := 74) (by decide +kernel)
    [2, 3, 13, 17, 73, 268244677, 674765137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_17
  · exact prime_73
  · exact prime_268244677
  · exact prime_674765137

private theorem prime_16619 : Nat.Prime 16619 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 7, 1187] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1187

private theorem prime_1695139 : Nat.Prime 1695139 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 17, 16619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_16619

private theorem prime_7240522753 : Nat.Prime 7240522753 := by
  apply prime_of_lucas_list (a := 10) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 227, 3461] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_3
  · exact prime_227
  · exact prime_3461

private theorem prime_16971785333033 : Nat.Prime 16971785333033 := by
  apply prime_of_lucas_list (a := 3) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 293, 7240522753] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_293
  · exact prime_7240522753

private theorem prime_35041293895100411982967 : Nat.Prime 35041293895100411982967 := by
  apply prime_of_lucas_list (a := 5) (fuel := 75) (by decide +kernel)
    [2, 3, 7, 29, 1695139, 16971785333033] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_29
  · exact prime_1695139
  · exact prime_16971785333033

private theorem prime_191903 : Nat.Prime 191903 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 229, 419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_229
  · exact prime_419

private theorem prime_435562215469 : Nat.Prime 435562215469 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 2, 3, 61, 389, 397, 3853] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_389
  · exact prime_397
  · exact prime_3853

private theorem prime_53917788955420250865421 : Nat.Prime 53917788955420250865421 := by
  apply prime_of_lucas_list (a := 10) (fuel := 76) (by decide +kernel)
    [2, 2, 3, 5, 13, 827, 191903, 435562215469] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_827
  · exact prime_191903
  · exact prime_435562215469

private theorem prime_2728761941 : Nat.Prime 2728761941 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 5, 43, 1093, 2903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_1093
  · exact prime_2903

private theorem prime_63577 : Nat.Prime 63577 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 3, 883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_883

private theorem prime_2303267557 : Nat.Prime 2303267557 := by
  apply prime_of_lucas_list (a := 6) (fuel := 32) (by decide +kernel)
    [2, 2, 3, 3019, 63577] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3019
  · exact prime_63577

private theorem prime_147409123649 : Nat.Prime 147409123649 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2303267557] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2303267557

private theorem prime_60336660955433136406351 : Nat.Prime 60336660955433136406351 := by
  apply prime_of_lucas_list (a := 3) (fuel := 76) (by decide +kernel)
    [2, 3, 5, 5, 2728761941, 147409123649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_2728761941
  · exact prime_147409123649

private theorem prime_85237 : Nat.Prime 85237 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 7103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7103

private theorem prime_24781 : Nat.Prime 24781 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 5, 7, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_59

private theorem prime_50386711681 : Nat.Prime 50386711681 := by
  apply prime_of_lucas_list (a := 13) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 353, 24781] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_353
  · exact prime_24781

private theorem prime_87762416054060474957647 : Nat.Prime 87762416054060474957647 := by
  apply prime_of_lucas_list (a := 5) (fuel := 77) (by decide +kernel)
    [2, 3, 3, 3, 3, 13, 31, 313, 85237, 50386711681] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_31
  · exact prime_313
  · exact prime_85237
  · exact prime_50386711681

private theorem prime_305679041 : Nat.Prime 305679041 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 17, 83, 677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_17
  · exact prime_83
  · exact prime_677

private theorem prime_640703269937 : Nat.Prime 640703269937 := by
  apply prime_of_lucas_list (a := 3) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 2, 131, 305679041] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_131
  · exact prime_305679041

private theorem prime_114073999773451109268991 : Nat.Prime 114073999773451109268991 := by
  apply prime_of_lucas_list (a := 3) (fuel := 77) (by decide +kernel)
    [2, 3, 5, 19, 43, 1193, 6089, 640703269937] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_43
  · exact prime_1193
  · exact prime_6089
  · exact prime_640703269937

private theorem prime_319819 : Nat.Prime 319819 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 151, 353] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_151
  · exact prime_353

private theorem prime_39381247 : Nat.Prime 39381247 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 3, 3, 29, 37, 2039] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_29
  · exact prime_37
  · exact prime_2039

private theorem prime_236287483 : Nat.Prime 236287483 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 3, 39381247] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_39381247

private theorem prime_3780599729 : Nat.Prime 3780599729 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 236287483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_236287483

private theorem prime_202821614261393 : Nat.Prime 202821614261393 := by
  apply prime_of_lucas_list (a := 3) (fuel := 48) (by decide +kernel)
    [2, 2, 2, 2, 7, 479, 3780599729] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_479
  · exact prime_3780599729

private theorem prime_117926762237962366222207 : Nat.Prime 117926762237962366222207 := by
  apply prime_of_lucas_list (a := 7) (fuel := 77) (by decide +kernel)
    [2, 3, 3, 101, 319819, 202821614261393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_101
  · exact prime_319819
  · exact prime_202821614261393

private theorem prime_34471 : Nat.Prime 34471 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 5, 383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_383

private theorem prime_206827 : Nat.Prime 206827 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 34471] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_34471

private theorem prime_75285029 : Nat.Prime 75285029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 7, 13, 206827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_206827

private theorem prime_7610111871437 : Nat.Prime 7610111871437 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 2, 37, 683, 75285029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_37
  · exact prime_683
  · exact prime_75285029

private theorem prime_129782847855486599 : Nat.Prime 129782847855486599 := by
  apply prime_of_lucas_list (a := 7) (fuel := 57) (by decide +kernel)
    [2, 8527, 7610111871437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_8527
  · exact prime_7610111871437

private theorem prime_239461034749679768948911 : Nat.Prime 239461034749679768948911 := by
  apply prime_of_lucas_list (a := 6) (fuel := 78) (by decide +kernel)
    [2, 3, 3, 5, 13, 19, 83, 129782847855486599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_19
  · exact prime_83
  · exact prime_129782847855486599

private theorem prime_13219 : Nat.Prime 13219 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 2203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2203

private theorem prime_238921 : Nat.Prime 238921 := by
  apply prime_of_lucas_list (a := 23) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 3, 5, 11, 181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_181

private theorem prime_16724471 : Nat.Prime 16724471 := by
  apply prime_of_lucas_list (a := 11) (fuel := 24) (by decide +kernel)
    [2, 5, 7, 238921] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_238921

private theorem prime_28771 : Nat.Prime 28771 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 5, 7, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_137

private theorem prime_139369 : Nat.Prime 139369 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 3, 5807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5807

private theorem prime_192469703953 : Nat.Prime 192469703953 := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 2, 3, 28771, 139369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_28771
  · exact prime_139369

private theorem prime_255308116139494302809983 : Nat.Prime 255308116139494302809983 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 3, 13219, 16724471, 192469703953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13219
  · exact prime_16724471
  · exact prime_192469703953

private theorem prime_206667947 : Nat.Prime 206667947 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 17, 17, 337, 1061] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_17
  · exact prime_337
  · exact prime_1061

private theorem prime_347813 : Nat.Prime 347813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 89, 977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_89
  · exact prime_977

private theorem prime_37334247421 : Nat.Prime 37334247421 := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide +kernel)
    [2, 2, 3, 5, 1789, 347813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1789
  · exact prime_347813

private theorem prime_271981677421906042716751 : Nat.Prime 271981677421906042716751 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 3, 5, 5, 5, 47, 206667947, 37334247421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_47
  · exact prime_206667947
  · exact prime_37334247421

private theorem prime_2144383 : Nat.Prime 2144383 := by
  apply prime_of_lucas_list (a := 10) (fuel := 22) (by decide +kernel)
    [2, 3, 23, 41, 379] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_41
  · exact prime_379

private theorem prime_33774032251 : Nat.Prime 33774032251 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 3, 3, 5, 5, 5, 7, 2144383] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_2144383

private theorem prime_121518968039099 : Nat.Prime 121518968039099 := by
  apply prime_of_lucas_list (a := 7) (fuel := 47) (by decide +kernel)
    [2, 7, 257, 33774032251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_257
  · exact prime_33774032251

private theorem prime_371358321973635051420991 : Nat.Prime 371358321973635051420991 := by
  apply prime_of_lucas_list (a := 19) (fuel := 79) (by decide +kernel)
    [2, 3, 5, 43, 347, 6827, 121518968039099] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_347
  · exact prime_6827
  · exact prime_121518968039099

private theorem prime_18749 : Nat.Prime 18749 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 43, 109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_43
  · exact prime_109

private theorem prime_11093 : Nat.Prime 11093 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 47, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_47
  · exact prime_59

private theorem prime_599023 : Nat.Prime 599023 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 3, 11093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11093

private theorem prime_550733 : Nat.Prime 550733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 7, 13, 17, 89] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_13
  · exact prime_17
  · exact prime_89

private theorem prime_1101467 : Nat.Prime 1101467 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 550733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_550733

private theorem prime_41855747 : Nat.Prime 41855747 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 19, 1101467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_1101467

private theorem prime_571404709088399468910847 : Nat.Prime 571404709088399468910847 := by
  apply prime_of_lucas_list (a := 5) (fuel := 79) (by decide +kernel)
    [2, 3, 17, 17, 701, 18749, 599023, 41855747] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_17
  · exact prime_701
  · exact prime_18749
  · exact prime_599023
  · exact prime_41855747

private theorem prime_5981241193 : Nat.Prime 5981241193 := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 3, 19, 2939, 4463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_2939
  · exact prime_4463

private theorem prime_6178607 : Nat.Prime 6178607 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 7, 7, 67, 941] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_7
  · exact prime_67
  · exact prime_941

private theorem prime_49428857 : Nat.Prime 49428857 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 6178607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_6178607

private theorem prime_24912143929 : Nat.Prime 24912143929 := by
  apply prime_of_lucas_list (a := 11) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 49428857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_49428857

private theorem prime_791219425227363033347071 : Nat.Prime 791219425227363033347071 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 3, 5, 59, 5981241193, 24912143929] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_59
  · exact prime_5981241193
  · exact prime_24912143929

private theorem prime_46099 : Nat.Prime 46099 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 13, 197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_197

private theorem prime_26641 : Nat.Prime 26641 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 5, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_37

private theorem prime_24785241223 : Nat.Prime 24785241223 := by
  apply prime_of_lucas_list (a := 6) (fuel := 35) (by decide +kernel)
    [2, 3, 7, 17, 1303, 26641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_17
  · exact prime_1303
  · exact prime_26641

private theorem prime_855944496988117465063423 : Nat.Prime 855944496988117465063423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 7, 61, 269, 1087, 46099, 24785241223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_61
  · exact prime_269
  · exact prime_1087
  · exact prime_46099
  · exact prime_24785241223

private theorem prime_21611 : Nat.Prime 21611 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 5, 2161] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_2161

private theorem prime_43223 : Nat.Prime 43223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 21611] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_21611

private theorem prime_246317 : Nat.Prime 246317 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 7, 19, 463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_463

private theorem prime_35469649 : Nat.Prime 35469649 := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 246317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_246317

private theorem prime_3192268411 : Nat.Prime 3192268411 := by
  apply prime_of_lucas_list (a := 12) (fuel := 32) (by decide +kernel)
    [2, 3, 3, 5, 35469649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_35469649

private theorem prime_551406907168853 : Nat.Prime 551406907168853 := by
  apply prime_of_lucas_list (a := 2) (fuel := 49) (by decide +kernel)
    [2, 2, 7, 31, 199, 3192268411] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_31
  · exact prime_199
  · exact prime_3192268411

private theorem prime_1186191341455798014309631 : Nat.Prime 1186191341455798014309631 := by
  apply prime_of_lucas_list (a := 12) (fuel := 80) (by decide +kernel)
    [2, 3, 3, 5, 7, 79, 43223, 551406907168853] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_79
  · exact prime_43223
  · exact prime_551406907168853

/-- The supplying prime values in the two candidate pair tables. -/
def fifthSourcePrimes : Finset ℕ :=
  {1149339649797187947661, 17520646718308761651703, 35041293895100411982967, 53917788955420250865421,
    57036999860165631842623, 60336660955433136406351, 87762416054060474957647, 114073999773451109268991,
    117926762237962366222207, 239461034749679768948911, 255308116139494302809983, 271981677421906042716751,
    371358321973635051420991, 571404709088399468910847, 791219425227363033347071, 855944496988117465063423,
    1186191341455798014309631}

/-- Every listed supplying candidate is prime. -/
theorem prime_of_mem_fifthSourcePrimes {p : ℕ} (hp : p ∈ fifthSourcePrimes) : p.Prime := by
  simp only [fifthSourcePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_1149339649797187947661
  · exact prime_17520646718308761651703
  · exact prime_35041293895100411982967
  · exact prime_53917788955420250865421
  · exact prime_57036999860165631842623
  · exact prime_60336660955433136406351
  · exact prime_87762416054060474957647
  · exact prime_114073999773451109268991
  · exact prime_117926762237962366222207
  · exact prime_239461034749679768948911
  · exact prime_255308116139494302809983
  · exact prime_271981677421906042716751
  · exact prime_371358321973635051420991
  · exact prime_571404709088399468910847
  · exact prime_791219425227363033347071
  · exact prime_855944496988117465063423
  · exact prime_1186191341455798014309631

end OMA.Erdos1052Z11FifthSourcePrimes
