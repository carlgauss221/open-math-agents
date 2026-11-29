import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core46CandidatePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_587 : Nat.Prime 587 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_839 : Nat.Prime 839 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_947 : Nat.Prime 947 := by norm_num
private theorem prime_983 : Nat.Prime 983 := by norm_num
private theorem prime_1013 : Nat.Prime 1013 := by norm_num
private theorem prime_1063 : Nat.Prime 1063 := by norm_num
private theorem prime_1069 : Nat.Prime 1069 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1103 : Nat.Prime 1103 := by norm_num
private theorem prime_1117 : Nat.Prime 1117 := by norm_num
private theorem prime_1171 : Nat.Prime 1171 := by norm_num
private theorem prime_1181 : Nat.Prime 1181 := by norm_num
private theorem prime_1217 : Nat.Prime 1217 := by norm_num
private theorem prime_1289 : Nat.Prime 1289 := by norm_num
private theorem prime_1409 : Nat.Prime 1409 := by norm_num
private theorem prime_1499 : Nat.Prime 1499 := by norm_num
private theorem prime_1511 : Nat.Prime 1511 := by norm_num
private theorem prime_1549 : Nat.Prime 1549 := by norm_num
private theorem prime_1559 : Nat.Prime 1559 := by norm_num
private theorem prime_1607 : Nat.Prime 1607 := by norm_num
private theorem prime_1847 : Nat.Prime 1847 := by norm_num
private theorem prime_1979 : Nat.Prime 1979 := by norm_num
private theorem prime_2011 : Nat.Prime 2011 := by norm_num
private theorem prime_2111 : Nat.Prime 2111 := by norm_num
private theorem prime_2131 : Nat.Prime 2131 := by norm_num
private theorem prime_2161 : Nat.Prime 2161 := by norm_num
private theorem prime_2203 : Nat.Prime 2203 := by norm_num
private theorem prime_2221 : Nat.Prime 2221 := by norm_num
private theorem prime_2741 : Nat.Prime 2741 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_3001 : Nat.Prime 3001 := by norm_num
private theorem prime_3089 : Nat.Prime 3089 := by norm_num
private theorem prime_3251 : Nat.Prime 3251 := by norm_num
private theorem prime_3547 : Nat.Prime 3547 := by norm_num
private theorem prime_3617 : Nat.Prime 3617 := by norm_num
private theorem prime_3709 : Nat.Prime 3709 := by norm_num
private theorem prime_4051 : Nat.Prime 4051 := by norm_num
private theorem prime_4421 : Nat.Prime 4421 := by norm_num
private theorem prime_4567 : Nat.Prime 4567 := by norm_num
private theorem prime_4603 : Nat.Prime 4603 := by norm_num
private theorem prime_4723 : Nat.Prime 4723 := by norm_num
private theorem prime_4751 : Nat.Prime 4751 := by norm_num
private theorem prime_5113 : Nat.Prime 5113 := by norm_num
private theorem prime_5189 : Nat.Prime 5189 := by norm_num
private theorem prime_5689 : Nat.Prime 5689 := by norm_num
private theorem prime_5881 : Nat.Prime 5881 := by norm_num
private theorem prime_6229 : Nat.Prime 6229 := by norm_num
private theorem prime_6317 : Nat.Prime 6317 := by norm_num
private theorem prime_7001 : Nat.Prime 7001 := by norm_num
private theorem prime_7193 : Nat.Prime 7193 := by norm_num
private theorem prime_7309 : Nat.Prime 7309 := by norm_num
private theorem prime_7691 : Nat.Prime 7691 := by norm_num
private theorem prime_7789 : Nat.Prime 7789 := by norm_num
private theorem prime_7927 : Nat.Prime 7927 := by norm_num
private theorem prime_8011 : Nat.Prime 8011 := by norm_num
private theorem prime_8233 : Nat.Prime 8233 := by norm_num
private theorem prime_9733 : Nat.Prime 9733 := by norm_num

private theorem prime_15923 : Nat.Prime 15923 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 19, 419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_419

private theorem prime_31847 : Nat.Prime 31847 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 15923] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_15923

private theorem prime_52802327 : Nat.Prime 52802327 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 829, 31847] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_829
  · exact prime_31847

private theorem prime_46994071031 : Nat.Prime 46994071031 := by
  apply prime_of_lucas_list (a := 26) (fuel := 36) (by decide +kernel)
    [2, 5, 89, 52802327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_89
  · exact prime_52802327

private theorem prime_17199829997347 : Nat.Prime 17199829997347 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 3, 61, 46994071031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_46994071031

private theorem prime_62331255119565671263 : Nat.Prime 62331255119565671263 := by
  apply prime_of_lucas_list (a := 3) (fuel := 66) (by decide +kernel)
    [2, 3, 19, 83, 383, 17199829997347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_83
  · exact prime_383
  · exact prime_17199829997347

private theorem prime_21893 : Nat.Prime 21893 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 13, 421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_421

private theorem prime_1164488671 : Nat.Prime 1164488671 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 3, 3, 3, 5, 197, 21893] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_197
  · exact prime_21893

private theorem prime_13973864053 : Nat.Prime 13973864053 := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide +kernel)
    [2, 2, 3, 1164488671] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1164488671

private theorem prime_70243201813508792023 : Nat.Prime 70243201813508792023 := by
  apply prime_of_lucas_list (a := 3) (fuel := 66) (by decide +kernel)
    [2, 3, 29, 3709, 7789, 13973864053] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_3709
  · exact prime_7789
  · exact prime_13973864053

private theorem prime_147451 : Nat.Prime 147451 := by
  apply prime_of_lucas_list (a := 14) (fuel := 18) (by decide +kernel)
    [2, 3, 5, 5, 983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_983

private theorem prime_124334811829 : Nat.Prime 124334811829 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 2, 3, 3, 59, 397, 147451] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_59
  · exact prime_397
  · exact prime_147451

private theorem prime_1243348118291 : Nat.Prime 1243348118291 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 5, 124334811829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_124334811829

private theorem prime_81018465710462545231 : Nat.Prime 81018465710462545231 := by
  apply prime_of_lucas_list (a := 7) (fuel := 67) (by decide +kernel)
    [2, 3, 3, 3, 5, 7, 23, 1499, 1243348118291] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_1499
  · exact prime_1243348118291

private theorem prime_233201 : Nat.Prime 233201 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 5, 5, 11, 53] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_11
  · exact prime_53

private theorem prime_575401 : Nat.Prime 575401 := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 5, 5, 7, 137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_137

private theorem prime_125269 : Nat.Prime 125269 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 11, 13, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_73

private theorem prime_18539813 : Nat.Prime 18539813 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 37, 125269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_37
  · exact prime_125269

private theorem prime_104485412229994807747 : Nat.Prime 104485412229994807747 := by
  apply prime_of_lucas_list (a := 2) (fuel := 67) (by decide +kernel)
    [2, 3, 7, 233201, 575401, 18539813] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_233201
  · exact prime_575401
  · exact prime_18539813

private theorem prime_10499 : Nat.Prime 10499 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 29, 181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_181

private theorem prime_891749 : Nat.Prime 891749 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 11, 13, 1559] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_1559

private theorem prime_673174186109 : Nat.Prime 673174186109 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 2, 41, 4603, 891749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_4603
  · exact prime_891749

private theorem prime_111400390403704158943 : Nat.Prime 111400390403704158943 := by
  apply prime_of_lucas_list (a := 3) (fuel := 67) (by decide +kernel)
    [2, 3, 37, 71, 10499, 673174186109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_71
  · exact prime_10499
  · exact prime_673174186109

private theorem prime_32983 : Nat.Prime 32983 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 23, 239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_239

private theorem prime_33247 : Nat.Prime 33247 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 1847] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1847

private theorem prime_2558700203 : Nat.Prime 2558700203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 41, 107, 193, 1511] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_107
  · exact prime_193
  · exact prime_1511

private theorem prime_117845041088275939327 : Nat.Prime 117845041088275939327 := by
  apply prime_of_lucas_list (a := 5) (fuel := 67) (by decide +kernel)
    [2, 3, 7, 32983, 33247, 2558700203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_32983
  · exact prime_33247
  · exact prime_2558700203

private theorem prime_20283421 : Nat.Prime 20283421 := by
  apply prime_of_lucas_list (a := 23) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 5, 311, 1087] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_311
  · exact prime_1087

private theorem prime_177917354031751407391 : Nat.Prime 177917354031751407391 := by
  apply prime_of_lucas_list (a := 3) (fuel := 68) (by decide +kernel)
    [2, 3, 5, 31, 127, 167, 439, 1013, 20283421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_127
  · exact prime_167
  · exact prime_439
  · exact prime_1013
  · exact prime_20283421

private theorem prime_2236879 : Nat.Prime 2236879 := by
  apply prime_of_lucas_list (a := 13) (fuel := 22) (by decide +kernel)
    [2, 3, 3, 7, 41, 433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_41
  · exact prime_433

private theorem prime_11593 : Nat.Prime 11593 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_23

private theorem prime_14819683 : Nat.Prime 14819683 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 3, 17, 23, 6317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_23
  · exact prime_6317

private theorem prime_15118803481673 : Nat.Prime 15118803481673 := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 11, 11593, 14819683] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11593
  · exact prime_14819683

private theorem prime_202913604079687311403 : Nat.Prime 202913604079687311403 := by
  apply prime_of_lucas_list (a := 2) (fuel := 68) (by decide +kernel)
    [2, 3, 2236879, 15118803481673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2236879
  · exact prime_15118803481673

private theorem prime_15679 : Nat.Prime 15679 := by
  apply prime_of_lucas_list (a := 11) (fuel := 14) (by decide +kernel)
    [2, 3, 3, 13, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_67

private theorem prime_1787407 : Nat.Prime 1787407 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 3, 19, 15679] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_15679

private theorem prime_39343 : Nat.Prime 39343 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 3, 79, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_79
  · exact prime_83

private theorem prime_944233 : Nat.Prime 944233 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 39343] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_39343

private theorem prime_5665399 : Nat.Prime 5665399 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 3, 944233] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_944233

private theorem prime_222800780807521697791 : Nat.Prime 222800780807521697791 := by
  apply prime_of_lucas_list (a := 15) (fuel := 68) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 23, 1181, 1787407, 5665399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_1181
  · exact prime_1787407
  · exact prime_5665399

private theorem prime_14437 : Nat.Prime 14437 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 3, 401] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_401

private theorem prime_3089519 : Nat.Prime 3089519 := by
  apply prime_of_lucas_list (a := 11) (fuel := 22) (by decide +kernel)
    [2, 107, 14437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_107
  · exact prime_14437

private theorem prime_61790381 : Nat.Prime 61790381 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 5, 3089519] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_3089519

private theorem prime_314422407899058274303 : Nat.Prime 314422407899058274303 := by
  apply prime_of_lucas_list (a := 6) (fuel := 69) (by decide +kernel)
    [2, 3, 29, 53, 73, 2131, 3547, 61790381] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_53
  · exact prime_73
  · exact prime_2131
  · exact prime_3547
  · exact prime_61790381

private theorem prime_188443 : Nat.Prime 188443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 19, 19, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_19
  · exact prime_29

private theorem prime_64109 : Nat.Prime 64109 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 11, 31, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_31
  · exact prime_47

private theorem prime_19207 : Nat.Prime 19207 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 11, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_97

private theorem prime_2189599 : Nat.Prime 2189599 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 19, 19207] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_19207

private theorem prime_87583961 : Nat.Prime 87583961 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 5, 2189599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_2189599

private theorem prime_303205688410447 : Nat.Prime 303205688410447 := by
  apply prime_of_lucas_list (a := 5) (fuel := 49) (by decide +kernel)
    [2, 3, 3, 3, 64109, 87583961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_64109
  · exact prime_87583961

private theorem prime_342821937246779184127 : Nat.Prime 342821937246779184127 := by
  apply prime_of_lucas_list (a := 3) (fuel := 69) (by decide +kernel)
    [2, 3, 188443, 303205688410447] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_188443
  · exact prime_303205688410447

private theorem prime_274627 : Nat.Prime 274627 := by
  apply prime_of_lucas_list (a := 13) (fuel := 19) (by decide +kernel)
    [2, 3, 3, 11, 19, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_19
  · exact prime_73

private theorem prime_4707733 : Nat.Prime 4707733 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 23, 37, 461] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_37
  · exact prime_461

private theorem prime_383634630657928331263 : Nat.Prime 383634630657928331263 := by
  apply prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 3, 3, 7, 1069, 2203, 274627, 4707733] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_1069
  · exact prime_2203
  · exact prime_274627
  · exact prime_4707733

private theorem prime_190093 : Nat.Prime 190093 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 7, 31, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_31
  · exact prime_73

private theorem prime_82120177 : Nat.Prime 82120177 := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 190093] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_190093

private theorem prime_4594297064845541 : Nat.Prime 4594297064845541 := by
  apply prime_of_lucas_list (a := 2) (fuel := 53) (by decide +kernel)
    [2, 2, 5, 13, 107, 2011, 82120177] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_107
  · exact prime_2011
  · exact prime_82120177

private theorem prime_421232720687428272127 : Nat.Prime 421232720687428272127 := by
  apply prime_of_lucas_list (a := 3) (fuel := 69) (by decide +kernel)
    [2, 3, 7, 37, 59, 4594297064845541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37
  · exact prime_59
  · exact prime_4594297064845541

private theorem prime_90227 : Nat.Prime 90227 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 197, 229] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_197
  · exact prime_229

private theorem prime_170029 : Nat.Prime 170029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 3, 4723] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_4723

private theorem prime_867589 : Nat.Prime 867589 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 197, 367] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_197
  · exact prime_367

private theorem prime_900138300074263 : Nat.Prime 900138300074263 := by
  apply prime_of_lucas_list (a := 3) (fuel := 50) (by decide +kernel)
    [2, 3, 3, 3, 113, 170029, 867589] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_113
  · exact prime_170029
  · exact prime_867589

private theorem prime_487300670404803166207 : Nat.Prime 487300670404803166207 := by
  apply prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 3, 90227, 900138300074263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_90227
  · exact prime_900138300074263

private theorem prime_22153 : Nat.Prime 22153 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 13, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_71

private theorem prime_2546398739 : Nat.Prime 2546398739 := by
  apply prime_of_lucas_list (a := 6) (fuel := 32) (by decide +kernel)
    [2, 13, 4421, 22153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_4421
  · exact prime_22153

private theorem prime_134531338178849 : Nat.Prime 134531338178849 := by
  apply prime_of_lucas_list (a := 6) (fuel := 47) (by decide +kernel)
    [2, 2, 2, 2, 2, 13, 127, 2546398739] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_127
  · exact prime_2546398739

private theorem prime_166549796665415063 : Nat.Prime 166549796665415063 := by
  apply prime_of_lucas_list (a := 5) (fuel := 58) (by decide +kernel)
    [2, 619, 134531338178849] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_619
  · exact prime_134531338178849

private theorem prime_498650091216252698623 : Nat.Prime 498650091216252698623 := by
  apply prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 3, 499, 166549796665415063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_499
  · exact prime_166549796665415063

private theorem prime_1103639 : Nat.Prime 1103639 := by
  apply prime_of_lucas_list (a := 19) (fuel := 21) (by decide +kernel)
    [2, 41, 43, 313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_43
  · exact prime_313

private theorem prime_169049 : Nat.Prime 169049 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 11, 17, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_113

private theorem prime_5357839007 : Nat.Prime 5357839007 := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide +kernel)
    [2, 13, 23, 53, 169049] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_23
  · exact prime_53
  · exact prime_169049

private theorem prime_11380050050869 : Nat.Prime 11380050050869 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 2, 3, 3, 59, 5357839007] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_59
  · exact prime_5357839007

private theorem prime_527497616439822516223 : Nat.Prime 527497616439822516223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 3, 7, 1103639, 11380050050869] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_1103639
  · exact prime_11380050050869

private theorem prime_24001 : Nat.Prime 24001 := by
  apply prime_of_lucas_list (a := 14) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 5, 5, 5] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_5
  · exact prime_5
  · exact prime_5

private theorem prime_1809579397 : Nat.Prime 1809579397 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 3, 61, 103, 24001] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_103
  · exact prime_24001

private theorem prime_2214925181929 : Nat.Prime 2214925181929 := by
  apply prime_of_lucas_list (a := 7) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 3, 3, 17, 1809579397] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_1809579397

private theorem prime_150831975039001043 : Nat.Prime 150831975039001043 := by
  apply prime_of_lucas_list (a := 2) (fuel := 58) (by decide +kernel)
    [2, 79, 431, 2214925181929] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_431
  · exact prime_2214925181929

private theorem prime_574669824898593973831 : Nat.Prime 574669824898593973831 := by
  apply prime_of_lucas_list (a := 3) (fuel := 69) (by decide +kernel)
    [2, 3, 5, 127, 150831975039001043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_127
  · exact prime_150831975039001043

private theorem prime_455659 : Nat.Prime 455659 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 7, 19, 571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_571

private theorem prime_351691 : Nat.Prime 351691 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 5, 19, 617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_617

private theorem prime_9824839777 : Nat.Prime 9824839777 := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 97, 351691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_97
  · exact prime_351691

private theorem prime_850587566910128171 : Nat.Prime 850587566910128171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 60) (by decide +kernel)
    [2, 5, 19, 455659, 9824839777] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_455659
  · exact prime_9824839777

private theorem prime_648147725985517666303 : Nat.Prime 648147725985517666303 := by
  apply prime_of_lucas_list (a := 3) (fuel := 70) (by decide +kernel)
    [2, 3, 127, 850587566910128171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_127
  · exact prime_850587566910128171

private theorem prime_10169 : Nat.Prime 10169 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 31, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_41

private theorem prime_1647379 : Nat.Prime 1647379 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 3, 3, 3, 3, 10169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_10169

private theorem prime_244877 : Nat.Prime 244877 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 29, 2111] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_29
  · exact prime_2111

private theorem prime_1959017 : Nat.Prime 1959017 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 244877] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_244877

private theorem prime_1923437106000029 : Nat.Prime 1923437106000029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 51) (by decide +kernel)
    [2, 2, 149, 1647379, 1959017] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_149
  · exact prime_1647379
  · exact prime_1959017

private theorem prime_70205454369001058501 : Nat.Prime 70205454369001058501 := by
  apply prime_of_lucas_list (a := 2) (fuel := 66) (by decide +kernel)
    [2, 2, 5, 5, 5, 73, 1923437106000029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_73
  · exact prime_1923437106000029

private theorem prime_842465452428012702013 : Nat.Prime 842465452428012702013 := by
  apply prime_of_lucas_list (a := 2) (fuel := 70) (by decide +kernel)
    [2, 2, 3, 70205454369001058501] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_70205454369001058501

private theorem prime_10874119 : Nat.Prime 10874119 := by
  apply prime_of_lucas_list (a := 11) (fuel := 24) (by decide +kernel)
    [2, 3, 17, 19, 31, 181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_19
  · exact prime_31
  · exact prime_181

private theorem prime_293977961 : Nat.Prime 293977961 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 5, 31, 79, 3001] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_79
  · exact prime_3001

private theorem prime_891203123142730227457 : Nat.Prime 891203123142730227457 := by
  apply prime_of_lucas_list (a := 10) (fuel := 70) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 11, 10874119, 293977961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_11
  · exact prime_10874119
  · exact prime_293977961

private theorem prime_40427 : Nat.Prime 40427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 17, 29, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_29
  · exact prime_41

private theorem prime_32933 : Nat.Prime 32933 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 8233] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_8233

private theorem prime_197599 : Nat.Prime 197599 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 32933] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_32933

private theorem prime_56681 : Nat.Prime 56681 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 5, 13, 109] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_109

private theorem prime_113363 : Nat.Prime 113363 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 56681] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_56681

private theorem prime_2720713 : Nat.Prime 2720713 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 113363] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_113363

private theorem prime_921302829984080986111 : Nat.Prime 921302829984080986111 := by
  apply prime_of_lucas_list (a := 3) (fuel := 70) (by decide +kernel)
    [2, 3, 3, 3, 5, 157, 40427, 197599, 2720713] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_157
  · exact prime_40427
  · exact prime_197599
  · exact prime_2720713

private theorem prime_118429 : Nat.Prime 118429 := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 71, 139] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_71
  · exact prime_139

private theorem prime_430697 : Nat.Prime 430697 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 7, 7691] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_7691

private theorem prime_46515277 : Nat.Prime 46515277 := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 3, 3, 430697] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_430697

private theorem prime_837274987 : Nat.Prime 837274987 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 3, 3, 46515277] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_46515277

private theorem prime_935394667426513682431 : Nat.Prime 935394667426513682431 := by
  apply prime_of_lucas_list (a := 3) (fuel := 70) (by decide +kernel)
    [2, 3, 5, 7, 29, 1549, 118429, 837274987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_29
  · exact prime_1549
  · exact prime_118429
  · exact prime_837274987

private theorem prime_54013 : Nat.Prime 54013 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 7, 643] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_643

private theorem prime_156205597 : Nat.Prime 156205597 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 2, 3, 241, 54013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_241
  · exact prime_54013

private theorem prime_9997158209 : Nat.Prime 9997158209 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 156205597] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_156205597

private theorem prime_942757631008264484863 : Nat.Prime 942757631008264484863 := by
  apply prime_of_lucas_list (a := 7) (fuel := 70) (by decide +kernel)
    [2, 3, 61, 251, 919, 1117, 9997158209] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61
  · exact prime_251
  · exact prime_919
  · exact prime_1117
  · exact prime_9997158209

private theorem prime_50780231 : Nat.Prime 50780231 := by
  apply prime_of_lucas_list (a := 13) (fuel := 26) (by decide +kernel)
    [2, 5, 83, 193, 317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_83
  · exact prime_193
  · exact prime_317

private theorem prime_1866373 : Nat.Prime 1866373 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 2, 3, 43, 3617] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_3617

private theorem prime_7043691703 : Nat.Prime 7043691703 := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide +kernel)
    [2, 3, 17, 37, 1866373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_37
  · exact prime_1866373

private theorem prime_42262150219 : Nat.Prime 42262150219 := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide +kernel)
    [2, 3, 7043691703] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7043691703

private theorem prime_1197513616878056488663 : Nat.Prime 1197513616878056488663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 71) (by decide +kernel)
    [2, 3, 3, 31, 50780231, 42262150219] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_50780231
  · exact prime_42262150219

private theorem prime_228049 : Nat.Prime 228049 := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 3, 4751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_4751

private theorem prime_1255811 : Nat.Prime 1255811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 5, 31, 4051] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_4051

private theorem prime_1079997461 : Nat.Prime 1079997461 := by
  apply prime_of_lucas_list (a := 10) (fuel := 31) (by decide +kernel)
    [2, 2, 5, 43, 1255811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_43
  · exact prime_1255811

private theorem prime_1360574061077725959937 : Nat.Prime 1360574061077725959937 := by
  apply prime_of_lucas_list (a := 5) (fuel := 71) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 7193, 228049, 1079997461] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_7193
  · exact prime_228049
  · exact prime_1079997461

private theorem prime_656743033 : Nat.Prime 656743033 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 11, 47, 5881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_47
  · exact prime_5881

private theorem prime_30501773424653 : Nat.Prime 30501773424653 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 2, 17, 683, 656743033] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_683
  · exact prime_656743033

private theorem prime_36480121015884989 : Nat.Prime 36480121015884989 := by
  apply prime_of_lucas_list (a := 2) (fuel := 56) (by decide +kernel)
    [2, 2, 13, 23, 30501773424653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_23
  · exact prime_30501773424653

private theorem prime_1371287748987116736511 : Nat.Prime 1371287748987116736511 := by
  apply prime_of_lucas_list (a := 3) (fuel := 71) (by decide +kernel)
    [2, 3, 5, 7, 179, 36480121015884989] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_179
  · exact prime_36480121015884989

private theorem prime_12433 : Nat.Prime 12433 := by
  apply prime_of_lucas_list (a := 13) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 3, 7, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_37

private theorem prime_73553629 : Nat.Prime 73553629 := by
  apply prime_of_lucas_list (a := 11) (fuel := 27) (by decide +kernel)
    [2, 2, 3, 17, 29, 12433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_29
  · exact prime_12433

private theorem prime_1383661801 : Nat.Prime 1383661801 := by
  apply prime_of_lucas_list (a := 13) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 5, 167, 4603] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_167
  · exact prime_4603

private theorem prime_1534538522631621049663 : Nat.Prime 1534538522631621049663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 71) (by decide +kernel)
    [2, 3, 7, 359, 73553629, 1383661801] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_359
  · exact prime_73553629
  · exact prime_1383661801

private theorem prime_15443 : Nat.Prime 15443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 7, 1103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1103

private theorem prime_84313 : Nat.Prime 84313 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 3, 3, 1171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1171

private theorem prime_3607866961527599 : Nat.Prime 3607866961527599 := by
  apply prime_of_lucas_list (a := 7) (fuel := 52) (by decide +kernel)
    [2, 7, 11, 19, 947, 15443, 84313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_11
  · exact prime_19
  · exact prime_947
  · exact prime_15443
  · exact prime_84313

private theorem prime_28617600738836915269 : Nat.Prime 28617600738836915269 := by
  apply prime_of_lucas_list (a := 10) (fuel := 65) (by decide +kernel)
    [2, 2, 3, 661, 3607866961527599] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_661
  · exact prime_3607866961527599

private theorem prime_1545350439897193424527 : Nat.Prime 1545350439897193424527 := by
  apply prime_of_lucas_list (a := 5) (fuel := 71) (by decide +kernel)
    [2, 3, 3, 3, 28617600738836915269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_28617600738836915269

private theorem prime_170369 : Nat.Prime 170369 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 11, 11, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_11
  · exact prime_11
  · exact prime_11

private theorem prime_67157 : Nat.Prime 67157 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 103, 163] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_103
  · exact prime_163

private theorem prime_1161010217 : Nat.Prime 1161010217 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 2161, 67157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2161
  · exact prime_67157

private theorem prime_1684930904856882839551 : Nat.Prime 1684930904856882839551 := by
  apply prime_of_lucas_list (a := 3) (fuel := 71) (by decide +kernel)
    [2, 3, 5, 5, 109, 521, 170369, 1161010217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_109
  · exact prime_521
  · exact prime_170369
  · exact prime_1161010217

private theorem prime_18593 : Nat.Prime 18593 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 7, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_83

private theorem prime_26431 : Nat.Prime 26431 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 5, 881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_881

private theorem prime_12757 : Nat.Prime 12757 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 1063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1063

private theorem prime_306169 : Nat.Prime 306169 := by
  apply prime_of_lucas_list (a := 13) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 12757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_12757

private theorem prime_1224677 : Nat.Prime 1224677 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 2, 306169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_306169

private theorem prime_1729323243444820508671 : Nat.Prime 1729323243444820508671 := by
  apply prime_of_lucas_list (a := 19) (fuel := 71) (by decide +kernel)
    [2, 3, 5, 19, 71, 71, 18593, 26431, 1224677] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_19
  · exact prime_71
  · exact prime_71
  · exact prime_18593
  · exact prime_26431
  · exact prime_1224677

private theorem prime_899851 : Nat.Prime 899851 := by
  apply prime_of_lucas_list (a := 19) (fuel := 20) (by decide +kernel)
    [2, 3, 5, 5, 7, 857] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_857

private theorem prime_25841 : Nat.Prime 25841 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 5, 17, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_19

private theorem prime_8734259 : Nat.Prime 8734259 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 13, 13, 25841] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_13
  · exact prime_25841

private theorem prime_332432442889966540117 : Nat.Prime 332432442889966540117 := by
  apply prime_of_lucas_list (a := 2) (fuel := 69) (by decide +kernel)
    [2, 2, 3, 3, 23, 23, 2221, 899851, 8734259] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_23
  · exact prime_23
  · exact prime_2221
  · exact prime_899851
  · exact prime_8734259

private theorem prime_1994594657339799240703 : Nat.Prime 1994594657339799240703 := by
  apply prime_of_lucas_list (a := 3) (fuel := 71) (by decide +kernel)
    [2, 3, 332432442889966540117] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_332432442889966540117

private theorem prime_1503961 : Nat.Prime 1503961 := by
  apply prime_of_lucas_list (a := 17) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 3, 5, 83, 151] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_83
  · exact prime_151

private theorem prime_421109081 : Nat.Prime 421109081 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 5, 7, 1503961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_1503961

private theorem prime_40436219 : Nat.Prime 40436219 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 19, 233, 4567] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_233
  · exact prime_4567

private theorem prime_3720132149 : Nat.Prime 3720132149 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 23, 40436219] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_40436219

private theorem prime_2190080839788595206463 : Nat.Prime 2190080839788595206463 := by
  apply prime_of_lucas_list (a := 5) (fuel := 71) (by decide +kernel)
    [2, 3, 233, 421109081, 3720132149] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_233
  · exact prime_421109081
  · exact prime_3720132149

private theorem prime_19507 : Nat.Prime 19507 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 3251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3251

private theorem prime_20209253 : Nat.Prime 20209253 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 7, 37, 19507] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_37
  · exact prime_19507

private theorem prime_92333 : Nat.Prime 92333 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 41, 563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_41
  · exact prime_563

private theorem prime_3222052369 : Nat.Prime 3222052369 := by
  apply prime_of_lucas_list (a := 17) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 3, 727, 92333] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_727
  · exact prime_92333

private theorem prime_2450808588881491496767 : Nat.Prime 2450808588881491496767 := by
  apply prime_of_lucas_list (a := 5) (fuel := 72) (by decide +kernel)
    [2, 3, 3, 3, 17, 41, 20209253, 3222052369] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_41
  · exact prime_20209253
  · exact prime_3222052369

private theorem prime_634013 : Nat.Prime 634013 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 31, 5113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_5113

private theorem prime_129848398453 : Nat.Prime 129848398453 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 2, 3, 3, 5689, 634013] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5689
  · exact prime_634013

private theorem prime_2399601519773002873 : Nat.Prime 2399601519773002873 := by
  apply prime_of_lucas_list (a := 5) (fuel := 62) (by decide +kernel)
    [2, 2, 2, 3, 3, 43, 47, 127, 129848398453] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_43
  · exact prime_47
  · exact prime_127
  · exact prime_129848398453

private theorem prime_2721148123422585257983 : Nat.Prime 2721148123422585257983 := by
  apply prime_of_lucas_list (a := 5) (fuel := 72) (by decide +kernel)
    [2, 3, 3, 3, 3, 7, 2399601519773002873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_2399601519773002873

private theorem prime_19471 : Nat.Prime 19471 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 3, 5, 11, 59] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_59

private theorem prime_4439389 : Nat.Prime 4439389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 3, 19, 19471] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_19471

private theorem prime_7023113399 : Nat.Prime 7023113399 := by
  apply prime_of_lucas_list (a := 11) (fuel := 33) (by decide +kernel)
    [2, 7, 113, 4439389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_113
  · exact prime_4439389

private theorem prime_3011361496229313396223 : Nat.Prime 3011361496229313396223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 72) (by decide +kernel)
    [2, 3, 107, 179, 599, 6229, 7023113399] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_107
  · exact prime_179
  · exact prime_599
  · exact prime_6229
  · exact prime_7023113399

private theorem prime_18041 : Nat.Prime 18041 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 5, 11, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_41

private theorem prime_25763 : Nat.Prime 25763 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 11, 1171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_1171

private theorem prime_154579 : Nat.Prime 154579 := by
  apply prime_of_lucas_list (a := 14) (fuel := 18) (by decide +kernel)
    [2, 3, 25763] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_25763

private theorem prime_191749 : Nat.Prime 191749 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 19, 29, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_29
  · exact prime_29

private theorem prime_4380161736887551497871 : Nat.Prime 4380161736887551497871 := by
  apply prime_of_lucas_list (a := 23) (fuel := 72) (by decide +kernel)
    [2, 3, 3, 5, 13, 7001, 18041, 154579, 191749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_7001
  · exact prime_18041
  · exact prime_154579
  · exact prime_191749

private theorem prime_10069 : Nat.Prime 10069 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 839] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_839

private theorem prime_2899873 : Nat.Prime 2899873 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 10069] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_10069

private theorem prime_3603883 : Nat.Prime 3603883 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 3, 19, 101, 313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_101
  · exact prime_313

private theorem prime_53261642701681 : Nat.Prime 53261642701681 := by
  apply prime_of_lucas_list (a := 13) (fuel := 46) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 7, 19, 463, 3603883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_463
  · exact prime_3603883

private theorem prime_4633559988187553595391 : Nat.Prime 4633559988187553595391 := by
  apply prime_of_lucas_list (a := 6) (fuel := 72) (by decide +kernel)
    [2, 3, 5, 2899873, 53261642701681] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_2899873
  · exact prime_53261642701681

private theorem prime_38201 : Nat.Prime 38201 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 5, 5, 191] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_191

private theorem prime_310169 : Nat.Prime 310169 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 137, 283] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_137
  · exact prime_283

private theorem prime_3722029 : Nat.Prime 3722029 := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide +kernel)
    [2, 2, 3, 310169] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_310169

private theorem prime_54599128254337 : Nat.Prime 54599128254337 := by
  apply prime_of_lucas_list (a := 10) (fuel := 46) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 3, 38201, 3722029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_38201
  · exact prime_3722029

private theorem prime_218396513017349 : Nat.Prime 218396513017349 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 54599128254337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_54599128254337

private theorem prime_5185181805469602894847 : Nat.Prime 5185181805469602894847 := by
  apply prime_of_lucas_list (a := 7) (fuel := 73) (by decide +kernel)
    [2, 3, 3, 7, 61, 3089, 218396513017349] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_61
  · exact prime_3089
  · exact prime_218396513017349

private theorem prime_187861 : Nat.Prime 187861 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 3, 5, 31, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_101

private theorem prime_240967 : Nat.Prime 240967 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 11, 1217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_1217

private theorem prime_6493253910922105192447 : Nat.Prime 6493253910922105192447 := by
  apply prime_of_lucas_list (a := 3) (fuel := 73) (by decide +kernel)
    [2, 3, 7, 7, 7, 41, 859, 1979, 187861, 240967] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_7
  · exact prime_41
  · exact prime_859
  · exact prime_1979
  · exact prime_187861
  · exact prime_240967

private theorem prime_213799 : Nat.Prime 213799 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 13, 2741] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_2741

private theorem prime_2873458561 : Nat.Prime 2873458561 := by
  apply prime_of_lucas_list (a := 19) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 213799] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_213799

private theorem prime_6586324892829310687651 : Nat.Prime 6586324892829310687651 := by
  apply prime_of_lucas_list (a := 3) (fuel := 73) (by decide +kernel)
    [2, 3, 3, 5, 5, 227, 2801, 8011, 2873458561] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_227
  · exact prime_2801
  · exact prime_8011
  · exact prime_2873458561

private theorem prime_32771 : Nat.Prime 32771 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 5, 29, 113] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_29
  · exact prime_113

private theorem prime_11551 : Nat.Prime 11551 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 3, 5, 5, 7, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_11

private theorem prime_531347 : Nat.Prime 531347 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 23, 11551] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_11551

private theorem prime_277952929171 : Nat.Prime 277952929171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 39) (by decide +kernel)
    [2, 3, 5, 7, 47, 53, 531347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_47
  · exact prime_53
  · exact prime_531347

private theorem prime_27795292917101 : Nat.Prime 27795292917101 := by
  apply prime_of_lucas_list (a := 2) (fuel := 45) (by decide +kernel)
    [2, 2, 5, 5, 277952929171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_277952929171

private theorem prime_333543515005213 : Nat.Prime 333543515005213 := by
  apply prime_of_lucas_list (a := 5) (fuel := 49) (by decide +kernel)
    [2, 2, 3, 27795292917101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_27795292917101

private theorem prime_7542082625862726303871 : Nat.Prime 7542082625862726303871 := by
  apply prime_of_lucas_list (a := 3) (fuel := 73) (by decide +kernel)
    [2, 3, 5, 23, 32771, 333543515005213] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_23
  · exact prime_32771
  · exact prime_333543515005213

private theorem prime_16693 : Nat.Prime 16693 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 13, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_107

private theorem prime_869887 : Nat.Prime 869887 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 3, 89, 181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_89
  · exact prime_181

private theorem prime_2946380339509 : Nat.Prime 2946380339509 := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide +kernel)
    [2, 2, 3, 29, 9733, 869887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_9733
  · exact prime_869887

private theorem prime_3370659108398297 : Nat.Prime 3370659108398297 := by
  apply prime_of_lucas_list (a := 3) (fuel := 52) (by decide +kernel)
    [2, 2, 2, 11, 13, 2946380339509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_2946380339509

private theorem prime_8439961874473915773151 : Nat.Prime 8439961874473915773151 := by
  apply prime_of_lucas_list (a := 12) (fuel := 73) (by decide +kernel)
    [2, 3, 5, 5, 16693, 3370659108398297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_16693
  · exact prime_3370659108398297

private theorem prime_65101 : Nat.Prime 65101 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 3, 5, 5, 7, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_31

private theorem prime_30977 : Nat.Prime 30977 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 11, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_11
  · exact prime_11

private theorem prime_2664023 : Nat.Prime 2664023 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 43, 30977] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_43
  · exact prime_30977

private theorem prime_1491852881 : Nat.Prime 1491852881 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 2, 5, 7, 2664023] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_2664023

private theorem prime_17902234573 : Nat.Prime 17902234573 := by
  apply prime_of_lucas_list (a := 6) (fuel := 35) (by decide +kernel)
    [2, 2, 3, 1491852881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1491852881

private theorem prime_969657206283478337 : Nat.Prime 969657206283478337 := by
  apply prime_of_lucas_list (a := 3) (fuel := 60) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 13, 65101, 17902234573] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_65101
  · exact prime_17902234573

private theorem prime_9803234355525965987071 : Nat.Prime 9803234355525965987071 := by
  apply prime_of_lucas_list (a := 3) (fuel := 74) (by decide +kernel)
    [2, 3, 5, 337, 969657206283478337] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_337
  · exact prime_969657206283478337

private theorem prime_66289609 : Nat.Prime 66289609 := by
  apply prime_of_lucas_list (a := 19) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 3, 7, 11, 11, 1087] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_11
  · exact prime_1087

private theorem prime_1458371399 : Nat.Prime 1458371399 := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide +kernel)
    [2, 11, 66289609] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_66289609

private theorem prime_31891 : Nat.Prime 31891 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 5, 1063] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1063

private theorem prime_117101 : Nat.Prime 117101 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 5, 1171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_1171

private theorem prime_74689359821 : Nat.Prime 74689359821 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 2, 5, 31891, 117101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_31891
  · exact prime_117101

private theorem prime_9803234355530954362111 : Nat.Prime 9803234355530954362111 := by
  apply prime_of_lucas_list (a := 3) (fuel := 74) (by decide +kernel)
    [2, 3, 3, 5, 1458371399, 74689359821] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_1458371399
  · exact prime_74689359821

private theorem prime_28927 : Nat.Prime 28927 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 3, 3, 1607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1607

private theorem prime_13042605761 : Nat.Prime 13042605761 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 1409, 28927] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_1409
  · exact prime_28927

private theorem prime_150876863443249 : Nat.Prime 150876863443249 := by
  apply prime_of_lucas_list (a := 7) (fuel := 48) (by decide +kernel)
    [2, 2, 2, 2, 3, 241, 13042605761] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_241
  · exact prime_13042605761

private theorem prime_10884592478940280645777 : Nat.Prime 10884592478940280645777 := by
  apply prime_of_lucas_list (a := 5) (fuel := 74) (by decide +kernel)
    [2, 2, 2, 2, 3, 7, 11, 131, 149, 150876863443249] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_131
  · exact prime_149
  · exact prime_150876863443249

private theorem prime_63863 : Nat.Prime 63863 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 37, 863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_863

private theorem prime_127727 : Nat.Prime 127727 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 63863] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_63863

private theorem prime_60798053 : Nat.Prime 60798053 := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide +kernel)
    [2, 2, 7, 17, 127727] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_17
  · exact prime_127727

private theorem prime_7023323 : Nat.Prime 7023323 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 443, 7927] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_443
  · exact prime_7927

private theorem prime_34315956179 : Nat.Prime 34315956179 := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide +kernel)
    [2, 7, 349, 7023323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_349
  · exact prime_7023323

private theorem prime_10953302443211727306751 : Nat.Prime 10953302443211727306751 := by
  apply prime_of_lucas_list (a := 6) (fuel := 74) (by decide +kernel)
    [2, 3, 5, 5, 5, 7, 60798053, 34315956179] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_60798053
  · exact prime_34315956179

private theorem prime_20089 : Nat.Prime 20089 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 3, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_31

private theorem prime_421807 : Nat.Prime 421807 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 3, 7, 11, 11, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_11
  · exact prime_83

private theorem prime_107982593 : Nat.Prime 107982593 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 421807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_2
  · exact prime_421807

private theorem prime_17354098486217 : Nat.Prime 17354098486217 := by
  apply prime_of_lucas_list (a := 3) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 20089, 107982593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_20089
  · exact prime_107982593

private theorem prime_352357615664149969 : Nat.Prime 352357615664149969 := by
  apply prime_of_lucas_list (a := 14) (fuel := 59) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 47, 17354098486217] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_47
  · exact prime_17354098486217

private theorem prime_10970302006087645134847 : Nat.Prime 10970302006087645134847 := by
  apply prime_of_lucas_list (a := 6) (fuel := 74) (by decide +kernel)
    [2, 3, 5189, 352357615664149969] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5189
  · exact prime_352357615664149969

private theorem prime_22831129 : Nat.Prime 22831129 := by
  apply prime_of_lucas_list (a := 11) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 3, 3, 31, 53, 193] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_53
  · exact prime_193

private theorem prime_410960323 : Nat.Prime 410960323 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 22831129] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_22831129

private theorem prime_1780787 : Nat.Prime 1780787 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 7, 311, 409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_311
  · exact prime_409

private theorem prime_67669907 : Nat.Prime 67669907 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 19, 1780787] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_1780787

private theorem prime_13804661029 : Nat.Prime 13804661029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 3, 17, 67669907] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_67669907

private theorem prime_13479447061990845223993 : Nat.Prime 13479447061990845223993 := by
  apply prime_of_lucas_list (a := 5) (fuel := 74) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 11, 410960323, 13804661029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_410960323
  · exact prime_13804661029

private theorem prime_109717 : Nat.Prime 109717 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 41, 223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_223

private theorem prime_438869 : Nat.Prime 438869 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 2, 109717] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_109717

private theorem prime_38287 : Nat.Prime 38287 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 3, 709] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_709

private theorem prime_153427 : Nat.Prime 153427 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 3, 7, 13, 281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_281

private theorem prime_58742595491 : Nat.Prime 58742595491 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 5, 38287, 153427] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_38287
  · exact prime_153427

private theorem prime_17383762203182467708417 : Nat.Prime 17383762203182467708417 := by
  apply prime_of_lucas_list (a := 5) (fuel := 74) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 439, 438869, 58742595491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_439
  · exact prime_438869
  · exact prime_58742595491

private theorem prime_10313 : Nat.Prime 10313 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 1289] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1289

private theorem prime_2805137 : Nat.Prime 2805137 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 2, 17, 10313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_10313

private theorem prime_150329 : Nat.Prime 150329 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 19, 23, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_23
  · exact prime_43

private theorem prime_7093560091417 : Nat.Prime 7093560091417 := by
  apply prime_of_lucas_list (a := 5) (fuel := 43) (by decide +kernel)
    [2, 2, 2, 3, 269, 7309, 150329] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_269
  · exact prime_7309
  · exact prime_150329

private theorem prime_18505519322966204489971 : Nat.Prime 18505519322966204489971 := by
  apply prime_of_lucas_list (a := 3) (fuel := 74) (by decide +kernel)
    [2, 3, 5, 31, 2805137, 7093560091417] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_31
  · exact prime_2805137
  · exact prime_7093560091417

private theorem prime_235057 : Nat.Prime 235057 := by
  apply prime_of_lucas_list (a := 10) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 3, 59, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_59
  · exact prime_83

private theorem prime_940229 : Nat.Prime 940229 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 235057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_235057

private theorem prime_2127289 : Nat.Prime 2127289 := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 151, 587] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_151
  · exact prime_587

private theorem prime_184012770444653 : Nat.Prime 184012770444653 := by
  apply prime_of_lucas_list (a := 2) (fuel := 48) (by decide +kernel)
    [2, 2, 23, 940229, 2127289] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_940229
  · exact prime_2127289

private theorem prime_3267744780748759137251 : Nat.Prime 3267744780748759137251 := by
  apply prime_of_lucas_list (a := 2) (fuel := 72) (by decide +kernel)
    [2, 5, 5, 5, 251, 283, 184012770444653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_251
  · exact prime_283
  · exact prime_184012770444653

private theorem prime_19606468684492554823507 : Nat.Prime 19606468684492554823507 := by
  apply prime_of_lucas_list (a := 2) (fuel := 75) (by decide +kernel)
    [2, 3, 3267744780748759137251] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3267744780748759137251

/-- The 51 surviving values from the four core-46 windows. -/
def survivorPrimes : Finset ℕ :=
  {62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747,
    111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403,
    222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263,
    421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223,
    574669824898593973831, 648147725985517666303, 842465452428012702013, 891203123142730227457,
    921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663,
    1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527,
    1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463,
    2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871,
    4633559988187553595391, 5185181805469602894847, 6493253910922105192447, 6586324892829310687651,
    7542082625862726303871, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111,
    10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 13479447061990845223993,
    17383762203182467708417, 18505519322966204489971, 19606468684492554823507}

/-- The surviving candidates are all prime. -/
theorem prime_of_mem_survivorPrimes {p : ℕ} (hp : p ∈ survivorPrimes) : p.Prime := by
  simp only [survivorPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact prime_62331255119565671263
  · exact prime_70243201813508792023
  · exact prime_81018465710462545231
  · exact prime_104485412229994807747
  · exact prime_111400390403704158943
  · exact prime_117845041088275939327
  · exact prime_177917354031751407391
  · exact prime_202913604079687311403
  · exact prime_222800780807521697791
  · exact prime_314422407899058274303
  · exact prime_342821937246779184127
  · exact prime_383634630657928331263
  · exact prime_421232720687428272127
  · exact prime_487300670404803166207
  · exact prime_498650091216252698623
  · exact prime_527497616439822516223
  · exact prime_574669824898593973831
  · exact prime_648147725985517666303
  · exact prime_842465452428012702013
  · exact prime_891203123142730227457
  · exact prime_921302829984080986111
  · exact prime_935394667426513682431
  · exact prime_942757631008264484863
  · exact prime_1197513616878056488663
  · exact prime_1360574061077725959937
  · exact prime_1371287748987116736511
  · exact prime_1534538522631621049663
  · exact prime_1545350439897193424527
  · exact prime_1684930904856882839551
  · exact prime_1729323243444820508671
  · exact prime_1994594657339799240703
  · exact prime_2190080839788595206463
  · exact prime_2450808588881491496767
  · exact prime_2721148123422585257983
  · exact prime_3011361496229313396223
  · exact prime_4380161736887551497871
  · exact prime_4633559988187553595391
  · exact prime_5185181805469602894847
  · exact prime_6493253910922105192447
  · exact prime_6586324892829310687651
  · exact prime_7542082625862726303871
  · exact prime_8439961874473915773151
  · exact prime_9803234355525965987071
  · exact prime_9803234355530954362111
  · exact prime_10884592478940280645777
  · exact prime_10953302443211727306751
  · exact prime_10970302006087645134847
  · exact prime_13479447061990845223993
  · exact prime_17383762203182467708417
  · exact prime_18505519322966204489971
  · exact prime_19606468684492554823507

end OMA.Erdos1052Z11Core46CandidatePrimes
