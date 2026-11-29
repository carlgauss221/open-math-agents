import Erdos1052Z11Core46CandidatePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthHighCorePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_47 prime_53 prime_59 from Erdos1052Z11Core46CandidatePrimes
open private prime_61 prime_67 prime_71 prime_73 from Erdos1052Z11Core46CandidatePrimes
open private prime_79 prime_83 prime_89 prime_101 from Erdos1052Z11Core46CandidatePrimes
open private prime_109 prime_113 prime_139 prime_151 from Erdos1052Z11Core46CandidatePrimes
open private prime_191 prime_193 prime_227 prime_233 from Erdos1052Z11Core46CandidatePrimes
open private prime_241 prime_269 prime_313 prime_367 from Erdos1052Z11Core46CandidatePrimes
open private prime_409 prime_419 prime_521 prime_983 from Erdos1052Z11Core46CandidatePrimes
open private prime_2221 prime_7193 prime_7309 from Erdos1052Z11Core46CandidatePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num
private theorem prime_1061 : Nat.Prime 1061 := by norm_num
private theorem prime_1223 : Nat.Prime 1223 := by norm_num
private theorem prime_1237 : Nat.Prime 1237 := by norm_num
private theorem prime_1297 : Nat.Prime 1297 := by norm_num
private theorem prime_1471 : Nat.Prime 1471 := by norm_num
private theorem prime_1523 : Nat.Prime 1523 := by norm_num
private theorem prime_1619 : Nat.Prime 1619 := by norm_num
private theorem prime_1699 : Nat.Prime 1699 := by norm_num
private theorem prime_1721 : Nat.Prime 1721 := by norm_num
private theorem prime_1759 : Nat.Prime 1759 := by norm_num
private theorem prime_1823 : Nat.Prime 1823 := by norm_num
private theorem prime_1867 : Nat.Prime 1867 := by norm_num
private theorem prime_1951 : Nat.Prime 1951 := by norm_num
private theorem prime_2341 : Nat.Prime 2341 := by norm_num
private theorem prime_2371 : Nat.Prime 2371 := by norm_num
private theorem prime_2441 : Nat.Prime 2441 := by norm_num
private theorem prime_2557 : Nat.Prime 2557 := by norm_num
private theorem prime_2617 : Nat.Prime 2617 := by norm_num
private theorem prime_2699 : Nat.Prime 2699 := by norm_num
private theorem prime_3323 : Nat.Prime 3323 := by norm_num
private theorem prime_3469 : Nat.Prime 3469 := by norm_num
private theorem prime_3491 : Nat.Prime 3491 := by norm_num
private theorem prime_3697 : Nat.Prime 3697 := by norm_num
private theorem prime_4423 : Nat.Prime 4423 := by norm_num
private theorem prime_5077 : Nat.Prime 5077 := by norm_num
private theorem prime_5323 : Nat.Prime 5323 := by norm_num
private theorem prime_5477 : Nat.Prime 5477 := by norm_num
private theorem prime_5849 : Nat.Prime 5849 := by norm_num
private theorem prime_6211 : Nat.Prime 6211 := by norm_num
private theorem prime_6569 : Nat.Prime 6569 := by norm_num
private theorem prime_7351 : Nat.Prime 7351 := by norm_num
private theorem prime_7393 : Nat.Prime 7393 := by norm_num
private theorem prime_7873 : Nat.Prime 7873 := by norm_num
private theorem prime_8419 : Nat.Prime 8419 := by norm_num
private theorem prime_8599 : Nat.Prime 8599 := by norm_num
private theorem prime_8741 : Nat.Prime 8741 := by norm_num
private theorem prime_8807 : Nat.Prime 8807 := by norm_num

private theorem prime_7542082625862726303871 : Nat.Prime 7542082625862726303871 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_8439961874473915773151 : Nat.Prime 8439961874473915773151 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_9803234355525965987071 : Nat.Prime 9803234355525965987071 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_9803234355530954362111 : Nat.Prime 9803234355530954362111 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_10884592478940280645777 : Nat.Prime 10884592478940280645777 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_10953302443211727306751 : Nat.Prime 10953302443211727306751 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_10970302006087645134847 : Nat.Prime 10970302006087645134847 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_13479447061990845223993 : Nat.Prime 13479447061990845223993 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_17383762203182467708417 : Nat.Prime 17383762203182467708417 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_18505519322966204489971 : Nat.Prime 18505519322966204489971 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_19606468684492554823507 : Nat.Prime 19606468684492554823507 :=
  Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

private theorem prime_605233 : Nat.Prime 605233 := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 3, 467] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_467

private theorem prime_7374158873 : Nat.Prime 7374158873 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 2, 2, 1523, 605233] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_1523
  · exact prime_605233

private theorem prime_11514279657385052751871 : Nat.Prime 11514279657385052751871 := by
  apply prime_of_lucas_list (a := 3) (fuel := 74) (by decide +kernel)
    [2, 3, 3, 5, 1061, 3697, 4423, 7374158873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_1061
  · exact prime_3697
  · exact prime_4423
  · exact prime_7374158873

private theorem prime_22571 : Nat.Prime 22571 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 5, 37, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_61

private theorem prime_180569 : Nat.Prime 180569 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 22571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_22571

private theorem prime_186239 : Nat.Prime 186239 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 13, 13, 19, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_13
  · exact prime_19
  · exact prime_29

private theorem prime_2607347 : Nat.Prime 2607347 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 7, 186239] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_186239

private theorem prime_17856397159012483403551 : Nat.Prime 17856397159012483403551 := by
  apply prime_of_lucas_list (a := 3) (fuel := 74) (by decide +kernel)
    [2, 3, 5, 5, 17, 19, 41, 61, 313, 180569, 2607347] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_17
  · exact prime_19
  · exact prime_41
  · exact prime_61
  · exact prime_313
  · exact prime_180569
  · exact prime_2607347

private theorem prime_15046463 : Nat.Prime 15046463 := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide +kernel)
    [2, 17, 23, 71, 271] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_23
  · exact prime_71
  · exact prime_271

private theorem prime_1986133117 : Nat.Prime 1986133117 := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide +kernel)
    [2, 2, 3, 11, 15046463] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_15046463

private theorem prime_749803 : Nat.Prime 749803 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 3, 17, 7351] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_7351

private theorem prime_7498031 : Nat.Prime 7498031 := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide +kernel)
    [2, 5, 749803] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_749803

private theorem prime_89976373 : Nat.Prime 89976373 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 3, 7498031] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7498031

private theorem prime_129925882613 : Nat.Prime 129925882613 := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide +kernel)
    [2, 2, 19, 19, 89976373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_19
  · exact prime_19
  · exact prime_89976373

private theorem prime_1548300589278802768327 : Nat.Prime 1548300589278802768327 := by
  apply prime_of_lucas_list (a := 23) (fuel := 71) (by decide +kernel)
    [2, 3, 1986133117, 129925882613] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1986133117
  · exact prime_129925882613

private theorem prime_27869410607018449829887 : Nat.Prime 27869410607018449829887 := by
  apply prime_of_lucas_list (a := 5) (fuel := 75) (by decide +kernel)
    [2, 3, 3, 1548300589278802768327] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1548300589278802768327

private theorem prime_667142417 : Nat.Prime 667142417 := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 2, 23, 331, 5477] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_331
  · exact prime_5477

private theorem prime_17807 : Nat.Prime 17807 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 29, 307] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_307

private theorem prime_308381627 : Nat.Prime 308381627 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 7, 1237, 17807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_1237
  · exact prime_17807

private theorem prime_28518499930082815921663 : Nat.Prime 28518499930082815921663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 75) (by decide +kernel)
    [2, 3, 3, 3, 17, 151, 308381627, 667142417] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_151
  · exact prime_308381627
  · exact prime_667142417

private theorem prime_2020727 : Nat.Prime 2020727 := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide +kernel)
    [2, 19, 41, 1297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_41
  · exact prime_1297

private theorem prime_16165817 : Nat.Prime 16165817 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2020727] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2020727

private theorem prime_129326537 : Nat.Prime 129326537 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 16165817] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_16165817

private theorem prime_41719 : Nat.Prime 41719 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 3, 17, 409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_409

private theorem prime_245474597 : Nat.Prime 245474597 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 1471, 41719] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_1471
  · exact prime_41719

private theorem prime_5554108231723 : Nat.Prime 5554108231723 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 3, 3, 3, 419, 245474597] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_419
  · exact prime_245474597

private theorem prime_30168330516741023596543 : Nat.Prime 30168330516741023596543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 75) (by decide +kernel)
    [2, 3, 7, 129326537, 5554108231723] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_129326537
  · exact prime_5554108231723

private theorem prime_413022317 : Nat.Prime 413022317 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 7, 23, 193, 3323] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_23
  · exact prime_193
  · exact prime_3323

private theorem prime_16824051060679 : Nat.Prime 16824051060679 := by
  apply prime_of_lucas_list (a := 3) (fuel := 44) (by decide +kernel)
    [2, 3, 3, 31, 73, 413022317] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_73
  · exact prime_413022317

private theorem prime_39212932150208625594367 : Nat.Prime 39212932150208625594367 := by
  apply prime_of_lucas_list (a := 5) (fuel := 76) (by decide +kernel)
    [2, 3, 7, 89, 367, 1699, 16824051060679] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_89
  · exact prime_367
  · exact prime_1699
  · exact prime_16824051060679

private theorem prime_71073199 : Nat.Prime 71073199 := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 3, 3, 7, 67, 8419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_67
  · exact prime_8419

private theorem prime_8745749 : Nat.Prime 8745749 := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide +kernel)
    [2, 2, 11, 113, 1759] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_113
  · exact prime_1759

private theorem prime_17491499 : Nat.Prime 17491499 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 8745749] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_8745749

private theorem prime_34982999 : Nat.Prime 34982999 := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide +kernel)
    [2, 17491499] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_17491499

private theorem prime_6087041827 : Nat.Prime 6087041827 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 3, 29, 34982999] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_34982999

private theorem prime_43881208024350580539391 : Nat.Prime 43881208024350580539391 := by
  apply prime_of_lucas_list (a := 7) (fuel := 76) (by decide +kernel)
    [2, 3, 3, 5, 7, 7, 23, 71073199, 6087041827] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_23
  · exact prime_71073199
  · exact prime_6087041827

private theorem prime_961687 : Nat.Prime 961687 := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide +kernel)
    [2, 3, 3, 3, 11, 1619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_1619

private theorem prime_421218907 : Nat.Prime 421218907 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 73, 961687] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_73
  · exact prime_961687

private theorem prime_5786657 : Nat.Prime 5786657 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 2, 2, 67, 2699] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_67
  · exact prime_2699

private theorem prime_1539250763 : Nat.Prime 1539250763 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 7, 19, 5786657] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_19
  · exact prime_5786657

private theorem prime_45363262387468670484607 : Nat.Prime 45363262387468670484607 := by
  apply prime_of_lucas_list (a := 3) (fuel := 76) (by decide +kernel)
    [2, 3, 3, 13, 13, 23, 421218907, 1539250763] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_13
  · exact prime_23
  · exact prime_421218907
  · exact prime_1539250763

private theorem prime_85447 : Nat.Prime 85447 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 3, 47, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_47
  · exact prime_101

private theorem prime_1536428917 : Nat.Prime 1536428917 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 3, 3, 11, 41, 173, 547] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_41
  · exact prime_173
  · exact prime_547

private theorem prime_45546842034530097485311 : Nat.Prime 45546842034530097485311 := by
  apply prime_of_lucas_list (a := 3) (fuel := 76) (by decide +kernel)
    [2, 3, 3, 3, 5, 491, 2617, 85447, 1536428917] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_491
  · exact prime_2617
  · exact prime_85447
  · exact prime_1536428917

private theorem prime_29137 : Nat.Prime 29137 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 607] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_607

private theorem prime_9446551 : Nat.Prime 9446551 := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide +kernel)
    [2, 3, 5, 5, 71, 887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_71
  · exact prime_887

private theorem prime_45546842632128360292351 : Nat.Prime 45546842632128360292351 := by
  apply prime_of_lucas_list (a := 33) (fuel := 76) (by decide +kernel)
    [2, 3, 3, 5, 5, 7, 71, 139, 5323, 29137, 9446551] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_71
  · exact prime_139
  · exact prime_5323
  · exact prime_29137
  · exact prime_9446551

private theorem prime_11699 : Nat.Prime 11699 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 5849] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_5849

private theorem prime_11777 : Nat.Prime 11777 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_2
  · exact prime_23

private theorem prime_6241811 : Nat.Prime 6241811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 5, 53, 11777] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_53
  · exact prime_11777

private theorem prime_52312028114205820387327 : Nat.Prime 52312028114205820387327 := by
  apply prime_of_lucas_list (a := 3) (fuel := 76) (by decide +kernel)
    [2, 3, 17, 277, 3469, 7309, 11699, 6241811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_277
  · exact prime_3469
  · exact prime_7309
  · exact prime_11699
  · exact prime_6241811

private theorem prime_44907593 : Nat.Prime 44907593 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 23, 31, 7873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_31
  · exact prime_7873

private theorem prime_47431 : Nat.Prime 47431 := by
  apply prime_of_lucas_list (a := 12) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 5, 17, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_31

private theorem prime_7647584717 : Nat.Prime 7647584717 := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide +kernel)
    [2, 2, 173, 233, 47431] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_173
  · exact prime_233
  · exact prime_47431

private theorem prime_60336654983836014215167 : Nat.Prime 60336654983836014215167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 76) (by decide +kernel)
    [2, 3, 7, 47, 89, 44907593, 7647584717] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_47
  · exact prime_89
  · exact prime_44907593
  · exact prime_7647584717

private theorem prime_31799 : Nat.Prime 31799 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 13, 1223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_1223

private theorem prime_82759 : Nat.Prime 82759 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 3, 13, 1061] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_1061

private theorem prime_287008213 : Nat.Prime 287008213 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 3, 17, 17, 82759] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_17
  · exact prime_82759

private theorem prime_72463997 : Nat.Prime 72463997 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 11, 11, 17, 8807] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_17
  · exact prime_8807

private theorem prime_374359721144532499 : Nat.Prime 374359721144532499 := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 3, 3, 72463997, 287008213] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_72463997
  · exact prime_287008213

private theorem prime_71425588636049933614207 : Nat.Prime 71425588636049933614207 := by
  apply prime_of_lucas_list (a := 3) (fuel := 76) (by decide +kernel)
    [2, 3, 31799, 374359721144532499] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31799
  · exact prime_374359721144532499

private theorem prime_399067 : Nat.Prime 399067 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 3, 227, 293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_227
  · exact prime_293

private theorem prime_20626061 : Nat.Prime 20626061 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 5, 7, 7, 13, 1619] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_7
  · exact prime_13
  · exact prime_1619

private theorem prime_1717655855837 : Nat.Prime 1717655855837 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 2, 109, 191, 20626061] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_109
  · exact prime_191
  · exact prime_20626061

private theorem prime_87762156118087246450687 : Nat.Prime 87762156118087246450687 := by
  apply prime_of_lucas_list (a := 3) (fuel := 77) (by decide +kernel)
    [2, 3, 3, 3, 2371, 399067, 1717655855837] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_2371
  · exact prime_399067
  · exact prime_1717655855837

private theorem prime_16189 : Nat.Prime 16189 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 19, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_71

private theorem prime_52057 : Nat.Prime 52057 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_241

private theorem prime_96363567882850084585471 : Nat.Prime 96363567882850084585471 := by
  apply prime_of_lucas_list (a := 3) (fuel := 77) (by decide +kernel)
    [2, 3, 3, 5, 13, 29, 257, 1823, 7193, 16189, 52057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_29
  · exact prime_257
  · exact prime_1823
  · exact prime_7193
  · exact prime_16189
  · exact prime_52057

private theorem prime_944029 : Nat.Prime 944029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 3, 3, 8741] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_8741

private theorem prime_4486421 : Nat.Prime 4486421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 5, 101, 2221] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_101
  · exact prime_2221

private theorem prime_26918527 : Nat.Prime 26918527 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 3, 4486421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_4486421

private theorem prime_144076765221992514913 : Nat.Prime 144076765221992514913 := by
  apply prime_of_lucas_list (a := 5) (fuel := 67) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 7, 11, 13, 59, 944029, 26918527] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_59
  · exact prime_944029
  · exact prime_26918527

private theorem prime_101141889185838745468927 : Nat.Prime 101141889185838745468927 := by
  apply prime_of_lucas_list (a := 5) (fuel := 77) (by decide +kernel)
    [2, 3, 3, 3, 13, 144076765221992514913] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_144076765221992514913

private theorem prime_574649953 : Nat.Prime 574649953 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 2341, 2557] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2341
  · exact prime_2557

private theorem prime_34421 : Nat.Prime 34421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 2, 5, 1721] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_1721

private theorem prime_11247474803 : Nat.Prime 11247474803 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 19, 8599, 34421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_8599
  · exact prime_34421

private theorem prime_103892062574753683079167 : Nat.Prime 103892062574753683079167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 77) (by decide +kernel)
    [2, 3, 3, 19, 47, 574649953, 11247474803] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_19
  · exact prime_47
  · exact prime_574649953
  · exact prime_11247474803

private theorem prime_2147051 : Nat.Prime 2147051 := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide +kernel)
    [2, 5, 5, 23, 1867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_23
  · exact prime_1867

private theorem prime_38646919 : Nat.Prime 38646919 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 3, 3, 2147051] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2147051

private theorem prime_463763029 : Nat.Prime 463763029 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 3, 38646919] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_38646919

private theorem prime_1459926015293 : Nat.Prime 1459926015293 := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide +kernel)
    [2, 2, 787, 463763029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_787
  · exact prime_463763029

private theorem prime_107835577906855462346497 : Nat.Prime 107835577906855462346497 := by
  apply prime_of_lucas_list (a := 5) (fuel := 77) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 11, 11, 11, 6569, 1459926015293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_11
  · exact prime_11
  · exact prime_11
  · exact prime_6569
  · exact prime_1459926015293

private theorem prime_6782057 : Nat.Prime 6782057 := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide +kernel)
    [2, 2, 2, 23, 29, 31, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_23
  · exact prime_29
  · exact prime_31
  · exact prime_41

private theorem prime_689097683543 : Nat.Prime 689097683543 := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide +kernel)
    [2, 101, 503, 6782057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_101
  · exact prime_503
  · exact prime_6782057

private theorem prime_114073671855294082177663 : Nat.Prime 114073671855294082177663 := by
  apply prime_of_lucas_list (a := 5) (fuel := 77) (by decide +kernel)
    [2, 3, 13, 19, 29, 521, 7393, 689097683543] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_19
  · exact prime_29
  · exact prime_521
  · exact prime_7393
  · exact prime_689097683543

private theorem prime_133633 : Nat.Prime 133633 := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 29] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_29

private theorem prime_2489477 : Nat.Prime 2489477 := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide +kernel)
    [2, 2, 11, 29, 1951] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_29
  · exact prime_1951

private theorem prime_4872376796015887 : Nat.Prime 4872376796015887 := by
  apply prime_of_lucas_list (a := 3) (fuel := 53) (by decide +kernel)
    [2, 3, 2441, 133633, 2489477] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2441
  · exact prime_133633
  · exact prime_2489477

private theorem prime_148273919618275713844207 : Nat.Prime 148273919618275713844207 := by
  apply prime_of_lucas_list (a := 17) (fuel := 77) (by decide +kernel)
    [2, 3, 3, 3, 3, 37, 5077, 4872376796015887] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_37
  · exact prime_5077
  · exact prime_4872376796015887

private theorem prime_34961 : Nat.Prime 34961 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 5, 19, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_23

private theorem prime_819823 : Nat.Prime 819823 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 3, 139, 983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_139
  · exact prime_983

private theorem prime_3035564141 : Nat.Prime 3035564141 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 5, 7, 3491, 6211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_3491
  · exact prime_6211

private theorem prime_746587590230112901 : Nat.Prime 746587590230112901 := by
  apply prime_of_lucas_list (a := 2) (fuel := 60) (by decide +kernel)
    [2, 2, 3, 5, 5, 819823, 3035564141] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_819823
  · exact prime_3035564141

private theorem prime_156608692452209862791167 : Nat.Prime 156608692452209862791167 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 3, 34961, 746587590230112901] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_34961
  · exact prime_746587590230112901

private theorem prime_10903 : Nat.Prime 10903 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 23, 79] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_79

private theorem prime_53672198101 : Nat.Prime 53672198101 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 2, 3, 5, 5, 61, 269, 10903] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_61
  · exact prime_269
  · exact prime_10903

private theorem prime_15439 : Nat.Prime 15439 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 31, 83] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_31
  · exact prime_83

private theorem prime_339659 : Nat.Prime 339659 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 11, 15439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_15439

private theorem prime_679319 : Nat.Prime 679319 := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide +kernel)
    [2, 339659] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_339659

private theorem prime_29890037 : Nat.Prime 29890037 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 11, 679319] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_679319

private theorem prime_10102832507 : Nat.Prime 10102832507 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 13, 13, 29890037] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_13
  · exact prime_29890037

private theorem prime_165925815675259499577343 : Nat.Prime 165925815675259499577343 := by
  apply prime_of_lucas_list (a := 5) (fuel := 78) (by decide +kernel)
    [2, 3, 3, 17, 10102832507, 53672198101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_10102832507
  · exact prime_53672198101

/-- The union of the candidates in the two high fourth-prime windows. -/
def highCorePrimes : Finset ℕ :=
  {7542082625862726303871, 8439961874473915773151, 9803234355525965987071, 9803234355530954362111,
    10884592478940280645777, 10953302443211727306751, 10970302006087645134847, 11514279657385052751871,
    13479447061990845223993, 17383762203182467708417, 17856397159012483403551, 18505519322966204489971,
    19606468684492554823507, 27869410607018449829887, 28518499930082815921663, 30168330516741023596543,
    39212932150208625594367, 43881208024350580539391, 45363262387468670484607, 45546842034530097485311,
    45546842632128360292351, 52312028114205820387327, 60336654983836014215167, 71425588636049933614207,
    87762156118087246450687, 96363567882850084585471, 101141889185838745468927, 103892062574753683079167,
    107835577906855462346497, 114073671855294082177663, 148273919618275713844207, 156608692452209862791167,
    165925815675259499577343}

/-- Every surviving candidate in the two high windows is prime. -/
theorem prime_of_mem_highCorePrimes {p : ℕ} (hp : p ∈ highCorePrimes) : p.Prime := by
  simp only [highCorePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact prime_7542082625862726303871
  · exact prime_8439961874473915773151
  · exact prime_9803234355525965987071
  · exact prime_9803234355530954362111
  · exact prime_10884592478940280645777
  · exact prime_10953302443211727306751
  · exact prime_10970302006087645134847
  · exact prime_11514279657385052751871
  · exact prime_13479447061990845223993
  · exact prime_17383762203182467708417
  · exact prime_17856397159012483403551
  · exact prime_18505519322966204489971
  · exact prime_19606468684492554823507
  · exact prime_27869410607018449829887
  · exact prime_28518499930082815921663
  · exact prime_30168330516741023596543
  · exact prime_39212932150208625594367
  · exact prime_43881208024350580539391
  · exact prime_45363262387468670484607
  · exact prime_45546842034530097485311
  · exact prime_45546842632128360292351
  · exact prime_52312028114205820387327
  · exact prime_60336654983836014215167
  · exact prime_71425588636049933614207
  · exact prime_87762156118087246450687
  · exact prime_96363567882850084585471
  · exact prime_101141889185838745468927
  · exact prime_103892062574753683079167
  · exact prime_107835577906855462346497
  · exact prime_114073671855294082177663
  · exact prime_148273919618275713844207
  · exact prime_156608692452209862791167
  · exact prime_165925815675259499577343

end OMA.Erdos1052Z11FourthHighCorePrimes
