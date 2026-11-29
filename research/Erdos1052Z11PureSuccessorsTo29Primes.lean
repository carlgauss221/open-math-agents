import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PureSuccessorsTo29Primes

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
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_2237 : Nat.Prime 2237 := by norm_num
private theorem prime_2389 : Nat.Prime 2389 := by norm_num
private theorem prime_2531 : Nat.Prime 2531 := by norm_num
private theorem prime_3923 : Nat.Prime 3923 := by norm_num
private theorem prime_5657 : Nat.Prime 5657 := by norm_num
private theorem prime_5897 : Nat.Prime 5897 := by norm_num
private theorem prime_6197 : Nat.Prime 6197 := by norm_num
private theorem prime_6883 : Nat.Prime 6883 := by norm_num
private theorem prime_7433 : Nat.Prime 7433 := by norm_num
private theorem prime_9767 : Nat.Prime 9767 := by norm_num

private theorem prime_15031 : Nat.Prime 15031 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 3, 5, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_167

private theorem prime_51521 : Nat.Prime 51521 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 7, 23] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_7
  · exact prime_23

private theorem prime_9365482416811 : Nat.Prime 9365482416811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide +kernel)
    [2, 3, 5, 13, 41, 43, 113, 149, 809] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_41
  · exact prime_43
  · exact prime_113
  · exact prime_149
  · exact prime_809

private theorem prime_1578820696192615785848373247 : Nat.Prime 1578820696192615785848373247 := by
  apply prime_of_lucas_list (a := 3) (fuel := 91) (by decide +kernel)
    [2, 3, 7, 71, 73, 15031, 51521, 9365482416811] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_71
  · exact prime_73
  · exact prime_15031
  · exact prime_51521
  · exact prime_9365482416811

private theorem prime_16339 : Nat.Prime 16339 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 3, 7, 389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_389

private theorem prime_28360292671 : Nat.Prime 28360292671 := by
  apply prime_of_lucas_list (a := 7) (fuel := 35) (by decide +kernel)
    [2, 3, 3, 3, 3, 5, 17, 43, 211, 227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_43
  · exact prime_211
  · exact prime_227

private theorem prime_78137 : Nat.Prime 78137 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 9767] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_9767

private theorem prime_210889731439 : Nat.Prime 210889731439 := by
  apply prime_of_lucas_list (a := 6) (fuel := 38) (by decide +kernel)
    [2, 3, 3, 3, 151, 331, 78137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_151
  · exact prime_331
  · exact prime_78137

private theorem prime_4104317083266350802664423423 : Nat.Prime 4104317083266350802664423423 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 7, 16339, 28360292671, 210889731439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_16339
  · exact prime_28360292671
  · exact prime_210889731439

private theorem prime_695509 : Nat.Prime 695509 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 3, 11, 11, 479] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_11
  · exact prime_479

private theorem prime_16587889651 : Nat.Prime 16587889651 := by
  apply prime_of_lucas_list (a := 7) (fuel := 34) (by decide +kernel)
    [2, 3, 3, 5, 5, 53, 695509] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_53
  · exact prime_695509

private theorem prime_45732811767809 : Nat.Prime 45732811767809 := by
  apply prime_of_lucas_list (a := 3) (fuel := 46) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_11
  · exact prime_11

private theorem prime_4182980144379515772210249727 : Nat.Prime 4182980144379515772210249727 := by
  apply prime_of_lucas_list (a := 3) (fuel := 92) (by decide +kernel)
    [2, 3, 919, 16587889651, 45732811767809] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_919
  · exact prime_16587889651
  · exact prime_45732811767809

private theorem prime_17576131 : Nat.Prime 17576131 := by
  apply prime_of_lucas_list (a := 10) (fuel := 25) (by decide +kernel)
    [2, 3, 5, 11, 13, 17, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_13
  · exact prime_17
  · exact prime_241

private theorem prime_492131669 : Nat.Prime 492131669 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 7, 17576131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_17576131

private theorem prime_20249 : Nat.Prime 20249 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2531] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2531

private theorem prime_164043881 : Nat.Prime 164043881 := by
  apply prime_of_lucas_list (a := 12) (fuel := 28) (by decide +kernel)
    [2, 2, 2, 5, 7, 11, 13, 17, 241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_17
  · exact prime_241

private theorem prime_411893843749757 : Nat.Prime 411893843749757 := by
  apply prime_of_lucas_list (a := 2) (fuel := 49) (by decide +kernel)
    [2, 2, 31, 20249, 164043881] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_20249
  · exact prime_164043881

private theorem prime_2471363062498543 : Nat.Prime 2471363062498543 := by
  apply prime_of_lucas_list (a := 3) (fuel := 52) (by decide +kernel)
    [2, 3, 411893843749757] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_411893843749757

private theorem prime_14828178374991259 : Nat.Prime 14828178374991259 := by
  apply prime_of_lucas_list (a := 2) (fuel := 54) (by decide +kernel)
    [2, 3, 2471363062498543] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_2471363062498543

private theorem prime_6436321063628285726135681023 : Nat.Prime 6436321063628285726135681023 := by
  apply prime_of_lucas_list (a := 5) (fuel := 93) (by decide +kernel)
    [2, 3, 3, 7, 7, 492131669, 14828178374991259] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_492131669
  · exact prime_14828178374991259

private theorem prime_95561 : Nat.Prime 95561 := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide +kernel)
    [2, 2, 2, 5, 2389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_2389

private theorem prime_347033 : Nat.Prime 347033 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 7, 6197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_6197

private theorem prime_21013 : Nat.Prime 21013 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 17, 103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_103

private theorem prime_644899 : Nat.Prime 644899 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 3, 19, 5657] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_5657

private theorem prime_54650128419691829 : Nat.Prime 54650128419691829 := by
  apply prime_of_lucas_list (a := 2) (fuel := 56) (by decide +kernel)
    [2, 2, 257, 3923, 21013, 644899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_257
  · exact prime_3923
  · exact prime_21013
  · exact prime_644899

private theorem prime_10874114398767842759398129663 : Nat.Prime 10874114398767842759398129663 := by
  apply prime_of_lucas_list (a := 3) (fuel := 94) (by decide +kernel)
    [2, 3, 95561, 347033, 54650128419691829] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_95561
  · exact prime_347033
  · exact prime_54650128419691829

private theorem prime_13121 : Nat.Prime 13121 := by
  apply prime_of_lucas_list (a := 7) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 5, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_41

private theorem prime_14867 : Nat.Prime 14867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 7433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_7433

private theorem prime_89203 : Nat.Prime 89203 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 3, 14867] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_14867

private theorem prime_16948571 : Nat.Prime 16948571 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 5, 19, 89203] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19
  · exact prime_89203

private theorem prime_1525371391 : Nat.Prime 1525371391 := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide +kernel)
    [2, 3, 3, 5, 16948571] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_16948571

private theorem prime_54913370077 : Nat.Prime 54913370077 := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide +kernel)
    [2, 2, 3, 3, 1525371391] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_1525371391

private theorem prime_28268449735859372485857247231 : Nat.Prime 28268449735859372485857247231 := by
  apply prime_of_lucas_list (a := 3) (fuel := 95) (by decide +kernel)
    [2, 3, 5, 43, 43, 277, 433, 5897, 13121, 54913370077] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_43
  · exact prime_43
  · exact prime_277
  · exact prime_433
  · exact prime_5897
  · exact prime_13121
  · exact prime_54913370077

private theorem prime_16968421 : Nat.Prime 16968421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide +kernel)
    [2, 2, 3, 3, 3, 5, 7, 67, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_67
  · exact prime_67

private theorem prime_277150879 : Nat.Prime 277150879 := by
  apply prime_of_lucas_list (a := 11) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 2237, 6883] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_2237
  · exact prime_6883

private theorem prime_12271836836138419 : Nat.Prime 12271836836138419 := by
  apply prime_of_lucas_list (a := 13) (fuel := 54) (by decide +kernel)
    [2, 3, 3, 3, 7, 11, 23, 463, 277150879] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_23
  · exact prime_463
  · exact prime_277150879

private theorem prime_31038897942201777945149702143 : Nat.Prime 31038897942201777945149702143 := by
  apply prime_of_lucas_list (a := 31) (fuel := 95) (by decide +kernel)
    [2, 3, 3, 7, 7, 13, 13, 16968421, 12271836836138419] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_13
  · exact prime_13
  · exact prime_16968421
  · exact prime_12271836836138419

/-- Prime candidates of the form 2^a * 11^j - 1 in the window ending at 10^29. -/
def purePrimesTo29 : Finset ℕ :=
  {1578820696192615785848373247, 4104317083266350802664423423,
    4182980144379515772210249727, 6436321063628285726135681023,
    10874114398767842759398129663, 28268449735859372485857247231,
    31038897942201777945149702143}

theorem prime_of_mem_purePrimesTo29 {p : ℕ} (hp : p ∈ purePrimesTo29) : p.Prime := by
  simp only [purePrimesTo29, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_1578820696192615785848373247
  · exact prime_4104317083266350802664423423
  · exact prime_4182980144379515772210249727
  · exact prime_6436321063628285726135681023
  · exact prime_10874114398767842759398129663
  · exact prime_28268449735859372485857247231
  · exact prime_31038897942201777945149702143

end OMA.Erdos1052Z11PureSuccessorsTo29Primes
