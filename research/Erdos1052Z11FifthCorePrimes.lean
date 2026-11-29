import Erdos1052Z11FifthSourcePrimes
import Erdos1052Z11FourthHighCorePrimes
import Erdos1052Z11SecondCoreCandidatePrimes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthCorePrimes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime_2 prime_3 prime_5 prime_7 from Erdos1052Z11Core46CandidatePrimes
open private prime_11 prime_13 prime_17 prime_19 from Erdos1052Z11Core46CandidatePrimes
open private prime_23 prime_29 prime_31 prime_37 from Erdos1052Z11Core46CandidatePrimes
open private prime_41 prime_43 prime_47 prime_53 from Erdos1052Z11Core46CandidatePrimes
open private prime_59 prime_61 prime_67 prime_71 from Erdos1052Z11Core46CandidatePrimes
open private prime_73 prime_83 prime_89 prime_101 from Erdos1052Z11Core46CandidatePrimes
open private prime_103 prime_107 prime_109 prime_113 from Erdos1052Z11Core46CandidatePrimes
open private prime_127 prime_131 prime_139 prime_149 from Erdos1052Z11Core46CandidatePrimes
open private prime_151 prime_157 prime_163 prime_167 from Erdos1052Z11Core46CandidatePrimes
open private prime_179 prime_181 prime_223 prime_227 from Erdos1052Z11Core46CandidatePrimes
open private prime_269 prime_281 prime_283 prime_311 from Erdos1052Z11Core46CandidatePrimes
open private prime_313 prime_317 prime_337 prime_367 from Erdos1052Z11Core46CandidatePrimes
open private prime_401 prime_433 prime_587 prime_661 from Erdos1052Z11Core46CandidatePrimes
open private prime_1013 prime_1103 prime_1499 prime_2203 from Erdos1052Z11Core46CandidatePrimes
open private prime_199 prime_347 prime_379 prime_1789 from Erdos1052Z11FifthSourcePrimes
open private prime_173 prime_277 prime_331 prime_607 from Erdos1052Z11FourthHighCorePrimes

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_953 : Nat.Prime 953 := by norm_num
private theorem prime_997 : Nat.Prime 997 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1459 : Nat.Prime 1459 := by norm_num
private theorem prime_1483 : Nat.Prime 1483 := by norm_num
private theorem prime_1663 : Nat.Prime 1663 := by norm_num
private theorem prime_1901 : Nat.Prime 1901 := by norm_num
private theorem prime_1973 : Nat.Prime 1973 := by norm_num
private theorem prime_2029 : Nat.Prime 2029 := by norm_num
private theorem prime_2153 : Nat.Prime 2153 := by norm_num
private theorem prime_2287 : Nat.Prime 2287 := by norm_num
private theorem prime_2687 : Nat.Prime 2687 := by norm_num
private theorem prime_2689 : Nat.Prime 2689 := by norm_num
private theorem prime_2767 : Nat.Prime 2767 := by norm_num
private theorem prime_2851 : Nat.Prime 2851 := by norm_num
private theorem prime_3067 : Nat.Prime 3067 := by norm_num
private theorem prime_3109 : Nat.Prime 3109 := by norm_num
private theorem prime_3253 : Nat.Prime 3253 := by norm_num
private theorem prime_3371 : Nat.Prime 3371 := by norm_num
private theorem prime_3593 : Nat.Prime 3593 := by norm_num
private theorem prime_3851 : Nat.Prime 3851 := by norm_num
private theorem prime_3911 : Nat.Prime 3911 := by norm_num
private theorem prime_4159 : Nat.Prime 4159 := by norm_num
private theorem prime_4943 : Nat.Prime 4943 := by norm_num
private theorem prime_5197 : Nat.Prime 5197 := by norm_num
private theorem prime_6007 : Nat.Prime 6007 := by norm_num
private theorem prime_6079 : Nat.Prime 6079 := by norm_num
private theorem prime_7349 : Nat.Prime 7349 := by norm_num
private theorem prime_9391 : Nat.Prime 9391 := by norm_num
private theorem prime_9419 : Nat.Prime 9419 := by norm_num
private theorem prime_9473 : Nat.Prime 9473 := by norm_num
private theorem prime_9839 : Nat.Prime 9839 := by norm_num

private theorem prime_31729 : Nat.Prime 31729 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 3, 661] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_661

private theorem prime_18911 : Nat.Prime 18911 := by
  apply prime_of_lucas_list (a := 14) (fuel := 15) (by decide +kernel)
    [2, 5, 31, 61] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_61

private theorem prime_2439065137 : Nat.Prime 2439065137 := by
  apply prime_of_lucas_list (a := 7) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 3, 2687, 18911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2687
  · exact prime_18911

private theorem prime_228147346695684972445471 : Nat.Prime 228147346695684972445471 := by
  apply prime_of_lucas_list (a := 14) (fuel := 78) (by decide +kernel)
    [2, 3, 3, 5, 7, 19, 41, 6007, 31729, 2439065137] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_41
  · exact prime_6007
  · exact prime_31729
  · exact prime_2439065137

private theorem prime_14627 : Nat.Prime 14627 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 71, 103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_71
  · exact prime_103

private theorem prime_980449 : Nat.Prime 980449 := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 7, 1459] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_1459

private theorem prime_21569879 : Nat.Prime 21569879 := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide +kernel)
    [2, 11, 980449] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_980449

private theorem prime_2890363787 : Nat.Prime 2890363787 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 67, 21569879] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_67
  · exact prime_21569879

private theorem prime_146786963062422929 : Nat.Prime 146786963062422929 := by
  apply prime_of_lucas_list (a := 3) (fuel := 58) (by decide +kernel)
    [2, 2, 2, 2, 7, 31, 14627, 2890363787] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_31
  · exact prime_14627
  · exact prime_2890363787

private theorem prime_293573926124845859 : Nat.Prime 293573926124845859 := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 146786963062422929] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_146786963062422929

private theorem prime_232510549490877920329 : Nat.Prime 232510549490877920329 := by
  apply prime_of_lucas_list (a := 17) (fuel := 68) (by decide +kernel)
    [2, 2, 2, 3, 3, 11, 293573926124845859] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_293573926124845859

private theorem prime_241345950371531281301503 : Nat.Prime 241345950371531281301503 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 3, 173, 232510549490877920329] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_173
  · exact prime_232510549490877920329

private theorem prime_24683 : Nat.Prime 24683 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 7, 41, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_7
  · exact prime_41
  · exact prime_43

private theorem prime_2337359 : Nat.Prime 2337359 := by
  apply prime_of_lucas_list (a := 13) (fuel := 22) (by decide +kernel)
    [2, 281, 4159] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_281
  · exact prime_4159

private theorem prime_17025322957 : Nat.Prime 17025322957 := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide +kernel)
    [2, 2, 3, 607, 2337359] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_607
  · exact prime_2337359

private theorem prime_4620332280205142364173 : Nat.Prime 4620332280205142364173 := by
  apply prime_of_lucas_list (a := 2) (fuel := 72) (by decide +kernel)
    [2, 2, 109, 151, 167, 24683, 17025322957] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_109
  · exact prime_151
  · exact prime_167
  · exact prime_24683
  · exact prime_17025322957

private theorem prime_249497943131077687665343 : Nat.Prime 249497943131077687665343 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 3, 3, 3, 4620332280205142364173] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_4620332280205142364173

private theorem prime_562439 : Nat.Prime 562439 := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide +kernel)
    [2, 19, 19, 19, 41] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_19
  · exact prime_19
  · exact prime_41

private theorem prime_129360971 : Nat.Prime 129360971 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 5, 23, 562439] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_562439

private theorem prime_65393 : Nat.Prime 65393 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 61, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_61
  · exact prime_67

private theorem prime_62459 : Nat.Prime 62459 := by
  apply prime_of_lucas_list (a := 6) (fuel := 16) (by decide +kernel)
    [2, 11, 17, 167] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_17
  · exact prime_167

private theorem prime_73518864967 : Nat.Prime 73518864967 := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide +kernel)
    [2, 3, 3, 62459, 65393] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_62459
  · exact prime_65393

private theorem prime_342376983322164106453 : Nat.Prime 342376983322164106453 := by
  apply prime_of_lucas_list (a := 2) (fuel := 69) (by decide +kernel)
    [2, 2, 3, 3, 129360971, 73518864967] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_129360971
  · exact prime_73518864967

private theorem prime_264999785091355018394623 : Nat.Prime 264999785091355018394623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 78) (by decide +kernel)
    [2, 3, 3, 43, 342376983322164106453] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_43
  · exact prime_342376983322164106453

private theorem prime_20789 : Nat.Prime 20789 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 5197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5197

private theorem prime_67421 : Nat.Prime 67421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 2, 5, 3371] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_3371

private theorem prime_1079056923961 : Nat.Prime 1079056923961 := by
  apply prime_of_lucas_list (a := 17) (fuel := 40) (by decide +kernel)
    [2, 2, 2, 3, 5, 41, 3253, 67421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_41
  · exact prime_3253
  · exact prime_67421

private theorem prime_296547835363798594927867 : Nat.Prime 296547835363798594927867 := by
  apply prime_of_lucas_list (a := 2) (fuel := 78) (by decide +kernel)
    [2, 3, 19, 61, 1901, 20789, 1079056923961] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_61
  · exact prime_1901
  · exact prime_20789
  · exact prime_1079056923961

private theorem prime_1087259 : Nat.Prime 1087259 := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide +kernel)
    [2, 139, 3911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_139
  · exact prime_3911

private theorem prime_21745181 : Nat.Prime 21745181 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 5, 1087259] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_1087259

private theorem prime_3669499293751 : Nat.Prime 3669499293751 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 3, 3, 3, 5, 5, 5, 5, 5, 21745181] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_21745181

private theorem prime_176135966100049 : Nat.Prime 176135966100049 := by
  apply prime_of_lucas_list (a := 13) (fuel := 48) (by decide +kernel)
    [2, 2, 2, 2, 3, 3669499293751] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3669499293751

private theorem prime_38303231731981055737 : Nat.Prime 38303231731981055737 := by
  apply prime_of_lucas_list (a := 11) (fuel := 66) (by decide +kernel)
    [2, 2, 2, 3, 13, 17, 41, 176135966100049] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_17
  · exact prime_41
  · exact prime_176135966100049

private theorem prime_313703467884924846486031 : Nat.Prime 313703467884924846486031 := by
  apply prime_of_lucas_list (a := 12) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 5, 7, 13, 38303231731981055737] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_38303231731981055737

private theorem prime_19477 : Nat.Prime 19477 := by
  apply prime_of_lucas_list (a := 6) (fuel := 15) (by decide +kernel)
    [2, 2, 3, 3, 541] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_541

private theorem prime_194771 : Nat.Prime 194771 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 5, 19477] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19477

private theorem prime_30389 : Nat.Prime 30389 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 71, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_71
  · exact prime_107

private theorem prime_60779 : Nat.Prime 60779 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 30389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_30389

private theorem prime_30809 : Nat.Prime 30809 := by
  apply prime_of_lucas_list (a := 3) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3851] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3851

private theorem prime_4737526733831 : Nat.Prime 4737526733831 := by
  apply prime_of_lucas_list (a := 11) (fuel := 43) (by decide +kernel)
    [2, 5, 11, 23, 30809, 60779] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_23
  · exact prime_30809
  · exact prime_60779

private theorem prime_1051730934910483 : Nat.Prime 1051730934910483 := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide +kernel)
    [2, 3, 37, 4737526733831] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_4737526733831

private theorem prime_6310385609462899 : Nat.Prime 6310385609462899 := by
  apply prime_of_lucas_list (a := 2) (fuel := 53) (by decide +kernel)
    [2, 3, 1051730934910483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_1051730934910483

private theorem prime_331851631195988541304831 : Nat.Prime 331851631195988541304831 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 3, 5, 194771, 6310385609462899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_194771
  · exact prime_6310385609462899

private theorem prime_19649281 : Nat.Prime 19649281 := by
  apply prime_of_lucas_list (a := 29) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 17, 43] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_17
  · exact prime_43

private theorem prime_196492811 : Nat.Prime 196492811 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 5, 19649281] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_19649281

private theorem prime_61871 : Nat.Prime 61871 := by
  apply prime_of_lucas_list (a := 19) (fuel := 16) (by decide +kernel)
    [2, 5, 23, 269] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_269

private theorem prime_371227 : Nat.Prime 371227 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 61871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_61871

private theorem prime_182187074791 : Nat.Prime 182187074791 := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 3, 3, 5, 7, 19, 41, 371227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_19
  · exact prime_41
  · exact prime_371227

private theorem prime_331851635704416170934271 : Nat.Prime 331851635704416170934271 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 5, 103, 196492811, 182187074791] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_103
  · exact prime_196492811
  · exact prime_182187074791

private theorem prime_137593 : Nat.Prime 137593 := by
  apply prime_of_lucas_list (a := 10) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 7, 7, 13] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_13

private theorem prime_10303 : Nat.Prime 10303 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 17, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_101

private theorem prime_729737 : Nat.Prime 729737 := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 7, 83, 157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_83
  · exact prime_157

private theorem prime_328269270503 : Nat.Prime 328269270503 := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide +kernel)
    [2, 37, 6079, 729737] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_37
  · exact prime_6079
  · exact prime_729737

private theorem prime_371358322303947430166527 : Nat.Prime 371358322303947430166527 := by
  apply prime_of_lucas_list (a := 5) (fuel := 79) (by decide +kernel)
    [2, 3, 7, 19, 10303, 137593, 328269270503] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_19
  · exact prime_10303
  · exact prime_137593
  · exact prime_328269270503

private theorem prime_31542386497 : Nat.Prime 31542386497 := by
  apply prime_of_lucas_list (a := 5) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 43, 67, 127, 449] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_43
  · exact prime_67
  · exact prime_127
  · exact prime_449

private theorem prime_20879 : Nat.Prime 20879 := by
  apply prime_of_lucas_list (a := 11) (fuel := 15) (by decide +kernel)
    [2, 11, 13, 73] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_13
  · exact prime_73

private theorem prime_4426349 : Nat.Prime 4426349 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 53, 20879] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_53
  · exact prime_20879

private theorem prime_9214762321288223899 : Nat.Prime 9214762321288223899 := by
  apply prime_of_lucas_list (a := 3) (fuel := 63) (by decide +kernel)
    [2, 3, 11, 4426349, 31542386497] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_4426349
  · exact prime_31542386497

private theorem prime_407753232717003907530751 : Nat.Prime 407753232717003907530751 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 5, 5, 5, 59, 9214762321288223899] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_5
  · exact prime_59
  · exact prime_9214762321288223899

private theorem prime_299479 : Nat.Prime 299479 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 19, 37, 71] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_37
  · exact prime_71

private theorem prime_10529 : Nat.Prime 10529 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 7, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_47

private theorem prime_21059 : Nat.Prime 21059 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 10529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_10529

private theorem prime_55207 : Nat.Prime 55207 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 3, 3, 3067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3067

private theorem prime_18287 : Nat.Prime 18287 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 41, 223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_41
  · exact prime_223

private theorem prime_5376379 : Nat.Prime 5376379 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 3, 7, 7, 18287] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_7
  · exact prime_18287

private theorem prime_415567061348713106505727 : Nat.Prime 415567061348713106505727 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 37, 21059, 55207, 299479, 5376379] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_21059
  · exact prime_55207
  · exact prime_299479
  · exact prime_5376379

private theorem prime_139987 : Nat.Prime 139987 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 3, 3, 7, 11, 101] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_11
  · exact prime_101

private theorem prime_62714177 : Nat.Prime 62714177 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 7, 139987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_139987

private theorem prime_3065641 : Nat.Prime 3065641 := by
  apply prime_of_lucas_list (a := 17) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 5, 59, 433] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_59
  · exact prime_433

private theorem prime_214594871 : Nat.Prime 214594871 := by
  apply prime_of_lucas_list (a := 7) (fuel := 28) (by decide +kernel)
    [2, 5, 7, 3065641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_3065641

private theorem prime_442706750321874050220031 : Nat.Prime 442706750321874050220031 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 5, 317, 1153, 62714177, 214594871] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_317
  · exact prime_1153
  · exact prime_62714177
  · exact prime_214594871

private theorem prime_57457 : Nat.Prime 57457 := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 7, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_7
  · exact prime_19

private theorem prime_491951 : Nat.Prime 491951 := by
  apply prime_of_lucas_list (a := 11) (fuel := 19) (by decide +kernel)
    [2, 5, 5, 9839] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_9839

private theorem prime_184993 : Nat.Prime 184993 := by
  apply prime_of_lucas_list (a := 10) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 41, 47] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_41
  · exact prime_47

private theorem prime_39958489 : Nat.Prime 39958489 := by
  apply prime_of_lucas_list (a := 23) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 184993] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_184993

private theorem prime_408867341126271125927 : Nat.Prime 408867341126271125927 := by
  apply prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 181, 57457, 491951, 39958489] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_181
  · exact prime_57457
  · exact prime_491951
  · exact prime_39958489

private theorem prime_456295952696918576534533 : Nat.Prime 456295952696918576534533 := by
  apply prime_of_lucas_list (a := 6) (fuel := 79) (by decide +kernel)
    [2, 2, 3, 3, 31, 408867341126271125927] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_31
  · exact prime_408867341126271125927

private theorem prime_557201 : Nat.Prime 557201 := by
  apply prime_of_lucas_list (a := 13) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 2, 5, 5, 7, 199] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_5
  · exact prime_7
  · exact prime_199

private theorem prime_2298030652241 : Nat.Prime 2298030652241 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 2, 2, 2, 5, 31, 1663, 557201] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_1663
  · exact prime_557201

private theorem prime_12358808847752099 : Nat.Prime 12358808847752099 := by
  apply prime_of_lucas_list (a := 2) (fuel := 54) (by decide +kernel)
    [2, 2689, 2298030652241] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2689
  · exact prime_2298030652241

private theorem prime_90026259994388434913621 : Nat.Prime 90026259994388434913621 := by
  apply prime_of_lucas_list (a := 2) (fuel := 77) (by decide +kernel)
    [2, 2, 5, 31, 31, 379, 12358808847752099] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_31
  · exact prime_31
  · exact prime_379
  · exact prime_12358808847752099

private theorem prime_540157559966330609481727 : Nat.Prime 540157559966330609481727 := by
  apply prime_of_lucas_list (a := 5) (fuel := 79) (by decide +kernel)
    [2, 3, 90026259994388434913621] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_90026259994388434913621

private theorem prime_15263 : Nat.Prime 15263 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 13, 587] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_587

private theorem prime_12805077007 : Nat.Prime 12805077007 := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide +kernel)
    [2, 3, 3, 127, 367, 15263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_127
  · exact prime_367
  · exact prime_15263

private theorem prime_460982772253 : Nat.Prime 460982772253 := by
  apply prime_of_lucas_list (a := 7) (fuel := 39) (by decide +kernel)
    [2, 2, 3, 3, 12805077007] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_12805077007

private theorem prime_560660694985880372854783 : Nat.Prime 560660694985880372854783 := by
  apply prime_of_lucas_list (a := 5) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 7, 23, 347, 613, 1973, 460982772253] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_23
  · exact prime_347
  · exact prime_613
  · exact prime_1973
  · exact prime_460982772253

private theorem prime_292057 : Nat.Prime 292057 := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 3, 43, 283] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_283

private theorem prime_404206889 : Nat.Prime 404206889 := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 173, 292057] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_173
  · exact prime_292057

private theorem prime_546361 : Nat.Prime 546361 := by
  apply prime_of_lucas_list (a := 33) (fuel := 20) (by decide +kernel)
    [2, 2, 2, 3, 5, 29, 157] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_29
  · exact prime_157

private theorem prime_44273 : Nat.Prime 44273 := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 2, 2767] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2767

private theorem prime_48378081107 : Nat.Prime 48378081107 := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide +kernel)
    [2, 44273, 546361] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_44273
  · exact prime_546361

private theorem prime_593095678509320931910591 : Nat.Prime 593095678509320931910591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 79) (by decide +kernel)
    [2, 3, 3, 5, 337, 404206889, 48378081107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_337
  · exact prime_404206889
  · exact prime_48378081107

private theorem prime_426091 : Nat.Prime 426091 := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide +kernel)
    [2, 3, 5, 7, 2029] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_2029

private theorem prime_73287653 : Nat.Prime 73287653 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 2, 43, 426091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_43
  · exact prime_426091

private theorem prime_16157728856911 : Nat.Prime 16157728856911 := by
  apply prime_of_lucas_list (a := 3) (fuel := 44) (by decide +kernel)
    [2, 3, 5, 7349, 73287653] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7349
  · exact prime_73287653

private theorem prime_627406998753661823172607 : Nat.Prime 627406998753661823172607 := by
  apply prime_of_lucas_list (a := 6) (fuel := 80) (by decide +kernel)
    [2, 3, 13, 17, 3109, 9419, 16157728856911] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_17
  · exact prime_3109
  · exact prime_9419
  · exact prime_16157728856911

private theorem prime_173729 : Nat.Prime 173729 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 2, 61, 89] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_61
  · exact prime_89

private theorem prime_340931 : Nat.Prime 340931 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 5, 103, 331] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_103
  · exact prime_331

private theorem prime_3427223 : Nat.Prime 3427223 := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide +kernel)
    [2, 103, 127, 131] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_103
  · exact prime_127
  · exact prime_131

private theorem prime_603191249 : Nat.Prime 603191249 := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide +kernel)
    [2, 2, 2, 2, 11, 3427223] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_11
  · exact prime_3427223

private theorem prime_631746342029779969 : Nat.Prime 631746342029779969 := by
  apply prime_of_lucas_list (a := 14) (fuel := 60) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 340931, 603191249] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_2
  · exact prime_3
  · exact prime_340931
  · exact prime_603191249

private theorem prime_658515961526949865406407 : Nat.Prime 658515961526949865406407 := by
  apply prime_of_lucas_list (a := 6) (fuel := 80) (by decide +kernel)
    [2, 3, 173729, 631746342029779969] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_173729
  · exact prime_631746342029779969

private theorem prime_68171 : Nat.Prime 68171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide +kernel)
    [2, 5, 17, 401] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_401

private theorem prime_89304011 : Nat.Prime 89304011 := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide +kernel)
    [2, 5, 131, 68171] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_131
  · exact prime_68171

private theorem prime_2904491 : Nat.Prime 2904491 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 5, 127, 2287] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_127
  · exact prime_2287

private theorem prime_5808983 : Nat.Prime 5808983 := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide +kernel)
    [2, 2904491] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_2904491

private theorem prime_6600573113411 : Nat.Prime 6600573113411 := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide +kernel)
    [2, 5, 37, 37, 83, 5808983] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_37
  · exact prime_37
  · exact prime_83
  · exact prime_5808983

private theorem prime_13201146226823 : Nat.Prime 13201146226823 := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide +kernel)
    [2, 6600573113411] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_6600573113411

private theorem prime_742716643947270102843391 : Nat.Prime 742716643947270102843391 := by
  apply prime_of_lucas_list (a := 6) (fuel := 80) (by decide +kernel)
    [2, 3, 3, 5, 7, 89304011, 13201146226823] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_89304011
  · exact prime_13201146226823

private theorem prime_16336729 : Nat.Prime 16336729 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 3, 17, 1483] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_1483

private theorem prime_11437 : Nat.Prime 11437 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 953] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_953

private theorem prime_1513801321 : Nat.Prime 1513801321 := by
  apply prime_of_lucas_list (a := 11) (fuel := 31) (by decide +kernel)
    [2, 2, 2, 3, 5, 1103, 11437] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_1103
  · exact prime_11437

private theorem prime_196794171731 : Nat.Prime 196794171731 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 5, 13, 1513801321] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_1513801321

private theorem prime_742716644607516903211183 : Nat.Prime 742716644607516903211183 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 139, 277, 16336729, 196794171731] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_139
  · exact prime_277
  · exact prime_16336729
  · exact prime_196794171731

private theorem prime_238841 : Nat.Prime 238841 := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 5, 7, 853] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_853

private theorem prime_605597 : Nat.Prime 605597 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 2, 101, 1499] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_101
  · exact prime_1499

private theorem prime_567708429293 : Nat.Prime 567708429293 := by
  apply prime_of_lucas_list (a := 3) (fuel := 40) (by decide +kernel)
    [2, 2, 131, 1789, 605597] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_131
  · exact prime_1789
  · exact prime_605597

private theorem prime_9919001676607297 : Nat.Prime 9919001676607297 := by
  apply prime_of_lucas_list (a := 10) (fuel := 54) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 7, 13, 567708429293] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_7
  · exact prime_13
  · exact prime_567708429293

private theorem prime_753362440862735168443087 : Nat.Prime 753362440862735168443087 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 53, 238841, 9919001676607297] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_53
  · exact prime_238841
  · exact prime_9919001676607297

private theorem prime_23720393 : Nat.Prime 23720393 := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide +kernel)
    [2, 2, 2, 313, 9473] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_313
  · exact prime_9473

private theorem prime_55638409 : Nat.Prime 55638409 := by
  apply prime_of_lucas_list (a := 26) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 3, 7, 67, 4943] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_67
  · exact prime_4943

private theorem prime_3589760602459284641 : Nat.Prime 3589760602459284641 := by
  apply prime_of_lucas_list (a := 3) (fuel := 62) (by decide +kernel)
    [2, 2, 2, 2, 2, 5, 17, 23720393, 55638409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_23720393
  · exact prime_55638409

private theorem prime_5693360315500425440627 : Nat.Prime 5693360315500425440627 := by
  apply prime_of_lucas_list (a := 5) (fuel := 73) (by decide +kernel)
    [2, 13, 61, 3589760602459284641] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_13
  · exact prime_61
  · exact prime_3589760602459284641

private theorem prime_785683723539058710806527 : Nat.Prime 785683723539058710806527 := by
  apply prime_of_lucas_list (a := 6) (fuel := 80) (by decide +kernel)
    [2, 3, 23, 5693360315500425440627] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_5693360315500425440627

private theorem prime_243197 : Nat.Prime 243197 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 163, 373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_163
  · exact prime_373

private theorem prime_391060777 : Nat.Prime 391060777 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 3, 67, 243197] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_67
  · exact prime_243197

private theorem prime_244529 : Nat.Prime 244529 := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide +kernel)
    [2, 2, 2, 2, 17, 29, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_29
  · exact prime_31

private theorem prime_27439909765441 : Nat.Prime 27439909765441 := by
  apply prime_of_lucas_list (a := 14) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 3, 5, 41, 2851, 244529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_5
  · exact prime_41
  · exact prime_2851
  · exact prime_244529

private theorem prime_836992449827293126197247 : Nat.Prime 836992449827293126197247 := by
  apply prime_of_lucas_list (a := 6) (fuel := 80) (by decide +kernel)
    [2, 3, 13, 391060777, 27439909765441] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_391060777
  · exact prime_27439909765441

private theorem prime_366984091 : Nat.Prime 366984091 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 3, 3, 5, 11, 23, 71, 227] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_23
  · exact prime_71
  · exact prime_227

private theorem prime_13504259 : Nat.Prime 13504259 := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide +kernel)
    [2, 719, 9391] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_719
  · exact prime_9391

private theorem prime_324102217 : Nat.Prime 324102217 := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide +kernel)
    [2, 2, 2, 3, 13504259] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_13504259

private theorem prime_16175888619568845593 : Nat.Prime 16175888619568845593 := by
  apply prime_of_lucas_list (a := 3) (fuel := 64) (by decide +kernel)
    [2, 2, 2, 17, 324102217, 366984091] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_17
  · exact prime_324102217
  · exact prime_366984091

private theorem prime_884853459267654991628287 : Nat.Prime 884853459267654991628287 := by
  apply prime_of_lucas_list (a := 5) (fuel := 80) (by decide +kernel)
    [2, 3, 3, 3, 1013, 16175888619568845593] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_1013
  · exact prime_16175888619568845593

private theorem prime_2321213189 : Nat.Prime 2321213189 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 7, 149, 311, 1789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_149
  · exact prime_311
  · exact prime_1789

private theorem prime_14767 : Nat.Prime 14767 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 3, 23, 107] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_107

private theorem prime_28513 : Nat.Prime 28513 := by
  apply prime_of_lucas_list (a := 5) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 3, 3, 11] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_11

private theorem prime_969443 : Nat.Prime 969443 := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide +kernel)
    [2, 17, 28513] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_17
  · exact prime_28513

private theorem prime_4380624022987 : Nat.Prime 4380624022987 := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide +kernel)
    [2, 3, 3, 17, 14767, 969443] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_17
  · exact prime_14767
  · exact prime_969443

private theorem prime_1159193297435673647611903 : Nat.Prime 1159193297435673647611903 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 19, 2321213189, 4380624022987] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_19
  · exact prime_2321213189
  · exact prime_4380624022987

private theorem prime_41060449 : Nat.Prime 41060449 := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 11, 13, 997] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_11
  · exact prime_13
  · exact prime_997

private theorem prime_847284421 : Nat.Prime 847284421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide +kernel)
    [2, 2, 3, 5, 17, 17, 131, 373] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_17
  · exact prime_17
  · exact prime_131
  · exact prime_373

private theorem prime_18640257263 : Nat.Prime 18640257263 := by
  apply prime_of_lucas_list (a := 5) (fuel := 35) (by decide +kernel)
    [2, 11, 847284421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_847284421

private theorem prime_58977773980133 : Nat.Prime 58977773980133 := by
  apply prime_of_lucas_list (a := 3) (fuel := 46) (by decide +kernel)
    [2, 2, 7, 113, 18640257263] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_7
  · exact prime_113
  · exact prime_18640257263

private theorem prime_1176923785993362137022463 : Nat.Prime 1176923785993362137022463 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 3, 3, 3, 3, 41060449, 58977773980133] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_41060449
  · exact prime_58977773980133

private theorem prime_489457 : Nat.Prime 489457 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 2, 2, 2, 3, 3, 3, 11, 103] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_11
  · exact prime_103

private theorem prime_51673 : Nat.Prime 51673 := by
  apply prime_of_lucas_list (a := 7) (fuel := 16) (by decide +kernel)
    [2, 2, 2, 3, 2153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_2153

private theorem prime_3884776141 : Nat.Prime 3884776141 := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 3, 5, 7, 179, 51673] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_179
  · exact prime_51673

private theorem prime_228171705077452441 : Nat.Prime 228171705077452441 := by
  apply prime_of_lucas_list (a := 19) (fuel := 58) (by decide +kernel)
    [2, 2, 2, 3, 5, 489457, 3884776141] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_489457
  · exact prime_3884776141

private theorem prime_1176923801435214492729343 : Nat.Prime 1176923801435214492729343 := by
  apply prime_of_lucas_list (a := 5) (fuel := 80) (by decide +kernel)
    [2, 3, 3, 7, 13, 47, 67, 228171705077452441] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_7
  · exact prime_13
  · exact prime_47
  · exact prime_67
  · exact prime_228171705077452441

private theorem prime_29641 : Nat.Prime 29641 := by
  apply prime_of_lucas_list (a := 7) (fuel := 15) (by decide +kernel)
    [2, 2, 2, 3, 5, 13, 19] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_19

private theorem prime_512263953805252897 : Nat.Prime 512263953805252897 := by
  apply prime_of_lucas_list (a := 5) (fuel := 59) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 3, 13, 13, 269, 2203, 3593, 4943] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_13
  · exact prime_13
  · exact prime_269
  · exact prime_2203
  · exact prime_3593
  · exact prime_4943

private theorem prime_1184353236669837087358207 : Nat.Prime 1184353236669837087358207 := by
  apply prime_of_lucas_list (a := 3) (fuel := 80) (by decide +kernel)
    [2, 3, 13, 29641, 512263953805252897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_29641
  · exact prime_512263953805252897

private def newCorePrimes : Finset ℕ :=
  {228147346695684972445471, 241345950371531281301503, 249497943131077687665343, 264999785091355018394623,
    296547835363798594927867, 313703467884924846486031, 331851631195988541304831, 331851635704416170934271,
    371358322303947430166527, 407753232717003907530751, 415567061348713106505727, 442706750321874050220031,
    456295952696918576534533, 540157559966330609481727, 560660694985880372854783, 593095678509320931910591,
    627406998753661823172607, 658515961526949865406407, 742716643947270102843391, 742716644607516903211183,
    753362440862735168443087, 785683723539058710806527, 836992449827293126197247, 884853459267654991628287,
    1159193297435673647611903, 1176923785993362137022463, 1176923801435214492729343, 1184353236669837087358207}

private theorem prime_of_mem_newCorePrimes {p : ℕ} (hp : p ∈ newCorePrimes) : p.Prime := by
  simp only [newCorePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_228147346695684972445471
  · exact prime_241345950371531281301503
  · exact prime_249497943131077687665343
  · exact prime_264999785091355018394623
  · exact prime_296547835363798594927867
  · exact prime_313703467884924846486031
  · exact prime_331851631195988541304831
  · exact prime_331851635704416170934271
  · exact prime_371358322303947430166527
  · exact prime_407753232717003907530751
  · exact prime_415567061348713106505727
  · exact prime_442706750321874050220031
  · exact prime_456295952696918576534533
  · exact prime_540157559966330609481727
  · exact prime_560660694985880372854783
  · exact prime_593095678509320931910591
  · exact prime_627406998753661823172607
  · exact prime_658515961526949865406407
  · exact prime_742716643947270102843391
  · exact prime_742716644607516903211183
  · exact prime_753362440862735168443087
  · exact prime_785683723539058710806527
  · exact prime_836992449827293126197247
  · exact prime_884853459267654991628287
  · exact prime_1159193297435673647611903
  · exact prime_1176923785993362137022463
  · exact prime_1176923801435214492729343
  · exact prime_1184353236669837087358207

/-- The union of the supported candidates in the two fifth-prime windows. -/
def fifthCorePrimes : Finset ℕ :=
  {117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791,
    314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127,
    487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831,
    648147725985517666303, 842465452428012702013, 891203123142730227457, 921302829984080986111,
    935394667426513682431, 942757631008264484863, 1197513616878056488663, 1360574061077725959937,
    1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551,
    1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767,
    2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391,
    5185181805469602894847, 6493253910922105192447, 6586324892829310687651, 7542082625862726303871,
    8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777,
    10953302443211727306751, 10970302006087645134847, 11514279657385052751871, 13479447061990845223993,
    17383762203182467708417, 17856397159012483403551, 18505519322966204489971, 19606468684492554823507,
    27869410607018449829887, 28518499930082815921663, 30168330516741023596543, 39212932150208625594367,
    43881208024350580539391, 45363262387468670484607, 45546842034530097485311, 45546842632128360292351,
    52312028114205820387327, 60336654983836014215167, 71425588636049933614207, 87762156118087246450687,
    96363567882850084585471, 101141889185838745468927, 103892062574753683079167, 107835577906855462346497,
    114073671855294082177663, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343,
    228147346695684972445471, 241345950371531281301503, 249497943131077687665343, 264999785091355018394623,
    296547835363798594927867, 313703467884924846486031, 331851631195988541304831, 331851635704416170934271,
    371358322303947430166527, 407753232717003907530751, 415567061348713106505727, 442706750321874050220031,
    456295952696918576534533, 540157559966330609481727, 560660694985880372854783, 593095678509320931910591,
    627406998753661823172607, 658515961526949865406407, 742716643947270102843391, 742716644607516903211183,
    753362440862735168443087, 785683723539058710806527, 836992449827293126197247, 884853459267654991628287,
    1159193297435673647611903, 1176923785993362137022463, 1176923801435214492729343, 1184353236669837087358207}

/-- Every supported candidate in the two windows is prime. -/
theorem prime_of_mem_fifthCorePrimes {p : ℕ} (hp : p ∈ fifthCorePrimes) : p.Prime := by
  have covered : fifthCorePrimes ⊆ (Erdos1052Z11SecondCoreCandidatePrimes.survivorPrimes ∪
      Erdos1052Z11FourthHighCorePrimes.highCorePrimes) ∪ newCorePrimes := by decide +kernel
  rcases Finset.mem_union.mp (covered hp) with hOld | hNew
  · rcases Finset.mem_union.mp hOld with hSecond | hHigh
    · exact Erdos1052Z11SecondCoreCandidatePrimes.prime_of_mem_survivorPrimes hSecond
    · exact Erdos1052Z11FourthHighCorePrimes.prime_of_mem_highCorePrimes hHigh
  · exact prime_of_mem_newCorePrimes hNew

end OMA.Erdos1052Z11FifthCorePrimes
