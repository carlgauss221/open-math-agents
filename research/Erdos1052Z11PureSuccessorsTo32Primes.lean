import Erdos1052Z11PureSuccessorsTo30Primes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PureSuccessorsTo32Primes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open private prime_29 from Erdos1052Z11PureSuccessorsTo30Primes
open private prime_89 from Erdos1052Z11PureSuccessorsTo30Primes
open private prime_409 from Erdos1052Z11PureSuccessorsTo30Primes
open private prime_299581489507062026525588062207 from Erdos1052Z11PureSuccessorsTo30Primes
open private prime_368102252705397387954501976063 from Erdos1052Z11PureSuccessorsTo30Primes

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
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_941 : Nat.Prime 941 := by norm_num
private theorem prime_1109 : Nat.Prime 1109 := by norm_num
private theorem prime_1213 : Nat.Prime 1213 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1279 : Nat.Prime 1279 := by norm_num
private theorem prime_1873 : Nat.Prime 1873 := by norm_num
private theorem prime_1877 : Nat.Prime 1877 := by norm_num
private theorem prime_2039 : Nat.Prime 2039 := by norm_num
private theorem prime_5743 : Nat.Prime 5743 := by norm_num

private theorem prime_18731 : Nat.Prime 18731 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 5, 1873] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_1873

private theorem prime_3764181761 : Nat.Prime 3764181761 := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 2, 2, 5, 157, 18731] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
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
  · exact prime_5
  · exact prime_157
  · exact prime_18731

private theorem prime_28211 : Nat.Prime 28211 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 5, 7, 13, 31] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_7
  · exact prime_13
  · exact prime_31

private theorem prime_317033189911211 : Nat.Prime 317033189911211 := by
  apply prime_of_lucas_list (a := 2) (fuel := 49) (by decide +kernel)
    [2, 5, 23, 31, 773, 2039, 28211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_23
  · exact prime_31
  · exact prime_773
  · exact prime_2039
  · exact prime_28211

private theorem prime_1809180783094999839094863822847 : Nat.Prime 1809180783094999839094863822847 := by
  apply prime_of_lucas_list (a := 6) (fuel := 101) (by decide +kernel)
    [2, 3, 17, 89, 167, 3764181761, 317033189911211] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_17
  · exact prime_89
  · exact prime_167
  · exact prime_3764181761
  · exact prime_317033189911211

private theorem prime_158597 : Nat.Prime 158597 := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide +kernel)
    [2, 2, 31, 1279] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_31
  · exact prime_1279

private theorem prime_1268777 : Nat.Prime 1268777 := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 158597] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_158597

private theorem prime_152922047 : Nat.Prime 152922047 := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide +kernel)
    [2, 29, 41, 107, 601] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_29
  · exact prime_41
  · exact prime_107
  · exact prime_601

private theorem prime_8903733264529 : Nat.Prime 8903733264529 := by
  apply prime_of_lucas_list (a := 7) (fuel := 44) (by decide +kernel)
    [2, 2, 2, 2, 3, 1213, 152922047] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_1213
  · exact prime_152922047

private theorem prime_2024562389879685633749760868351 : Nat.Prime 2024562389879685633749760868351 := by
  apply prime_of_lucas_list (a := 3) (fuel := 101) (by decide +kernel)
    [2, 3, 5, 5, 43, 113, 131, 1877, 1268777, 8903733264529] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_5
  · exact prime_43
  · exact prime_113
  · exact prime_131
  · exact prime_1877
  · exact prime_1268777
  · exact prime_8903733264529

private theorem prime_22973 : Nat.Prime 22973 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 2, 5743] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5743

private theorem prime_53171 : Nat.Prime 53171 := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide +kernel)
    [2, 5, 13, 409] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_13
  · exact prime_409

private theorem prime_1855921 : Nat.Prime 1855921 := by
  apply prime_of_lucas_list (a := 23) (fuel := 21) (by decide +kernel)
    [2, 2, 2, 2, 3, 5, 11, 19, 37] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_11
  · exact prime_19
  · exact prime_37

private theorem prime_124213 : Nat.Prime 124213 := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide +kernel)
    [2, 2, 3, 11, 941] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_11
  · exact prime_941

private theorem prime_11924449 : Nat.Prime 11924449 := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 124213] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_124213

private theorem prime_4614717955407975489205634050591 : Nat.Prime 4614717955407975489205634050591 := by
  apply prime_of_lucas_list (a := 3) (fuel := 102) (by decide +kernel)
    [2, 3, 5, 7, 733, 1109, 22973, 53171, 1855921, 11924449] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_733
  · exact prime_1109
  · exact prime_22973
  · exact prime_53171
  · exact prime_1855921
  · exact prime_11924449

private theorem prime_434563 : Nat.Prime 434563 := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide +kernel)
    [2, 3, 23, 47, 67] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_47
  · exact prime_67

private theorem prime_147751421 : Nat.Prime 147751421 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 2, 5, 17, 434563] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_5
  · exact prime_17
  · exact prime_434563

private theorem prime_295502843 : Nat.Prime 295502843 := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 147751421] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_147751421

private theorem prime_205669978729 : Nat.Prime 205669978729 := by
  apply prime_of_lucas_list (a := 7) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 3, 29, 295502843] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_29
  · exact prime_295502843

private theorem prime_1284256741 : Nat.Prime 1284256741 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 2, 3, 5, 13, 19, 193, 449] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_3
  · exact prime_5
  · exact prime_13
  · exact prime_19
  · exact prime_193
  · exact prime_449

private theorem prime_208049592043 : Nat.Prime 208049592043 := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide +kernel)
    [2, 3, 3, 3, 3, 1284256741] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_3
  · exact prime_1284256741

private theorem prime_6466849571604954258834936823807 : Nat.Prime 6466849571604954258834936823807 := by
  apply prime_of_lucas_list (a := 3) (fuel := 103) (by decide +kernel)
    [2, 3, 7, 43, 67, 1249, 205669978729, 208049592043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_43
  · exact prime_67
  · exact prime_1249
  · exact prime_205669978729
  · exact prime_208049592043

/-- Prime candidates of the form 2^a * 11^j - 1 in the window ending at 10^32. -/
def purePrimesTo32 : Finset ℕ :=
  {299581489507062026525588062207, 368102252705397387954501976063,
    1809180783094999839094863822847, 2024562389879685633749760868351,
    4614717955407975489205634050591, 6466849571604954258834936823807}

theorem prime_of_mem_purePrimesTo32 {p : ℕ} (hp : p ∈ purePrimesTo32) : p.Prime := by
  simp only [purePrimesTo32, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_299581489507062026525588062207
  · exact prime_368102252705397387954501976063
  · exact prime_1809180783094999839094863822847
  · exact prime_2024562389879685633749760868351
  · exact prime_4614717955407975489205634050591
  · exact prime_6466849571604954258834936823807

end OMA.Erdos1052Z11PureSuccessorsTo32Primes
