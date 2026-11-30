import Erdos1052Z11PureSuccessorsTo29Primes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PureSuccessorsTo30Primes

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open private prime_2 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_3 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_7 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_11 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_13 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_23 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_71 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_73 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_113 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_28268449735859372485857247231 from Erdos1052Z11PureSuccessorsTo29Primes
open private prime_31038897942201777945149702143 from Erdos1052Z11PureSuccessorsTo29Primes

private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1993 : Nat.Prime 1993 := by norm_num
private theorem prime_3019 : Nat.Prime 3019 := by norm_num
private theorem prime_3343 : Nat.Prime 3343 := by norm_num
private theorem prime_5011 : Nat.Prime 5011 := by norm_num

private theorem prime_1041745087 : Nat.Prime 1041745087 := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide +kernel)
    [2, 3, 3, 71, 409, 1993] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_3
  · exact prime_71
  · exact prime_409
  · exact prime_1993

private theorem prime_261228707 : Nat.Prime 261228707 := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide +kernel)
    [2, 89, 439, 3343] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_89
  · exact prime_439
  · exact prime_3343

private theorem prime_132181725743 : Nat.Prime 132181725743 := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide +kernel)
    [2, 11, 23, 261228707] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_11
  · exact prime_23
  · exact prime_261228707

private theorem prime_264363451487 : Nat.Prime 264363451487 := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide +kernel)
    [2, 132181725743] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact prime_2
  · exact prime_132181725743

private theorem prime_2114907611897 : Nat.Prime 2114907611897 := by
  apply prime_of_lucas_list (a := 3) (fuel := 41) (by decide +kernel)
    [2, 2, 2, 264363451487] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_264363451487

private theorem prime_299581489507062026525588062207 : Nat.Prime 299581489507062026525588062207 := by
  apply prime_of_lucas_list (a := 6) (fuel := 98) (by decide +kernel)
    [2, 3, 23, 29, 61, 557, 1041745087, 2114907611897] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_23
  · exact prime_29
  · exact prime_61
  · exact prime_557
  · exact prime_1041745087
  · exact prime_2114907611897

private theorem prime_230507 : Nat.Prime 230507 := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide +kernel)
    [2, 23, 5011] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_23
  · exact prime_5011

private theorem prime_1391801267 : Nat.Prime 1391801267 := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide +kernel)
    [2, 3019, 230507] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3019
  · exact prime_230507

private theorem prime_943641259027 : Nat.Prime 943641259027 := by
  apply prime_of_lucas_list (a := 2) (fuel := 40) (by decide +kernel)
    [2, 3, 113, 1391801267] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_113
  · exact prime_1391801267

private theorem prime_4376789 : Nat.Prime 4376789 := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide +kernel)
    [2, 2, 13, 73, 1153] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_13
  · exact prime_73
  · exact prime_1153

private theorem prime_35014313 : Nat.Prime 35014313 := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide +kernel)
    [2, 2, 2, 4376789] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_2
  · exact prime_2
  · exact prime_4376789

private theorem prime_51887080177067 : Nat.Prime 51887080177067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 46) (by decide +kernel)
    [2, 79, 83, 113, 35014313] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_79
  · exact prime_83
  · exact prime_113
  · exact prime_35014313

private theorem prime_368102252705397387954501976063 : Nat.Prime 368102252705397387954501976063 := by
  apply prime_of_lucas_list (a := 13) (fuel := 99) (by decide +kernel)
    [2, 3, 7, 179, 943641259027, 51887080177067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_7
  · exact prime_179
  · exact prime_943641259027
  · exact prime_51887080177067

/-- Prime candidates of the form 2^a * 11^j - 1 in the window ending at 10^30. -/
def purePrimesTo30 : Finset ℕ :=
  {28268449735859372485857247231, 31038897942201777945149702143,
    299581489507062026525588062207, 368102252705397387954501976063}

theorem prime_of_mem_purePrimesTo30 {p : ℕ} (hp : p ∈ purePrimesTo30) : p.Prime := by
  simp only [purePrimesTo30, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact prime_28268449735859372485857247231
  · exact prime_31038897942201777945149702143
  · exact prime_299581489507062026525588062207
  · exact prime_368102252705397387954501976063

end OMA.Erdos1052Z11PureSuccessorsTo30Primes
