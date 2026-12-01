import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11NearSophieWitnessPrimes

set_option maxRecDepth 25000
set_option maxHeartbeats 0

private theorem prime_5 : Nat.Prime 5 := by norm_num1
private theorem prime_7 : Nat.Prime 7 := by norm_num1
private theorem prime_23 : Nat.Prime 23 := by norm_num1
private theorem prime_37 : Nat.Prime 37 := by norm_num1
private theorem prime_47 : Nat.Prime 47 := by norm_num1
private theorem prime_59 : Nat.Prime 59 := by norm_num1
private theorem prime_67 : Nat.Prime 67 := by norm_num1
private theorem prime_71 : Nat.Prime 71 := by norm_num1
private theorem prime_73 : Nat.Prime 73 := by norm_num1
private theorem prime_97 : Nat.Prime 97 := by norm_num1
private theorem prime_103 : Nat.Prime 103 := by norm_num1
private theorem prime_157 : Nat.Prime 157 := by norm_num1
private theorem prime_163 : Nat.Prime 163 := by norm_num1
private theorem prime_191 : Nat.Prime 191 := by norm_num1
private theorem prime_193 : Nat.Prime 193 := by norm_num1
private theorem prime_199 : Nat.Prime 199 := by norm_num1
private theorem prime_223 : Nat.Prime 223 := by norm_num1
private theorem prime_241 : Nat.Prime 241 := by norm_num1
private theorem prime_269 : Nat.Prime 269 := by norm_num1
private theorem prime_271 : Nat.Prime 271 := by norm_num1
private theorem prime_311 : Nat.Prime 311 := by norm_num1
private theorem prime_317 : Nat.Prime 317 := by norm_num1
private theorem prime_379 : Nat.Prime 379 := by norm_num1
private theorem prime_421 : Nat.Prime 421 := by norm_num1
private theorem prime_433 : Nat.Prime 433 := by norm_num1
private theorem prime_443 : Nat.Prime 443 := by norm_num1
private theorem prime_463 : Nat.Prime 463 := by norm_num1
private theorem prime_487 : Nat.Prime 487 := by norm_num1
private theorem prime_577 : Nat.Prime 577 := by norm_num1
private theorem prime_587 : Nat.Prime 587 := by norm_num1
private theorem prime_769 : Nat.Prime 769 := by norm_num1
private theorem prime_797 : Nat.Prime 797 := by norm_num1
private theorem prime_971 : Nat.Prime 971 := by norm_num1
private theorem prime_1153 : Nat.Prime 1153 := by norm_num1
private theorem prime_1297 : Nat.Prime 1297 := by norm_num1
private theorem prime_1637 : Nat.Prime 1637 := by norm_num1
private theorem prime_1907 : Nat.Prime 1907 := by norm_num1
private theorem prime_2161 : Nat.Prime 2161 := by norm_num1
private theorem prime_2267 : Nat.Prime 2267 := by norm_num1
private theorem prime_2377 : Nat.Prime 2377 := by norm_num1
private theorem prime_2467 : Nat.Prime 2467 := by norm_num1
private theorem prime_2473 : Nat.Prime 2473 := by norm_num1
private theorem prime_2593 : Nat.Prime 2593 := by norm_num1
private theorem prime_2693 : Nat.Prime 2693 := by norm_num1
private theorem prime_3457 : Nat.Prime 3457 := by norm_num1
private theorem prime_5801 : Nat.Prime 5801 := by norm_num1
private theorem prime_7309 : Nat.Prime 7309 := by norm_num1
private theorem prime_8353 : Nat.Prime 8353 := by norm_num1
private theorem prime_10639 : Nat.Prime 10639 := by norm_num1
private theorem prime_12097 : Nat.Prime 12097 := by norm_num1
private theorem prime_13007 : Nat.Prime 13007 := by norm_num1
private theorem prime_13049 : Nat.Prime 13049 := by norm_num1
private theorem prime_14221 : Nat.Prime 14221 := by norm_num1
private theorem prime_18433 : Nat.Prime 18433 := by norm_num1
private theorem prime_19163 : Nat.Prime 19163 := by norm_num1
private theorem prime_26881 : Nat.Prime 26881 := by norm_num1
private theorem prime_59239 : Nat.Prime 59239 := by norm_num1
private theorem prime_72577 : Nat.Prime 72577 := by norm_num1
private theorem prime_129793 : Nat.Prime 129793 := by norm_num1
private theorem prime_245909 : Nat.Prime 245909 := by norm_num1
private theorem prime_262657 : Nat.Prime 262657 := by norm_num1
private theorem prime_419329 : Nat.Prime 419329 := by norm_num1
private theorem prime_623881 : Nat.Prime 623881 := by norm_num1
private theorem prime_746497 : Nat.Prime 746497 := by norm_num1
private theorem prime_817777 : Nat.Prime 817777 := by norm_num1
private theorem prime_839809 : Nat.Prime 839809 := by norm_num1
private theorem prime_70691449 : Nat.Prime 70691449 := by norm_num1
private theorem prime_110006209 : Nat.Prime 110006209 := by norm_num1
private theorem prime_209924353 : Nat.Prime 209924353 := by norm_num1
private theorem prime_282617857 : Nat.Prime 282617857 := by norm_num1

/-- Primality certificates for the distinct successor divisors in the table. -/
def sophieWitnessPrimes : List ℕ := [
  5, 7, 23, 37, 47, 59, 67, 71,
  73, 97, 103, 157, 163, 191, 193, 199,
  223, 241, 269, 271, 311, 317, 379, 421,
  433, 443, 463, 487, 577, 587, 769, 797,
  971, 1153, 1297, 1637, 1907, 2161, 2267, 2377,
  2467, 2473, 2593, 2693, 3457, 5801, 7309, 8353,
  10639, 12097, 13007, 13049, 14221, 18433, 19163, 26881,
  59239, 72577, 129793, 245909, 262657, 419329, 623881, 746497,
  817777, 839809, 70691449, 110006209, 209924353, 282617857
]

theorem prime_of_mem_sophie_witness_primes {p : ℕ} (hp : p ∈ sophieWitnessPrimes) : p.Prime := by
  simp only [sophieWitnessPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_5
  · exact prime_7
  · exact prime_23
  · exact prime_37
  · exact prime_47
  · exact prime_59
  · exact prime_67
  · exact prime_71
  · exact prime_73
  · exact prime_97
  · exact prime_103
  · exact prime_157
  · exact prime_163
  · exact prime_191
  · exact prime_193
  · exact prime_199
  · exact prime_223
  · exact prime_241
  · exact prime_269
  · exact prime_271
  · exact prime_311
  · exact prime_317
  · exact prime_379
  · exact prime_421
  · exact prime_433
  · exact prime_443
  · exact prime_463
  · exact prime_487
  · exact prime_577
  · exact prime_587
  · exact prime_769
  · exact prime_797
  · exact prime_971
  · exact prime_1153
  · exact prime_1297
  · exact prime_1637
  · exact prime_1907
  · exact prime_2161
  · exact prime_2267
  · exact prime_2377
  · exact prime_2467
  · exact prime_2473
  · exact prime_2593
  · exact prime_2693
  · exact prime_3457
  · exact prime_5801
  · exact prime_7309
  · exact prime_8353
  · exact prime_10639
  · exact prime_12097
  · exact prime_13007
  · exact prime_13049
  · exact prime_14221
  · exact prime_18433
  · exact prime_19163
  · exact prime_26881
  · exact prime_59239
  · exact prime_72577
  · exact prime_129793
  · exact prime_245909
  · exact prime_262657
  · exact prime_419329
  · exact prime_623881
  · exact prime_746497
  · exact prime_817777
  · exact prime_839809
  · exact prime_70691449
  · exact prime_110006209
  · exact prime_209924353
  · exact prime_282617857

#print axioms prime_of_mem_sophie_witness_primes

end OMA.Erdos1052Z11NearSophieWitnessPrimes
