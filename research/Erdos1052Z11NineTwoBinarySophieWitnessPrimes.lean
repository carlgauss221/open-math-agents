import Erdos1052Z11NearSophieWitnessPrimes

namespace OMA.Erdos1052Z11NineTwoBinarySophieWitnessPrimes

open OMA.Erdos1052Z11NearSophieWitnessPrimes
  (sophieWitnessPrimes prime_of_mem_sophie_witness_primes)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

private theorem prime_449 : Nat.Prime 449 := by norm_num1
private theorem prime_467 : Nat.Prime 467 := by norm_num1
private theorem prime_647 : Nat.Prime 647 := by norm_num1
private theorem prime_661 : Nat.Prime 661 := by norm_num1
private theorem prime_719 : Nat.Prime 719 := by norm_num1
private theorem prime_839 : Nat.Prime 839 := by norm_num1
private theorem prime_991 : Nat.Prime 991 := by norm_num1
private theorem prime_1277 : Nat.Prime 1277 := by norm_num1
private theorem prime_1291 : Nat.Prime 1291 := by norm_num1
private theorem prime_1567 : Nat.Prime 1567 := by norm_num1
private theorem prime_1699 : Nat.Prime 1699 := by norm_num1
private theorem prime_1783 : Nat.Prime 1783 := by norm_num1
private theorem prime_1973 : Nat.Prime 1973 := by norm_num1
private theorem prime_2381 : Nat.Prime 2381 := by norm_num1
private theorem prime_2531 : Nat.Prime 2531 := by norm_num1
private theorem prime_5333 : Nat.Prime 5333 := by norm_num1
private theorem prime_5879 : Nat.Prime 5879 := by norm_num1
private theorem prime_6967 : Nat.Prime 6967 := by norm_num1
private theorem prime_7297 : Nat.Prime 7297 := by norm_num1
private theorem prime_8641 : Nat.Prime 8641 := by norm_num1
private theorem prime_9619 : Nat.Prime 9619 := by norm_num1
private theorem prime_12289 : Nat.Prime 12289 := by norm_num1
private theorem prime_13879 : Nat.Prime 13879 := by norm_num1
private theorem prime_14177 : Nat.Prime 14177 := by norm_num1
private theorem prime_19009 : Nat.Prime 19009 := by norm_num1
private theorem prime_23279 : Nat.Prime 23279 := by norm_num1
private theorem prime_23291 : Nat.Prime 23291 := by norm_num1
private theorem prime_24407 : Nat.Prime 24407 := by norm_num1
private theorem prime_32261 : Nat.Prime 32261 := by norm_num1
private theorem prime_39367 : Nat.Prime 39367 := by norm_num1
private theorem prime_40847 : Nat.Prime 40847 := by norm_num1
private theorem prime_42337 : Nat.Prime 42337 := by norm_num1
private theorem prime_50383 : Nat.Prime 50383 := by norm_num1
private theorem prime_66529 : Nat.Prime 66529 := by norm_num1
private theorem prime_68473 : Nat.Prime 68473 := by norm_num1
private theorem prime_80191 : Nat.Prime 80191 := by norm_num1
private theorem prime_107137 : Nat.Prime 107137 := by norm_num1
private theorem prime_114371 : Nat.Prime 114371 := by norm_num1
private theorem prime_116329 : Nat.Prime 116329 := by norm_num1
private theorem prime_142019 : Nat.Prime 142019 := by norm_num1
private theorem prime_329473 : Nat.Prime 329473 := by norm_num1
private theorem prime_361001 : Nat.Prime 361001 := by norm_num1
private theorem prime_927557 : Nat.Prime 927557 := by norm_num1
private theorem prime_1161217 : Nat.Prime 1161217 := by norm_num1
private theorem prime_1563017 : Nat.Prime 1563017 := by norm_num1
private theorem prime_1915777 : Nat.Prime 1915777 := by norm_num1
private theorem prime_4596079 : Nat.Prime 4596079 := by norm_num1
private theorem prime_8461039 : Nat.Prime 8461039 := by norm_num1
private theorem prime_8542873 : Nat.Prime 8542873 := by norm_num1
private theorem prime_9577441 : Nat.Prime 9577441 := by norm_num1
private theorem prime_10242761 : Nat.Prime 10242761 := by norm_num1
private theorem prime_17047297 : Nat.Prime 17047297 := by norm_num1
private theorem prime_28371073 : Nat.Prime 28371073 := by norm_num1
private theorem prime_33975937 : Nat.Prime 33975937 := by norm_num1
private theorem prime_212517889 : Nat.Prime 212517889 := by norm_num1

private def newWitnessPrimes : List ℕ :=
  [449, 467, 647, 661, 719, 839, 991, 1277,
   1291, 1567, 1699, 1783, 1973, 2381, 2531, 5333,
   5879, 6967, 7297, 8641, 9619, 12289, 13879, 14177,
   19009, 23279, 23291, 24407, 32261, 39367, 40847, 42337,
   50383, 66529, 68473, 80191, 107137, 114371, 116329, 142019,
   329473, 361001, 927557, 1161217, 1563017, 1915777, 4596079, 8461039,
   8542873, 9577441, 10242761, 17047297, 28371073, 33975937, 212517889]

/-- Reuse the earlier Sophie primes and check each new prime once. -/
def nineSophieWitnessPrimeCheck (q : ℕ) : Bool :=
  sophieWitnessPrimes.contains q || newWitnessPrimes.contains q

theorem prime_of_nine_sophie_witness_prime_check {q : ℕ}
    (h : nineSophieWitnessPrimeCheck q = true) : q.Prime := by
  simp only [nineSophieWitnessPrimeCheck, Bool.or_eq_true] at h
  rcases h with hOld | hNew
  · exact prime_of_mem_sophie_witness_primes (List.contains_iff_mem.mp hOld)
  · have hMem := List.contains_iff_mem.mp hNew
    simp only [newWitnessPrimes, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_449
    · exact prime_467
    · exact prime_647
    · exact prime_661
    · exact prime_719
    · exact prime_839
    · exact prime_991
    · exact prime_1277
    · exact prime_1291
    · exact prime_1567
    · exact prime_1699
    · exact prime_1783
    · exact prime_1973
    · exact prime_2381
    · exact prime_2531
    · exact prime_5333
    · exact prime_5879
    · exact prime_6967
    · exact prime_7297
    · exact prime_8641
    · exact prime_9619
    · exact prime_12289
    · exact prime_13879
    · exact prime_14177
    · exact prime_19009
    · exact prime_23279
    · exact prime_23291
    · exact prime_24407
    · exact prime_32261
    · exact prime_39367
    · exact prime_40847
    · exact prime_42337
    · exact prime_50383
    · exact prime_66529
    · exact prime_68473
    · exact prime_80191
    · exact prime_107137
    · exact prime_114371
    · exact prime_116329
    · exact prime_142019
    · exact prime_329473
    · exact prime_361001
    · exact prime_927557
    · exact prime_1161217
    · exact prime_1563017
    · exact prime_1915777
    · exact prime_4596079
    · exact prime_8461039
    · exact prime_8542873
    · exact prime_9577441
    · exact prime_10242761
    · exact prime_17047297
    · exact prime_28371073
    · exact prime_33975937
    · exact prime_212517889

#print axioms prime_of_nine_sophie_witness_prime_check

end OMA.Erdos1052Z11NineTwoBinarySophieWitnessPrimes
