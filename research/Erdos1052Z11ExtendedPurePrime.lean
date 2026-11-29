import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExtendedPurePrime

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private theorem prime_13477 : Nat.Prime 13477 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 2, 3, 1123] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_12611 : Nat.Prime 12611 := by
  apply prime_of_lucas_list (a := 2) (fuel := 14) (by decide +kernel)
    [2, 5, 13, 97] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_11969 : Nat.Prime 11969 := by
  apply prime_of_lucas_list (a := 3) (fuel := 14) (by decide +kernel)
    [2, 2, 2, 2, 2, 2, 11, 17] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime_30085182649 : Nat.Prime 30085182649 := by
  apply prime_of_lucas_list (a := 13) (fuel := 35) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 3, 3, 3, 431, 11969] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_11969

/-- The pure successor candidate in the extended interval is prime. -/
theorem extended_pure_prime : Nat.Prime 1571367447174874444857343 := by
  apply prime_of_lucas_list (a := 3) (fuel := 81) (by decide +kernel)
    [2, 3, 3, 3, 3, 7, 271, 12611, 13477, 30085182649] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_12611
  · exact prime_13477
  · exact prime_30085182649

theorem extended_pure_shape : (1571367447174874444857343 : ℕ) + 1 = 2 ^ 70 * 11 ^ 3 := by
  decide +kernel

end OMA.Erdos1052Z11ExtendedPurePrime
