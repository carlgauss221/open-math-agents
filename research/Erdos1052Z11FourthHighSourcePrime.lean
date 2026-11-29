import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthHighSourcePrime

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

private theorem prime_14783 : Nat.Prime 14783 := by
  apply prime_of_lucas_list (a := 5) (fuel := 14) (by decide +kernel)
    [2, 19, 389] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_3193129 : Nat.Prime 3193129 := by
  apply prime_of_lucas_list (a := 29) (fuel := 22) (by decide +kernel)
    [2, 2, 2, 3, 3, 3, 14783] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_14783

private theorem prime_21067 : Nat.Prime 21067 := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide +kernel)
    [2, 3, 3511] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime_379207 : Nat.Prime 379207 := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide +kernel)
    [2, 3, 3, 21067] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_21067

private theorem prime_2275243 : Nat.Prime 2275243 := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide +kernel)
    [2, 3, 379207] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_379207

private theorem prime_30019556143 : Nat.Prime 30019556143 := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide +kernel)
    [2, 3, 3, 733, 2275243] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2275243

/-- The unique high-window source in the far-prime sieve is prime. -/
theorem high_source_prime : Nat.Prime 57036999860165631842623 := by
  apply prime_of_lucas_list (a := 3) (fuel := 76) (by decide +kernel)
    [2, 3, 3, 3, 3, 3673, 3193129, 30019556143] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_3193129
  · exact prime_30019556143

end OMA.Erdos1052Z11FourthHighSourcePrime
