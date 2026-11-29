import Erdos1052Z11PrimePureTail
import Erdos1052Z11Core45FarCandidatePrimes
import Erdos1052Z11FourthHighCorePrimes

namespace OMA.Erdos1052Z11PrimePureTail

open OMA.Erdos1052Z11Core45FarCandidatePrimes (prime_of_mem_farSurvivorPrimes)
open OMA.Erdos1052Z11FourthHighCorePrimes (prime_of_mem_highCorePrimes)

/-- The three entries of the refined finite list are prime. -/
theorem prime_of_mem_primePureCandidates {p : ℕ} (hp : p ∈ primePureCandidates) : p.Prime := by
  simp only [primePureCandidates, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact prime_of_mem_highCorePrimes (by decide +kernel)
  · exact prime_of_mem_highCorePrimes (by decide +kernel)

/-- Each entry has a successor of the pure form. -/
theorem shape_of_mem_primePureCandidates {p : ℕ} (hp : p ∈ primePureCandidates) :
    ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j := by
  simp only [primePureCandidates, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨29, 12, by decide +kernel⟩
  · exact ⟨13, 18, by decide +kernel⟩
  · exact ⟨21, 16, by decide +kernel⟩

end OMA.Erdos1052Z11PrimePureTail
