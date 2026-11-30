import Erdos1052Z11NearExactTenSixthCoreFirstChecks
import Erdos1052Z11NearExactTenSixthCoreSecondChecks

namespace OMA.Erdos1052Z11NearExactTenSixthCoreCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)

private theorem high_core_rows {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (i : Fin (highMultiplierList b c).length) (j : Fin 28) :
    highCoreRow b c ((highMultiplierList b c).get i) j = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact near_exact_ten_sixth_first_high_core_rows hc i j
  · exact near_exact_ten_sixth_second_high_core_rows hc i j

/-- A prime in the sixth-minimum window with at most three available factors occurs in the catalogue. -/
theorem near_exact_ten_sixth_high_core_cases {b c x a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hxPrime : x.Prime)
    (hxLo : 22 * 10 ^ 26 ≤ x) (hxHi : x < 41 * 10 ^ 27)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (hA : a ≤ 95) (hJ : j ≤ 27)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ nearExactTenSixthHighCoreCandidates b c :=
  near_exact_ten_sixth_high_core_of_rows hb hc (high_core_rows hb hc) hxPrime hxLo hxHi hF hCard ha hA hJ hShape

theorem near_exact_ten_sixth_high_core_counts :
    (nearExactTenSixthHighCoreCandidates 57541523965341613 25364273089539473407).card = 56 ∧
    (nearExactTenSixthHighCoreCandidates 57541523965341613 40509232342592651263).card = 59 ∧
    (nearExactTenSixthHighCoreCandidates 57541523968855453 25364273089539473407).card = 53 ∧
    (nearExactTenSixthHighCoreCandidates 57541523968855453 40509232342592651263).card = 57 := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
