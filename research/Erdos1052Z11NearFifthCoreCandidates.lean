import Erdos1052Z11NearFifthCoreFirstChecks
import Erdos1052Z11NearFifthCoreSecondChecks

namespace OMA.Erdos1052Z11NearFifthCoreCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)

private theorem high_core_rows {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (i : Fin (highMultiplierList b c).length) (j : Fin 26) :
    highCoreRow b c ((highMultiplierList b c).get i) j = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact near_fifth_first_high_core_rows hc i j
  · exact near_fifth_second_high_core_rows hc i j

/-- A prime in the fifth-minimum window with at most two available factors occurs in the catalogue. -/
theorem near_fifth_high_core_cases {b c x a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hxPrime : x.Prime)
    (hxLo : 94 * 10 ^ 24 ≤ x) (hxHi : x < 22 * 10 ^ 26)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2)
    (ha : 1 ≤ a) (hA : a ≤ 90) (hJ : j ≤ 25)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ nearFifthHighCoreCandidates b c :=
  near_fifth_high_core_of_rows hb hc (high_core_rows hb hc) hxPrime hxLo hxHi hF hCard ha hA hJ hShape

theorem near_fifth_high_core_counts :
    (nearFifthHighCoreCandidates 57541523965341613 25364273089539473407).card = 46 ∧
    (nearFifthHighCoreCandidates 57541523965341613 40509232342592651263).card = 46 ∧
    (nearFifthHighCoreCandidates 57541523968855453 25364273089539473407).card = 44 ∧
    (nearFifthHighCoreCandidates 57541523968855453 40509232342592651263).card = 40 := by
  decide +kernel

end OMA.Erdos1052Z11NearFifthCoreCandidates
