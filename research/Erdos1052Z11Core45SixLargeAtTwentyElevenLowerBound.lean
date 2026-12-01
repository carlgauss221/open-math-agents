import Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
import Erdos1052Z11Core45SixLargeTwoElevenExponent
import Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound

namespace OMA.Erdos1052Z11Core45SixLargeAtTwentyElevenLowerBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeThreeNonseedRequiresElevenLink
  (core45_six_large_three_nonseed_requires_eleven_link)
open OMA.Erdos1052Z11Core45SixLargeTwoElevenExponent
  (core45_six_large_two_eleven_exponent_lower_bounds)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedTerminalBound
  (core45_six_large_two_nonseed_eleven_bounds)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)

/-- Exactly six large exterior primes at the twenty-exterior frontier
force the eleven exponent to be at least 838 in both 45-prime cores. -/
theorem core45_six_large_at_twenty_eleven_ge_838 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 838 ≤ n.factorization 11 := by
  intro P T G hCount hG
  rcases core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG with
    hThree | hThree | hTwo | hTwo
  · exact (core45_six_large_two_eleven_exponent_lower_bounds h hS hm4 he4 hb hCore
      hCount hG hThree.2.1).1
  · exact (core45_six_large_two_nonseed_eleven_bounds h hS hm4 he4 hb hCore
      hCount hG hThree.2.1 hThree.2.2).1
  · exact (core45_six_large_two_eleven_exponent_lower_bounds h hS hm4 he4 hb hCore
      hCount hG hTwo.2.1).1
  · exact (core45_six_large_three_nonseed_requires_eleven_link h hS hm4 he4 hb hCore
      hCount hG hTwo.1 hTwo.2.1 hTwo.2.2).2

#print axioms core45_six_large_at_twenty_eleven_ge_838

end OMA.Erdos1052Z11Core45SixLargeAtTwentyElevenLowerBound
