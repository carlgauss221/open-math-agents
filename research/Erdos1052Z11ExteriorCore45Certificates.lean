import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11ExteriorPaths
import Erdos1052Z11ExteriorSeedBounds
import Erdos1052Z11PureSuccessorTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCore45Certificates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio exponents_ge_of_core)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private B W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- The shared next-prime cutoff with only the 45-prime core specified. -/
def outerLimit : ℕ := 4240000000000000000000

theorem available_count :
    ∀ b ∈ partners, (availableCoreFactors (coreWith2179742219647188991 b)).card = 17 := by
  decide +kernel

theorem outerLimit_ge_three : 3 ≤ outerLimit := by decide

theorem tailDelta_lt_one : tailDelta outerLimit 21 < 1 := by decide +kernel

/-- The 45 known primes force simultaneous lower bounds on both seed exponents. -/
theorem seed_exponents_ge {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P) :
    382 ≤ m ∧ 78 ≤ e := by
  have hDiv : ∀ b ∈ partners,
      (2 : ℕ) ^ 379 ∣ ∏ p ∈ coreWith2179742219647188991 b, (p + 1) ∧
      (11 : ℕ) ^ 75 ∣ ∏ p ∈ coreWith2179742219647188991 b, (p + 1) := by decide +kernel
  obtain ⟨hm, he⟩ := exponents_ge_of_core hP E hm4 he4 hCore (hDiv b hb).1 (hDiv b hb).2
  omega

/-- The rational upper bound at the shared cutoff is below 2 for both cores. -/
theorem abundance_cap : ∀ b ∈ partners,
    seedRatio 382 78 * (∏ p ∈ coreWith2179742219647188991 b, W p) *
      (B outerLimit ^ (availableCoreFactors (coreWith2179742219647188991 b)).card *
        (1 / (1 - tailDelta outerLimit 21))) < 2 := by
  decide +kernel

end OMA.Erdos1052Z11ExteriorCore45Certificates
