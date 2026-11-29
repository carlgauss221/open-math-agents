import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11ExteriorPaths
import Erdos1052Z11ExteriorSeedBounds
import Erdos1052Z11PureSuccessorTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCore46Certificates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio exponents_ge_of_core)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private B W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

/-- Adjoin one of the two allowed exterior primes to the 45-prime core. -/
def core46 (b c : ℕ) : Finset ℕ := insert c (coreWith2179742219647188991 b)

/-- The strict upper cutoff for the next prime of each enlarged core. -/
def outerLimit (c : ℕ) : ℕ :=
  if c = 25364273089539473407 then 22600000000000000000000 else 8800000000000000000000

theorem available_count :
    ∀ b ∈ partners, ∀ c ∈ closePrimes, (availableCoreFactors (core46 b c)).card = 17 := by
  decide +kernel

theorem outerLimit_ge_three (c : ℕ) : 3 ≤ outerLimit c := by
  unfold outerLimit
  split_ifs <;> decide

theorem tailDelta_lt_one (c : ℕ) : tailDelta (outerLimit c) 22 < 1 := by
  unfold outerLimit
  split_ifs <;> decide +kernel

/-- With either 46-prime core, both seed exponents are at least the stated values. -/
theorem seed_exponents_ge {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hCore : core46 b c ⊆ P) :
    410 ≤ m ∧ 78 ≤ e := by
  have hDiv : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      (2 : ℕ) ^ 409 ∣ ∏ p ∈ core46 b c, (p + 1) ∧
      (11 : ℕ) ^ 76 ∣ ∏ p ∈ core46 b c, (p + 1) := by decide +kernel
  obtain ⟨hm, he⟩ := exponents_ge_of_core hP E hm4 he4 hCore (hDiv b hb c hc).1 (hDiv b hb c hc).2
  omega

/-- The rational upper bound for the whole balance lies below 2 at these cutoffs. -/
theorem abundance_cap : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    seedRatio 410 78 * (∏ p ∈ core46 b c, W p) *
      (B (outerLimit c) ^ (availableCoreFactors (core46 b c)).card *
        (1 / (1 - tailDelta (outerLimit c) 22))) < 2 := by
  decide +kernel

end OMA.Erdos1052Z11ExteriorCore46Certificates
