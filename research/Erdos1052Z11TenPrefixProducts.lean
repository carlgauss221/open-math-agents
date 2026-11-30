import Erdos1052Z11SevenPrefixGapSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TenPrefixProducts

open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open private seedNum seedDen from Erdos1052Z11FifthPrefixGapSieve

/-- Append one successor weight to an unreduced numerator and denominator. -/
def extendProducts (R : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  (R.1 * (x + 1), R.2 * x)

/-- The core product followed by the weights of the given exterior primes. -/
def prefixProducts (b : ℕ) (xs : List ℕ) : ℕ × ℕ :=
  xs.foldl extendProducts (coreProducts b)

/-- A prefix stays below two on its own and can reach two using k further weights. -/
def tenPrefixFeasible (R : ℕ × ℕ) (x k : ℕ) : Prop :=
  R.1 < 2 * R.2 ∧ 2 * seedDen * R.2 * x ^ k ≤ seedNum * R.1 * (x + 1) ^ k

instance (R : ℕ × ℕ) (x k : ℕ) : Decidable (tenPrefixFeasible R x k) := by
  unfold tenPrefixFeasible
  infer_instance

/-- The tenth-prime bound is used in the second comparison after the first
comparison has bounded the ninth prime. -/
def tenPrefixChecks (R : ℕ × ℕ) : Prop :=
  let L : ℕ := 50000000000000000000000000000
  let Z : ℕ := 10 ^ 70
  let k := R.1 / (2 * R.2 - R.1)
  seedNum * R.1 * (L + 1) ^ 2 < 2 * seedDen * R.2 * L ^ 2 ∧
    seedNum * R.1 * (k + 2) * (Z + 1) < 2 * seedDen * R.2 * (k + 1) * Z

instance (R : ℕ × ℕ) : Decidable (tenPrefixChecks R) := by
  unfold tenPrefixChecks
  infer_instance

end OMA.Erdos1052Z11TenPrefixProducts
