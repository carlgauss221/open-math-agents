import Erdos1052Z11NearOneParentPrimeSeedRowsData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData (oneParentPrimeSeedMultiplierCheck
  oneParentPrimeSeedActiveParents)
open OMA.Erdos1052Z11NearOneParentPrimeSeedWheel (oneParentPrimeSeedWheel)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheckWithFuel)
open private parentsUpTo from Erdos1052Z11NearLastSmallParentProducts

/-- The parent catalog before applying the wheel, truncated by the size bound. -/
def oneParentPrimeSeedParents (m : ℕ) : List ℕ := parentsUpTo ((10 ^ 45 - 35) / m)

/-- A parent eliminated by the wheel requires no seed residue check. -/
def oneParentPrimeSeedParentCheck (m p : ℕ) : Bool :=
  let x := m * p - 1
  !decide (x % 4 = 1 ∧ Nat.gcd x oneParentPrimeSeedWheel = 1) ||
    nearPrimeSeedsCheckWithFuel 90 x

/-- Checking a partition of the unfiltered parents covers the filtered multiplier row. -/
theorem one_parent_prime_seed_multiplier_check_of_parents {m : ℕ}
    (hParents : (oneParentPrimeSeedParents m).all (oneParentPrimeSeedParentCheck m) = true) :
    oneParentPrimeSeedMultiplierCheck m = true := by
  rw [oneParentPrimeSeedMultiplierCheck, oneParentPrimeSeedActiveParents, List.all_filter]
  exact hParents

#print axioms one_parent_prime_seed_multiplier_check_of_parents

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
