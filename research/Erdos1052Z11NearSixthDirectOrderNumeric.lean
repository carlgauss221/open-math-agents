import Erdos1052Z11NearGroupedSixthMultiplierData
import Erdos1052Z11NearFiveCandidateSupport

namespace OMA.Erdos1052Z11NearSixthDirectOrderNumeric

open OMA.Erdos1052Z11NearGroupedSixthMultiplierData (nearGroupedSixthCoreMultiplierList)
open OMA.Erdos1052Z11NearFiveCandidateSupport (nearFirstFourCandidateList)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList)

/-- The product of the nine binary half-indices used in the order check. -/
def indexProduct : ℕ := 11372603033610223822841818474051

def modularProduct (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * x % indexProduct) 1

def checkFactors (xs : List ℕ) : Bool :=
  decide (Nat.gcd (modularProduct xs) indexProduct = 1)

def coreFactor (p : ℕ) : ℕ :=
  if 5 < p ∧ p < 10 ^ 29 ∧ (p - 1) % 4 = 0 then p - 1 else 1

def knownSourceFactor (p : ℕ) : ℕ :=
  if p < 10 ^ 29 ∧ p % 3 ≠ 0 ∧ (p - 1) % 4 = 0 then p - 1 else 1

def coreOrderCheck (b c j : ℕ) : Bool :=
  let base := 2 * 11 ^ j
  checkFactors ((nearGroupedSixthCoreMultiplierList b c).map
    (fun d => coreFactor (base * d - 1)))

def knownSourceOrderCheck (b c j : ℕ) : Bool :=
  let base := 2 * 11 ^ j
  checkFactors ((nearFirstFourCandidateList b c ++ nearFifthHighCoreList b c).map
    (fun d => knownSourceFactor (base * d - 1)))

end OMA.Erdos1052Z11NearSixthDirectOrderNumeric
