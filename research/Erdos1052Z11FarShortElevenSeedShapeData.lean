import Erdos1052Z11FarSmallBinaryMultiplierData
import Erdos1052Z11FarNineCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open private freeList from Erdos1052Z11Core45FarSieveData

/-- The remaining prime half-indices below the eleven-exponent cutoff 1919. -/
def farShortElevenHalfIndices : List ℕ :=
  [191, 193, 419, 421, 449, 457, 569, 607, 647, 787, 823, 829, 953]

def farShortSingleFreeMultipliers (b : ℕ) : List ℕ := 1 :: freeList b

/-- Multipliers using the core alone, or one member of the nine-prime catalog. -/
def FarShortBaseMultiplier (b M : ℕ) : Prop :=
  M ∈ farSmallBinaryCoreMultiplierList b ∨
    ∃ d ∈ farNinePrimeList, ∃ f ∈ farShortSingleFreeMultipliers b, M = d * f

def FarShortEarlierShape (b z : ℕ) : Prop :=
  ∃ a j M : ℕ, 1 ≤ a ∧ a ≤ 112 ∧ j ≤ 32 ∧
    z + 1 = 2 ^ a * 11 ^ j * M ∧ FarShortBaseMultiplier b M

/-- The multiplier may instead use the other small prime outside the cataloged prefix. -/
def FarShortLaterMultiplier (b j M : ℕ) : Prop :=
  ∃ z f : ℕ, 58922351164924629223 ≤ z ∧ z ≤ 5 * 10 ^ 33 ∧
    FarShortEarlierShape b z ∧ f ∈ farShortSingleFreeMultipliers b ∧ M = z * f ∧ j ≤ 13

def FarShortSmallSeedShape (b q : ℕ) : Prop :=
  ∃ j M : ℕ, j ≤ 32 ∧ q + 1 = 2 * 11 ^ j * M ∧
    (FarShortBaseMultiplier b M ∨ FarShortLaterMultiplier b j M)

end OMA.Erdos1052Z11FarShortElevenSeedShapes
