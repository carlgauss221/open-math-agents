import Erdos1052Z11FarPrefixWeightTraversal361
import Erdos1052Z11FarNineCatalogData

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixAlpha361 farPrefixBeta361)
open OMA.Erdos1052Z11FarPrefixWeightCheck361 (farPrefixChoices361 farPrefixLeafCheck361)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

/-- Test the available ninth exteriors when the bound from their required weight alone is insufficient. -/
def farPrefixLeafCheck327 (prev : ℕ) (R : ℕ × ℕ) (acc : ℕ) : Bool :=
  farPrefixLeafCheck361 R acc ||
    farNinePrimeList.all (fun y => decide (y ≤ prev ∨ 2 * R.2 * y ≤ R.1 * (y + 1) ∨
      6 * farPrefixAlpha361 R < (farPrefixAlpha361 R - farPrefixBeta361 R) * (y + 1) ∨
      ¬ ((2 : ℕ) ^ (362 - acc) ∣ y + 1)))

def farPrefixWeightCheck327 (b : ℕ) : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ → Bool
  | 0, _, prev, R, acc => farPrefixLeafCheck327 prev R acc
  | fuel + 1, k, prev, R, acc =>
    (farPrefixChoices361 b k prev R acc).all fun row =>
      farPrefixWeightCheck327 b fuel (k + 1) row.1 (extendProducts R row.1) (acc + row.2)

/-- The initial offset makes the inherited weight threshold 362 require an actual weight of 328. -/
def farPrefixProfileCheck327 (b : ℕ) : Bool :=
  farPrefixWeightCheck327 b 8 1 0 (coreProducts b) 34

theorem far_prefix_weight_check_of_choices_327 {b fuel k prev acc : ℕ} {R : ℕ × ℕ}
    {rows : List (ℕ × ℕ)} (hRows : farPrefixChoices361 b k prev R acc = rows)
    (hCheck : rows.all (fun row => farPrefixWeightCheck327 b fuel (k + 1) row.1
      (extendProducts R row.1) (acc + row.2)) = true) :
    farPrefixWeightCheck327 b (fuel + 1) k prev R acc = true := by
  unfold farPrefixWeightCheck327
  rw [hRows]
  exact hCheck

#print axioms far_prefix_weight_check_of_choices_327

end OMA.Erdos1052Z11FarPrefixWeightCheck327
