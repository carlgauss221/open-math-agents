import Erdos1052Z11NineOppositePairOccupiedBudgetKernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOppositePairLowOccupiedBudget

open OMA.Erdos1052Z11NineOppositePairOccupiedBudget (OccupiedPairBudgetRow)
open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (PairMargins occupiedSophieRaw occupiedSophieNormalizer occupied_sophie_pair_cost_of_margins)
open private signedQuadratic from Erdos1052Z11NineTwoElevenOccupiedPairCost
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 10000

private def lowerMarginRow (u : ℕ) (sign : Bool) : OccupiedPairBudgetRow :=
  if u = 4547 then
    if sign then ⟨u, sign, 94, 187, 656, 1623⟩ else ⟨u, sign, 95, 188, 658, 1623⟩
  else
    if sign then ⟨u, sign, 95, 189, 659, 1628⟩ else ⟨u, sign, 94, 187, 657, 1628⟩

private theorem checked_lower_margins {u : ℕ} (sign : Bool) (hu : u = 4547 ∨ u = 4561) :
    let row := lowerMarginRow u sign
    PairMargins (2 ^ 310) ((u - 1) / 2) (occupiedSophieRaw u sign) (occupiedSophieNormalizer u sign)
        row.lowerExponent row.childExponent row.companionExponent row.binaryExponent sign ∧
      occupiedSophieNormalizer u sign * (if sign then plusBlock u else minusBlock u) =
        occupiedSophieRaw u sign := by
  rcases hu with rfl | rfl <;> cases sign <;> constructor
  all_goals
    first
    | decide +kernel
    | constructor <;> (try unfold signedQuadratic) <;> decide +kernel

/-- At these two half-indices the occupied pair and its child require more than
310 bits of the ordinary cofactor budget. -/
theorem nine_occupied_sophie_pair_cost_4547_4561 {u x q s A B F a b d v : ℕ} (sign : Bool)
    (hu : u = 4547 ∨ u = 4561)
    (hPair : (if sign then plusBlock u else minusBlock u) = x * q)
    (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hX : x + 1 = 2 * 11 ^ a * A * s) (hQ : q + 1 = 2 * 11 ^ b * B)
    (hS : s + 1 = 2 ^ v * 11 ^ d * F) (hv : v ≤ (u - 1) / 2 + 5)
    (hLow : a ≤ 3 ∨ b ≤ 3) :
    (2 : ℕ) ^ 310 < A * B * F := by
  obtain ⟨hMargins, hNorm⟩ := checked_lower_margins sign hu
  have hSeed : occupiedSophieNormalizer u sign * (x * q) = occupiedSophieRaw u sign := by
    rw [← hPair]
    exact hNorm
  exact occupied_sophie_pair_cost_of_margins sign hMargins hSeed hA hB hF hX hQ hS hv hLow

#print axioms nine_occupied_sophie_pair_cost_4547_4561

end OMA.Erdos1052Z11NineOppositePairLowOccupiedBudget
