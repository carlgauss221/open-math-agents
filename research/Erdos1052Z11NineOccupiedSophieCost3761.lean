import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052Z11NineTwoElevenOccupiedPairCost
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOccupiedSophieCost3761

open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (PairMargins occupiedSophieRaw occupiedSophieNormalizer occupied_sophie_pair_cost_of_margins)
open private signedQuadratic from Erdos1052Z11NineTwoElevenOccupiedPairCost
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 10000

private theorem margins3761Minus :
    PairMargins (2 ^ 256) 1880 (occupiedSophieRaw 3761 false)
      (occupiedSophieNormalizer 3761 false) 78 155 543 1344 false := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

private theorem margins3761Plus :
    PairMargins (2 ^ 254) 1880 (occupiedSophieRaw 3761 true)
      (occupiedSophieNormalizer 3761 true) 78 155 544 1343 true := by
  constructor <;> (try unfold signedQuadratic) <;> decide +kernel

/-- At half-index 3761, either occupied Sophie pair and its child use more
than `2^254` of the ordinary cofactor product. -/
theorem nine_occupied_sophie_pair_cost_3761 {x q s A B F a b d v : ℕ} (sign : Bool)
    (hPair : (if sign then plusBlock 3761 else minusBlock 3761) = x * q)
    (hA : 0 < A) (hB : 0 < B) (hF : 0 < F)
    (hX : x + 1 = 2 * 11 ^ a * A * s) (hQ : q + 1 = 2 * 11 ^ b * B)
    (hS : s + 1 = 2 ^ v * 11 ^ d * F) (hv : v ≤ 1885)
    (hLow : a ≤ 3 ∨ b ≤ 3) : (2 : ℕ) ^ 254 < A * B * F := by
  have hNorm (s : Bool) :
      occupiedSophieNormalizer 3761 s * (if s then plusBlock 3761 else minusBlock 3761) =
        occupiedSophieRaw 3761 s := by
    cases s <;> decide +kernel
  have hSeed : occupiedSophieNormalizer 3761 sign * (x * q) = occupiedSophieRaw 3761 sign := by
    rw [← hPair]
    exact hNorm sign
  cases sign
  · exact (show (2 : ℕ) ^ 254 ≤ 2 ^ 256 by decide +kernel).trans_lt
      (occupied_sophie_pair_cost_of_margins false margins3761Minus hSeed hA hB hF hX hQ hS hv hLow)
  · exact occupied_sophie_pair_cost_of_margins true margins3761Plus hSeed hA hB hF hX hQ hS hv hLow

#print axioms nine_occupied_sophie_pair_cost_3761

end OMA.Erdos1052Z11NineOccupiedSophieCost3761
