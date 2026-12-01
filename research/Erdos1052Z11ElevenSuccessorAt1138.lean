import Erdos1052Z11LowElevenSuccessorWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenSuccessorAt1138

open private correctionCoprimeCheck impossible_of_correction_coprime_check
  from Erdos1052Z11LowElevenSuccessorWeight

set_option exponentiation.threshold 4500
set_option maxRecDepth 14000
set_option maxHeartbeats 11000000

private theorem checked_corrections_at_1138 :
    correctionCoprimeCheck ((1 + 11 ^ 1138) / 122) (2 ^ 1961) = true := by
  decide +kernel

/-- A factor of the normalized seed at 1138 with a nontrivial cofactor
cannot supply a divisor of binary successor weight at least 1961. -/
theorem eleven_successor_weight_impossible_1138 {d y r : ℕ}
    (hd : (2 : ℕ) ^ 64 ≤ d) (hy : 1 ≤ y)
    (hSeed : d * y = (1 + 11 ^ 1138) / 122)
    (hDiv : r ∣ y + 1) (hPow : (2 : ℕ) ^ 1961 ∣ r + 1) : False := by
  exact impossible_of_correction_coprime_check (by decide +kernel) checked_corrections_at_1138
    ((by decide : (1 : ℕ) < 2 ^ 64).trans_le hd) hy hSeed hDiv hPow

#print axioms eleven_successor_weight_impossible_1138

end OMA.Erdos1052Z11ElevenSuccessorAt1138
