import Lean.Elab.Tactic.Omega

/-! Closed comparisons for the reduced denominator scale. -/

namespace OMA.Erdos1052Z11RefinedElevenConstantsAtTwenty

set_option exponentiation.threshold 60000

def reducedDenominatorCap : Nat := 10 ^ 697 * 2 ^ 4936

def elevenScale : Nat := 1023 * reducedDenominatorCap

theorem reducedDenominatorCap_pos : 0 < reducedDenominatorCap := by
  decide +kernel

theorem eleven_scale_four_le : elevenScale ^ 4 ≤ (11 : Nat) ^ 13080 := by
  decide +kernel

theorem eleven_scale_seed_le :
    122 * (elevenScale ^ 6 * 10 ^ 503) ≤ (11 : Nat) ^ 13080 := by
  decide +kernel

theorem eleven_le_13078_of_power {e : Nat}
    (hPow : (11 : Nat) ^ e < 11 ^ 13080) (hMod : e % 4 = 2) : e ≤ 13078 := by
  have heHi : e < 13080 := Nat.lt_of_not_ge fun heLarge =>
    (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (11 : Nat)) heLarge)) hPow
  clear hPow
  omega

#print axioms eleven_scale_four_le
#print axioms eleven_scale_seed_le
#print axioms eleven_le_13078_of_power

end OMA.Erdos1052Z11RefinedElevenConstantsAtTwenty
