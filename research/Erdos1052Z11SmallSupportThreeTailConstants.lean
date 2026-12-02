import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11SmallSupportThreeTailConstants

set_option exponentiation.threshold 19000
set_option maxRecDepth 10000

private theorem eleven_lt_of_factored_three_tail {e w D s d a cap : Nat}
    (hw : w ≤ 4935) (hD : D ≤ 10 ^ d) (hs : s ≤ 10 ^ a)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s)
    (hConst : 1476 * 2 ^ 4937 * (10 ^ d) ^ 2 * 10 ^ a < (11 : Nat) ^ cap) : e < cap := by
  have hCap : (11 : Nat) ^ e ≤ 1476 * 2 ^ 4937 * (10 ^ d) ^ 2 * 10 ^ a :=
    Nat.le_trans h (Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1476 (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hw 2)))
        (Nat.pow_le_pow_left hD 2)) hs)
  exact Nat.lt_of_not_ge fun he =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (11 : Nat)) he)
      (Nat.lt_of_le_of_lt hCap hConst)

/-- The three-tail denominator bound with separate small support. -/
theorem eleven_le_2714_of_factored_three_tail {e w D s : Nat}
    (he : e % 4 = 2) (hw : w ≤ 4935) (hD : D ≤ 10 ^ 646) (hs : s ≤ 10 ^ 45)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s) : e ≤ 2714 := by
  have heLt := eleven_lt_of_factored_three_tail (cap := 2718) hw hD hs h (by decide +kernel)
  omega

/-- The far product bounds improve the same eleven exponent cut. -/
theorem eleven_le_2698_of_factored_three_tail {e w D s : Nat}
    (he : e % 4 = 2) (hw : w ≤ 4935) (hD : D ≤ 10 ^ 639) (hs : s ≤ 10 ^ 45)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s) : e ≤ 2698 := by
  have heLt := eleven_lt_of_factored_three_tail (cap := 2702) hw hD hs h (by decide +kernel)
  omega

#print axioms eleven_le_2714_of_factored_three_tail
#print axioms eleven_le_2698_of_factored_three_tail

end OMA.Erdos1052Z11SmallSupportThreeTailConstants
