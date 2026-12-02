import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11N3ThreeTailConstants

set_option exponentiation.threshold 82000

private theorem exponent_lt_of_tail_bound {e w D s wcap dcap scap cap : Nat}
    (hW : w ≤ wcap) (hD : D ≤ dcap) (hs : s ≤ scap)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s)
    (hCut : 1476 * 2 ^ (wcap + 2) * dcap ^ 2 * scap < (11 : Nat) ^ cap) : e < cap := by
  have hUpper : (11 : Nat) ^ e ≤ 1476 * 2 ^ (wcap + 2) * dcap ^ 2 * scap := Nat.le_trans h
    (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hW 2)))
      (Nat.pow_le_pow_left hD 2)) hs)
  exact Nat.lt_of_not_ge fun he =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (11 : Nat)) he)
      (Nat.lt_of_le_of_lt hUpper hCut)

theorem eleven_le_24190_of_factored_three_tail {e w D s : Nat}
    (he : e % 4 = 2) (hW : w ≤ 77376) (hD : D ≤ 10 ^ 697) (hs : s ≤ 10 ^ 503)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s) : e ≤ 24190 := by
  have hCap := exponent_lt_of_tail_bound (cap := 24194) hW hD hs h (by decide +kernel)
  omega

theorem eleven_le_22130_of_factored_three_tail {e w D s : Nat}
    (he : e % 4 = 2) (hW : w ≤ 70824) (hD : D ≤ 10 ^ 639) (hs : s ≤ 10 ^ 445)
    (h : (11 : Nat) ^ e ≤ 1476 * 2 ^ (w + 2) * D ^ 2 * s) : e ≤ 22130 := by
  have hCap := exponent_lt_of_tail_bound (cap := 22134) hW hD hs h (by decide +kernel)
  omega

#print axioms eleven_le_24190_of_factored_three_tail
#print axioms eleven_le_22130_of_factored_three_tail

end OMA.Erdos1052Z11N3ThreeTailConstants
