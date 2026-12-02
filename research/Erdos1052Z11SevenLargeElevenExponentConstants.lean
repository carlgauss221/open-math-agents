import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11SevenLargeElevenExponentConstants

set_option exponentiation.threshold 160000

private theorem exponent_le_of_power_bound {e cut bound : Nat}
    (he4 : e % 4 = 2) (hCut : cut % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ bound) (hBound : bound < (11 : Nat) ^ (cut + 4)) :
    e ≤ cut := by
  apply Nat.le_of_not_gt
  intro hLarge
  have hAfter : cut + 4 ≤ e := by omega
  exact Nat.not_lt_of_ge
    (Nat.pow_le_pow_right (by decide : 0 < (11 : Nat)) hAfter)
    (Nat.lt_of_le_of_lt hPower hBound)

theorem eleven_exponent_le_137970_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 400 * (1023 * 10 ^ 594) ^ 240) :
    e ≤ 137970 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_139358_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 406 * (1023 * 10 ^ 600) ^ 240) :
    e ≤ 139358 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_151394_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 458 * (1023 * 10 ^ 652) ^ 240) :
    e ≤ 151394 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_74290_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 600) ^ 128) :
    e ≤ 74290 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_111350_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 600) ^ 192) :
    e ≤ 111350 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_129878_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 600) ^ 224) :
    e ≤ 129878 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_73554_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 594) ^ 128) :
    e ≤ 73554 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_110242_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 594) ^ 192) :
    e ≤ 110242 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_128586_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 594) ^ 224) :
    e ≤ 128586 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_137762_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 594) ^ 240) :
    e ≤ 137762 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

theorem eleven_exponent_le_139142_of_seven_large {e : Nat} (he4 : e % 4 = 2)
    (hPower : (11 : Nat) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 600) ^ 240) :
    e ≤ 139142 :=
  exponent_le_of_power_bound he4 (by decide) hPower (by decide +kernel)

#print axioms eleven_exponent_le_139142_of_seven_large
#print axioms eleven_exponent_le_73554_of_seven_large
#print axioms eleven_exponent_le_110242_of_seven_large
#print axioms eleven_exponent_le_128586_of_seven_large
#print axioms eleven_exponent_le_137762_of_seven_large
#print axioms eleven_exponent_le_74290_of_seven_large
#print axioms eleven_exponent_le_111350_of_seven_large
#print axioms eleven_exponent_le_129878_of_seven_large
#print axioms eleven_exponent_le_137970_of_seven_large
#print axioms eleven_exponent_le_139358_of_seven_large
#print axioms eleven_exponent_le_151394_of_seven_large

end OMA.Erdos1052Z11SevenLargeElevenExponentConstants
