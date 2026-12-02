import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11NineElevenChainValuationCuts

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 300000

private theorem short_last_weight_cut :
    (11 : ℕ) ^ 1473 * 2 ^ (2 * 1712 + 5199) ≤ 11 ^ 13094 := by
  decide +kernel

private theorem common_eleven_cut :
    (11 : ℕ) ^ 1473 * 2 ^ (213670 - 384 + 1712) ≤ 11 ^ 63622 := by
  decide +kernel

/-- The last prime in the two-step chain must have a large binary weight. -/
theorem eleven_chain_last_binary_weight_ge_5200 {a b e : ℕ} (ha : a ≤ 1712)
    (he : 13094 ≤ e) (hPower : (11 : ℕ) ^ e < 11 ^ 1473 * 2 ^ (2 * a + b)) :
    5200 ≤ b := by
  by_contra hb
  have hExp : 2 * a + b ≤ 2 * 1712 + 5199 := by omega
  have hUpper : (11 : ℕ) ^ 1473 * 2 ^ (2 * a + b) ≤ 11 ^ 1473 * 2 ^ (2 * 1712 + 5199) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hExp)
  have hLower : (11 : ℕ) ^ 13094 ≤ 11 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he
  exact hPower.not_ge (Nat.le_trans hUpper (Nat.le_trans short_last_weight_cut hLower))

/-- The two-step chain restricts the eleven exponent to a finite interval. -/
theorem eleven_chain_eleven_exp_le_63618 {a b e m : ℕ} (ha : a ≤ 1712)
    (hm : m ≤ 213670) (he4 : e % 4 = 2) (hSum : a + b ≤ m - 384)
    (hPower : (11 : ℕ) ^ e < 11 ^ 1473 * 2 ^ (2 * a + b)) : e ≤ 63618 := by
  by_contra he
  have hExp : 2 * a + b ≤ 213670 - 384 + 1712 := by omega
  have hUpper : (11 : ℕ) ^ 1473 * 2 ^ (2 * a + b) ≤ 11 ^ 1473 * 2 ^ (213670 - 384 + 1712) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hExp)
  have hLower : (11 : ℕ) ^ 63622 ≤ 11 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (by omega)
  exact hPower.not_ge (Nat.le_trans hUpper (Nat.le_trans common_eleven_cut hLower))

/-- A positive correction inside a certified residue gap cannot complete a multiple. -/
theorem not_dvd_add_of_positive_correction_in_gap {x modulus width d : ℕ}
    (hd : 0 < d) (hSmall : d < width) (hGap : x % modulus + width < modulus) :
    ¬ modulus ∣ x + d := by
  intro hDvd
  have hSum : x % modulus + d < modulus :=
    Nat.lt_trans (Nat.add_lt_add_left hSmall _) hGap
  have hDMod : d < modulus := Nat.lt_of_le_of_lt (Nat.le_add_left d _) hSum
  have hRem : (x + d) % modulus = x % modulus + d := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hDMod, Nat.mod_eq_of_lt hSum]
  have hZero := Nat.mod_eq_zero_of_dvd hDvd
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hd (Nat.le_add_left d _)) (hRem.symm.trans hZero)

#print axioms eleven_chain_last_binary_weight_ge_5200
#print axioms eleven_chain_eleven_exp_le_63618
#print axioms not_dvd_add_of_positive_correction_in_gap

end OMA.Erdos1052Z11NineElevenChainValuationCuts
