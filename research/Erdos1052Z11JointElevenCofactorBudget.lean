import Erdos1052Z11LargePrimePairSuccessor

namespace OMA.Erdos1052Z11JointElevenCofactorBudget

open OMA.Erdos1052Z11LargePrimePairSuccessor (eleven_seed_successor_weight_le_776)

/-- The cofactor of an exterior divisor of the eleven seed accounts for its
successor valuation up to three powers of eleven. -/
theorem eleven_seed_weight_cofactor_bound {e p d : ℕ}
    (he : 838 ≤ e) (hdPos : 0 < d) (hd : d ≤ 10 ^ 806)
    (hEq : 1 + 11 ^ e = 122 * p * d) :
    ∃ g : ℕ, 11 ^ g ≤ d ∧ padicValNat 11 (p + 1) ≤ g + 3 := by
  let v := padicValNat 11 (p + 1)
  have hvLe : v ≤ e :=
    (eleven_seed_successor_weight_le_776 (by omega : 777 ≤ e) hd hEq).trans (by omega)
  have hPower : (11 : ℕ) ^ v ∣ 11 ^ e := Nat.pow_dvd_pow _ hvLe
  have hDvd : (11 : ℕ) ^ v ∣ p + 1 := pow_padicValNat_dvd
  have hSum : (122 * d) * (p + 1) = 11 ^ e + (122 * d + 1) := by
    calc
      _ = 122 * p * d + 122 * d := by ring
      _ = _ := by rw [← hEq]; ac_rfl
  have hRem : (11 : ℕ) ^ v ∣ 122 * d + 1 := by
    apply (Nat.dvd_add_right hPower).mp
    rw [← hSum]
    exact dvd_mul_of_dvd_right hDvd (122 * d)
  have hBound : (11 : ℕ) ^ v ≤ 11 ^ 3 * d := calc
    _ ≤ 122 * d + 1 := Nat.le_of_dvd (Nat.succ_pos _) hRem
    _ ≤ 11 ^ 3 * d := by
      rw [show (11 : ℕ) ^ 3 = 1331 by decide]
      omega
  refine ⟨v - 3, ?_, show v ≤ v - 3 + 3 by omega⟩
  by_cases hv : v ≤ 3
  · rw [Nat.sub_eq_zero_of_le hv, pow_zero]
    exact hdPos
  · apply (Nat.mul_le_mul_left_iff (by decide : 0 < (11 : ℕ) ^ 3)).mp
    rw [← pow_add, show 3 + (v - 3) = v by omega]
    exact hBound

set_option exponentiation.threshold 806 in
/-- The product budget of the three cofactors bounds their total successor
valuation, with the two binary offsets and one eleven offset included. -/
theorem joint_seed_eleven_weight_le_806 {p q r da db dc s t u : ℕ}
    (hs : 11 ^ s ≤ da) (ht : 11 ^ t ≤ db) (hu : 11 ^ u ≤ dc)
    (hProduct : da * db * dc ≤ 10 ^ 806)
    (hp : padicValNat 11 (p + 1) ≤ s + 15)
    (hq : padicValNat 11 (q + 1) ≤ t + 15)
    (hr : padicValNat 11 (r + 1) ≤ u + 3) :
    padicValNat 11 (p + 1) + padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤ 806 := by
  have hPower : (11 : ℕ) ^ (s + t + u) ≤ 10 ^ 806 := by
    rw [pow_add (11 : ℕ) (s + t) u, pow_add (11 : ℕ) s t]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hs ht) hu).trans hProduct
  have hExponent : s + t + u < 774 := by
    by_contra! hHi
    have hUpper := (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hHi).trans hPower
    exact (by decide +kernel : (10 : ℕ) ^ 806 < 11 ^ 774).not_ge hUpper
  omega

#print axioms eleven_seed_weight_cofactor_bound
#print axioms joint_seed_eleven_weight_le_806

end OMA.Erdos1052Z11JointElevenCofactorBudget
