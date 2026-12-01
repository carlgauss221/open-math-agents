import Erdos1052Z11FourSophieBinaryBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedSuccessorCap

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private sophie_product from Erdos1052Z11FourSophieBinaryBlocks

/-- The factor's residue and an upper bound on its cofactor can exclude a
modulus from the successor of every divisor. -/
theorem not_dvd_succ_of_factor_residue {M F p : ℕ} (hM : 1 < M) (hF : 0 < F)
    (hFactor : p ∣ F) (hCheck : F % M + F / (M - 1) < M) : ¬ M ∣ p + 1 := by
  intro hSucc
  let d := F / p
  have hEq : F = d * p := (Nat.div_mul_cancel hFactor).symm
  have hdPos : 0 < d := Nat.pos_of_ne_zero fun hZero =>
    hF.ne' (by simpa only [hZero, zero_mul] using hEq)
  have hpLo : M - 1 ≤ p := by
    have hLe := Nat.le_of_dvd (Nat.succ_pos p) hSucc
    omega
  have hdLe : d ≤ F / (M - 1) := Nat.div_le_div_left hpLo (by omega)
  have hSumLt : F % M + d < M := (Nat.add_le_add_left hdLe _).trans_lt hCheck
  have hdLt : d < M := (Nat.le_add_left d _).trans_lt hSumLt
  have hProduct : F + d = d * (p + 1) := calc
    _ = d * p + d := congrArg (· + d) hEq
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have hDiv : M ∣ F + d := by
    rw [hProduct]
    exact hSucc.mul_left d
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hDiv
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdLt, Nat.mod_eq_of_lt hSumLt] at hZero
  exact (hdPos.trans_le (Nat.le_add_left d _)).ne' hZero

/-- Two residue checks on the Sophie factors bound the eleven-adic valuation
of the successor of every prime divisor of the binary seed. -/
theorem binary_seed_successor_weight_le_of_sophie_checks {s p cap : ℕ}
    (hsOdd : Odd s) (hp : p.Prime) (hSeed : p ∣ 2 ^ (2 * s) + 1)
    (hMinus : sophieMinus s % 11 ^ (cap + 1) +
      sophieMinus s / (11 ^ (cap + 1) - 1) < 11 ^ (cap + 1))
    (hPlus : sophiePlus s % 11 ^ (cap + 1) +
      sophiePlus s / (11 ^ (cap + 1) - 1) < 11 ^ (cap + 1)) :
    padicValNat 11 (p + 1) ≤ cap := by
  let M : ℕ := 11 ^ (cap + 1)
  have hM : 1 < M := (by decide : (1 : ℕ) < 11 ^ 1).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le cap)))
  have hProduct : 2 ^ (2 * s) + 1 = sophieMinus s * sophiePlus s := sophie_product hsOdd
  have hMinusPos : 0 < sophieMinus s := by
    apply Nat.pos_of_ne_zero
    intro hZero
    rw [hZero, zero_mul] at hProduct
    exact Nat.succ_ne_zero _ hProduct
  have hPlusPos : 0 < sophiePlus s := by
    apply Nat.pos_of_ne_zero
    intro hZero
    rw [hZero, mul_zero] at hProduct
    exact Nat.succ_ne_zero _ hProduct
  have hNo : ¬ M ∣ p + 1 := by
    rw [hProduct] at hSeed
    rcases hp.dvd_mul.mp hSeed with hDiv | hDiv
    · exact not_dvd_succ_of_factor_residue hM hMinusPos hDiv hMinus
    · exact not_dvd_succ_of_factor_residue hM hPlusPos hDiv hPlus
  by_contra! hLarger
  have hEleven : Nat.Prime 11 := by decide
  exact hNo ((hEleven.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
    (by simpa only [Nat.factorization_def _ hEleven] using (Nat.succ_le_of_lt hLarger)))

#print axioms not_dvd_succ_of_factor_residue
#print axioms binary_seed_successor_weight_le_of_sophie_checks

end OMA.Erdos1052Z11BinarySeedSuccessorCap
