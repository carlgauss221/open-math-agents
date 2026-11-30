import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination

namespace OMA.Erdos1052Z11SophieJointSuccessorWeight

private theorem sophie_joint_successor_weight_of_bound {s u v D E C g : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hD : D ≤ C) (hE : E ≤ C)
    (hPolynomial : C ^ 2 + 4 * (C + C + 2) < (11 : ℕ) ^ (g + 1))
    (hu : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * D)
    (hv : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * E) :
    padicValNat 11 (u + 1) ≤ g ∨ padicValNat 11 (v + 1) ≤ g := by
  by_contra! hWeights
  obtain ⟨huWeight, hvWeight⟩ := hWeights
  let M := (11 : ℕ) ^ (g + 1)
  let x := (2 : ℕ) ^ ((s - 1) / 2)
  have hsParity := Nat.odd_iff.mp hsOdd
  have hxSq : x ^ 2 = (2 : ℕ) ^ (s - 1) := by
    dsimp only [x]
    rw [← pow_mul, show (s - 1) / 2 * 2 = s - 1 by omega]
  have hsPower : (2 : ℕ) ^ s = 2 * x ^ 2 := by
    rw [hxSq, Nat.mul_comm 2, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hxPower : (2 : ℕ) ^ ((s + 1) / 2) = 2 * x := by
    dsimp only [x]
    rw [show (s + 1) / 2 = (s - 1) / 2 + 1 by omega, pow_succ, Nat.mul_comm]
  rw [hsPower, hxPower] at hu hv
  have hxPos : 0 < x := Nat.pow_pos Nat.zero_lt_two
  have hxLe : x ≤ x ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hxPos
  have huAdd : u * D + 2 * x = 2 * x ^ 2 + 1 := by
    rw [← hu]
    exact Nat.sub_add_cancel (by omega)
  have huMod : (u : ZMod M) * D + 2 * x = 2 * (x : ZMod M) ^ 2 + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod M)) huAdd
  have hvMod : 2 * (x : ZMod M) ^ 2 + 1 + 2 * x = (v : ZMod M) * E := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod M)) hv
  have hZero (p d : ℕ) (hw : g + 1 ≤ padicValNat 11 (p + 1)) :
      ((p : ZMod M) + 1) * d = 0 := by
    have hd : M ∣ p + 1 :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero p)).mpr hw
    have hp : (p : ZMod M) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (p + 1) M).mpr hd
    rw [hp, zero_mul]
  have hMinus : 2 * (x : ZMod M) ^ 2 - 2 * x + 1 + D = 0 := by
    linear_combination (hZero u D huWeight) - huMod
  have hPlus : 2 * (x : ZMod M) ^ 2 + 2 * x + 1 + E = 0 := by
    linear_combination (hZero v E hvWeight) + hvMod
  have hDiff : (D : ZMod M) - E = 4 * x := by
    linear_combination hMinus - hPlus
  have hSum : (D : ZMod M) + E + 2 = -(4 * (x : ZMod M) ^ 2) := by
    linear_combination hMinus + hPlus
  let delta := max D E - min D E
  let N := delta ^ 2 + 4 * (D + E + 2)
  have hSq : (delta : ZMod M) ^ 2 = ((D : ZMod M) - E) ^ 2 := by
    dsimp only [delta]
    rcases le_total D E with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]
      ring
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
  have hNZero : (N : ZMod M) = 0 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_pow, hSq, hDiff, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_ofNat, hSum]
    ring
  have hDelta : delta ≤ C := (Nat.sub_le _ _).trans (max_le hD hE)
  have hNBound :
      N ≤ C ^ 2 + 4 * (C + C + 2) :=
    Nat.add_le_add (Nat.pow_le_pow_left hDelta 2)
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add hD hE) 2))
  have hNSmall : N < M := hNBound.trans_lt hPolynomial
  have hNPos : 0 < N := by dsimp only [N]; omega
  exact hNSmall.not_ge (Nat.le_of_dvd hNPos ((ZMod.natCast_eq_zero_iff N M).mp hNZero))

set_option exponentiation.threshold 513 in
/-- The two Sophie Germain representatives cannot both have eleven-adic
successor valuation above 512 when their cofactors satisfy the given bounds. -/
theorem sophie_joint_successor_weight {s u v D E : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hD : D ≤ 5 * 10 ^ 266) (hE : E ≤ 5 * 10 ^ 266)
    (hu : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * D)
    (hv : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * E) :
    padicValNat 11 (u + 1) ≤ 512 ∨ padicValNat 11 (v + 1) ≤ 512 :=
  sophie_joint_successor_weight_of_bound hsOdd hsLo hD hE (by decide +kernel) hu hv

set_option exponentiation.threshold 649 in
/-- The two Sophie Germain representatives cannot both have eleven-adic
successor valuation above 648 when their cofactors satisfy the given bounds. -/
theorem sophie_joint_successor_weight_648 {s u v D E : ℕ}
    (hsOdd : Odd s) (hsLo : 2503 ≤ s) (hD : D ≤ 5 * 10 ^ 337) (hE : E ≤ 5 * 10 ^ 337)
    (hu : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * D)
    (hv : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * E) :
    padicValNat 11 (u + 1) ≤ 648 ∨ padicValNat 11 (v + 1) ≤ 648 :=
  sophie_joint_successor_weight_of_bound hsOdd hsLo hD hE (by decide +kernel) hu hv

end OMA.Erdos1052Z11SophieJointSuccessorWeight
