import Erdos1052Z11SophieCofactorWeightObstruction
import Erdos1052Z11SophiePairBinaryChildWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieLargeCompanionWeight

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11SophieCofactorWeightObstruction (sophie_cofactor_successor_impossible_of_scale)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false

/-- A companion greater than 10^45 gives the stronger binary weight bound
for a successor supplied by the other factor of a normalized Sophie pair. -/
theorem sophie_pair_child_weight_le_36 {u x q s : ℕ}
    (hOdd : Odd u) (hu : 2657 ≤ u) (sign : Bool)
    (hPair : (if sign then plusBlock u else minusBlock u) = x * q)
    (hq : (10 : ℕ) ^ 45 < q) (hx : 3 ≤ x)
    (hxOdd : Odd x) (hsOdd : Odd s) (hLink : s ∣ x + 1) :
    padicValNat 2 (s + 1) ≤ (u - 1) / 2 - 36 := by
  let h := (u - 1) / 2
  let R := if sign then sophiePlus u else sophieMinus u
  have huMod := Nat.odd_iff.mp hOdd
  have hh : 1328 ≤ h := by dsimp only [h]; omega
  have hDouble : h * 2 + 1 = u := by dsimp only [h]; omega
  have hHalf : h + 1 = (u + 1) / 2 := by dsimp only [h]; omega
  have hCenter : (2 : ℕ) * ((2 : ℕ) ^ h) ^ 2 = 2 ^ u := by
    rw [← pow_mul, ← pow_succ' (2 : ℕ) (h * 2), hDouble]
  have hShift : (2 : ℕ) * 2 ^ h = 2 ^ ((u + 1) / 2) := by
    rw [← pow_succ' (2 : ℕ) h, hHalf]
  have hShiftLe : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ u + 1 :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : (u + 1) / 2 ≤ u)).trans
      (Nat.le_add_right _ _)
  have hShape : R = 2 * ((2 : ℕ) ^ h) ^ 2 + 2 * 2 ^ h + 1 ∨
      R + 2 * 2 ^ h = 2 * ((2 : ℕ) ^ h) ^ 2 + 1 := by
    cases sign
    · right
      change sophieMinus u + 2 * 2 ^ h = 2 * ((2 : ℕ) ^ h) ^ 2 + 1
      rw [hShift, hCenter, sophieMinus]
      exact Nat.sub_add_cancel hShiftLe
    · left
      change sophiePlus u = 2 * ((2 : ℕ) ^ h) ^ 2 + 2 * 2 ^ h + 1
      rw [hShift, hCenter, sophiePlus]
      ac_rfl
  obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale hOdd sign
  have hSeed : (c * q) * x = R := calc
    _ = c * (x * q) := by ac_rfl
    _ = R := by rw [← hPair]; exact hScale.symm
  let b : ℕ := 2 ^ 35
  let M : ℕ := 2 ^ (h - 35)
  change padicValNat 2 (s + 1) ≤ h - 36
  by_contra hHeavy
  have hv : h - 35 ≤ padicValNat 2 (s + 1) := by omega
  have hPow : M ∣ s + 1 := (pow_dvd_pow 2 hv).trans pow_padicValNat_dvd
  have hM : 4 ≤ M := by
    change (2 : ℕ) ^ 2 ≤ 2 ^ (h - 35)
    exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hbM : b * M = (2 : ℕ) ^ h := by
    dsimp only [b, M]
    rw [← pow_add, show 35 + (h - 35) = h by omega]
  have hShapeM : R = 2 * (b * M) ^ 2 + 2 * (b * M) + 1 ∨
      R + 2 * (b * M) = 2 * (b * M) ^ 2 + 1 := by
    simpa only [hbM] using hShape
  have hNumeric : (8 * b ^ 2 + 1 + b) ^ 2 + b ^ 2 < 10 ^ 45 := by
    dsimp only [b]
    decide +kernel
  have hd : (8 * b ^ 2 + 1 + b) ^ 2 + b ^ 2 < c * q :=
    (hNumeric.trans hq).trans_le (Nat.le_mul_of_pos_left q (by omega))
  exact sophie_cofactor_successor_impossible_of_scale hM (Nat.pow_pos Nat.zero_lt_two)
    hd hx hxOdd hsOdd hSeed hShapeM hLink hPow

#print axioms sophie_pair_child_weight_le_36

end OMA.Erdos1052Z11SophieLargeCompanionWeight
