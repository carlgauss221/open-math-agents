import Erdos1052Z11NineSophieLowElevenFactor
import Erdos1052Z11NineTwoElevenOccupiedChildWeight
import Mathlib.Data.Nat.MaxPowDiv
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophiePairBinaryChildWeight

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NineTwoElevenOccupiedChildWeight (occupied_sophie_child_weight_le)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false

/-- A large companion in a normalized Sophie pair bounds the binary
weight of a successor supplied by the other factor. -/
theorem sophie_pair_child_weight_le {u x q s : ℕ}
    (hOdd : Odd u) (hu : 2657 ≤ u) (sign : Bool)
    (hPair : (if sign then plusBlock u else minusBlock u) = x * q)
    (hq : (2 : ℕ) ^ 64 ≤ q) (hx : 3 ≤ x)
    (hxOdd : Odd x) (hsOdd : Odd s) (hLink : s ∣ x + 1) :
    padicValNat 2 (s + 1) ≤ (u - 1) / 2 - 15 := by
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
  have hd : (2 : ℕ) ^ 64 ≤ c * q :=
    hq.trans (Nat.le_mul_of_pos_left q (by omega))
  have hSeed : (c * q) * x = R := calc
    _ = c * (x * q) := by ac_rfl
    _ = R := by rw [← hPair]; exact hScale.symm
  exact occupied_sophie_child_weight_le hh hd hx hxOdd hsOdd hSeed hShape hLink
    pow_padicValNat_dvd

#print axioms sophie_pair_child_weight_le

end OMA.Erdos1052Z11SophiePairBinaryChildWeight
