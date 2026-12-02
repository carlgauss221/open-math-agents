import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11NineOppositeBlockValuationCuts

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 400000

theorem opposite_blocks_binary_floor {m w : ℕ} (hm : 19646 ≤ m)
    (hm4 : m % 4 = 2) (hw : w ≤ m - 19644) (hRel : (m / 2 + 1) / 2 < w + 3430) :
    21622 ≤ m := by omega

private theorem cap_from_relative_power {e q qCap eCap : ℕ}
    (he4 : e % 4 = 2) (hCapMod : eCap % 4 = 2) (hq : q ≤ qCap)
    (hCut : (244 * 10 ^ 508 : ℕ) ^ 2 * 2 ^ (2 * qCap) * 11 ^ 980 < 11 ^ (eCap + 4))
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * q) * 11 ^ 980) :
    e ≤ eCap := by
  by_contra he
  have heNext : eCap + 4 ≤ e := by omega
  have hLow : (11 : ℕ) ^ (eCap + 4) ≤ 11 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heNext
  have hBin : (2 : ℕ) ^ (2 * q) ≤ 2 ^ (2 * qCap) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ hq)
  have hUp : (244 * 10 ^ 508 : ℕ) ^ 2 * 2 ^ (2 * q) * 11 ^ 980 ≤
      (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * qCap) * 11 ^ 980 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBin)
  exact hPower.not_ge (Nat.le_trans hUp (Nat.le_trans (Nat.le_of_lt hCut) hLow))

private theorem common_eleven_cut :
    (244 * 10 ^ 508 : ℕ) ^ 2 * 2 ^ (2 * 163296) * 11 ^ 980 < 11 ^ (96366 + 4) := by
  decide +kernel

private theorem far_eleven_cut :
    (244 * 10 ^ 508 : ℕ) ^ 2 * 2 ^ (2 * 156705) * 11 ^ 980 < 11 ^ (92554 + 4) := by
  decide +kernel

theorem opposite_blocks_eleven_cap {m e w : ℕ}
    (hm : m ≤ 213670) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hRel : (m / 2 + 1) / 2 < w + 3430)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * (m - 385 - w)) * 11 ^ 980) :
    e ≤ 96366 :=
  cap_from_relative_power he4 (by decide) (by omega) common_eleven_cut hPower

theorem opposite_blocks_far_eleven_cap {m e w : ℕ}
    (hm : m ≤ 204882) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hRel : (m / 2 + 1) / 2 < w + 3430)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * (m - 385 - w)) * 11 ^ 980) :
    e ≤ 92554 :=
  cap_from_relative_power he4 (by decide) (by omega) far_eleven_cut hPower

#print axioms opposite_blocks_binary_floor
#print axioms opposite_blocks_eleven_cap
#print axioms opposite_blocks_far_eleven_cap

end OMA.Erdos1052Z11NineOppositeBlockValuationCuts
