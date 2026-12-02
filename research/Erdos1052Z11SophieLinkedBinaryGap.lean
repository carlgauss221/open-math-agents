import Erdos1052Z11SophieSourceBudget
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11SophieLinkedBinaryGap

open OMA.Erdos1052Z11SophieSourceBudget (block)

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 6200

private def blockScale (m : ℕ) (negative : Bool) : ℕ :=
  if m = 5314 then
    if negative then 1 else 5
  else
    if negative then 5 else 1

private def rawBlock (h t : ℕ) (negative : Bool) : ℕ :=
  if negative then 2 ^ h + 1 - 2 ^ t else 2 ^ h + 1 + 2 ^ t

private theorem scale_spec {m : ℕ} (hm : m = 5314 ∨ m = 5318) (negative : Bool) :
    0 < blockScale m negative ∧ blockScale m negative ≤ 5 ∧
      blockScale m negative * block m negative = rawBlock (m / 2) ((m / 2 + 1) / 2) negative ∧
      block m negative % 2 = 1 := by
  rcases hm with rfl | rfl <;> cases negative <;> decide +kernel

private theorem raw_gap {h t w : ℕ} (negative : Bool)
    (ht : 5 ≤ t) (hth : t + 4 ≤ h) (hw : w ≤ t + 4) :
    (2 : ℕ) ^ w ≤ 17 * (2 ^ w - rawBlock h t negative % 2 ^ w) := by
  let M := (2 : ℕ) ^ w
  let H := (2 : ℕ) ^ h
  let T := (2 : ℕ) ^ t
  change M ≤ 17 * (M - rawBlock h t negative % M)
  by_cases hw0 : w = 0
  · simp only [M, hw0, pow_zero, Nat.mod_one, Nat.sub_zero]
    decide
  have hM2 : 2 ≤ M := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1 ≤ w)
  have hT32 : 32 ≤ T := Nat.pow_le_pow_right Nat.zero_lt_two ht
  have hH : H ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (hw.trans hth))
  have hH1 : H + 1 ≡ 1 [MOD M] := by
    simpa only [Nat.zero_add] using hH.add_right 1
  have hTH : T ≤ H := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hSub : H + 1 - T + T = H + 1 := Nat.sub_add_cancel (by omega)
  by_cases hwt : w ≤ t
  · have hT : T ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hwt)
    have hA : rawBlock h t negative ≡ 1 [MOD M] := by
      cases negative
      · change H + 1 + T ≡ 1 [MOD M]
        simpa only [Nat.add_zero] using hH1.add hT
      · change H + 1 - T ≡ 1 [MOD M]
        apply Nat.ModEq.add_right_cancel hT
        simpa only [hSub, Nat.add_zero] using hH1
    have hR : rawBlock h t negative % M = 1 :=
      (show rawBlock h t negative % M = 1 % M from hA).trans
        (Nat.mod_eq_of_lt (by omega))
    rw [hR]
    omega
  · have hTM : 2 * T ≤ M := calc
      _ = (2 : ℕ) ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    cases negative
    · change M ≤ 17 * (M - (H + 1 + T) % M)
      have hA := hH1.add_right T
      have hR : (H + 1 + T) % M = 1 + T :=
        (show (H + 1 + T) % M = (1 + T) % M from hA).trans
          (Nat.mod_eq_of_lt (by omega))
      rw [hR]
      omega
    · change M ≤ 17 * (M - (H + 1 - T) % M)
      have hM0 : M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
      have hM1 : M + 1 ≡ 1 [MOD M] := by
        simpa only [Nat.zero_add] using hM0.add_right 1
      have hRight : M - T + 1 + T = M + 1 := by omega
      have hA : H + 1 - T ≡ M - T + 1 [MOD M] := by
        apply Nat.ModEq.add_right_cancel' T
        rw [hSub, hRight]
        exact hH1.trans hM1.symm
      have hR : (H + 1 - T) % M = M - T + 1 :=
        (show (H + 1 - T) % M = (M - T + 1) % M from hA).trans
          (Nat.mod_eq_of_lt (by omega))
      have hUpper : M ≤ 16 * T := calc
        _ ≤ (2 : ℕ) ^ (t + 4) := Nat.pow_le_pow_right Nat.zero_lt_two hw
        _ = _ := by rw [pow_add, show (2 : ℕ) ^ 4 = 16 by decide, Nat.mul_comm]
      rw [hR]
      omega

private theorem gap_le_of_dvd_add {M R c : ℕ} (hc : 0 < c) (hDvd : M ∣ R + c) :
    M - R % M ≤ c := by
  by_contra! hToo
  have hSmall : c < M := by omega
  have hSum : R % M + c < M := by omega
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hDvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hSmall, Nat.mod_eq_of_lt hSum] at hZero
  omega

/-- A linked binary supplier at either small exponent forces the
recipient's binary successor power below 128 times the two cofactors. -/
theorem binary_link_power_le_128_of_sophie_block {m c p q k w : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318) (hc : 0 < c) (hk : 0 < k)
    (hA : block m negative = c * p) (hLink : p + 1 = q * k)
    (hw : w ≤ m / 4 + 5) (hWeight : (2 : ℕ) ^ w ∣ q + 1) :
    (2 : ℕ) ^ w ≤ 2 ^ 7 * c * k := by
  let M := (2 : ℕ) ^ w
  let t := (m / 2 + 1) / 2
  let R := rawBlock (m / 2) t negative
  let d := blockScale m negative
  obtain ⟨hd, hd5, hScale, hOdd⟩ := scale_spec hm negative
  change d * block m negative = R at hScale
  have ht : 5 ≤ t := by dsimp only [t]; omega
  have hth : t + 4 ≤ m / 2 := by dsimp only [t]; omega
  have hwt : w ≤ t + 4 := by dsimp only [t]; omega
  have hBigGap : M ≤ 17 * (M - R % M) := raw_gap negative ht hth hwt
  have hBalance : block m negative + c * (k + 1) = (c * k) * (q + 1) := calc
    _ = c * ((p + 1) + k) := by rw [hA]; ring
    _ = c * (q * k + k) := by rw [hLink]
    _ = _ := by ring
  have hModEq : R + d * c * (k + 1) = (d * c * k) * (q + 1) := calc
    _ = d * (block m negative + c * (k + 1)) := by rw [← hScale]; ring
    _ = _ := by rw [hBalance]; ring
  have hDvd : M ∣ R + d * c * (k + 1) :=
    hModEq.symm ▸ dvd_mul_of_dvd_right hWeight (d * c * k)
  have hGap := gap_le_of_dvd_add (Nat.mul_pos (Nat.mul_pos hd hc) (Nat.succ_pos k)) hDvd
  have hPow : M ≤ 85 * c * (k + 1) := calc
    _ ≤ 17 * (M - R % M) := hBigGap
    _ ≤ 17 * (d * c * (k + 1)) := Nat.mul_le_mul_left _ hGap
    _ ≤ 17 * (5 * c * (k + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd5))
    _ = _ := by ring

  by_cases hw0 : w = 0
  · have hPos : 0 < (2 : ℕ) ^ 7 * c * k :=
      Nat.mul_pos (Nat.mul_pos (by decide) hc) hk
    rw [hw0, pow_zero]
    omega
  have hpOdd : p % 2 = 1 := by
    rw [hA, Nat.mul_mod] at hOdd
    by_contra hp
    have hpEven : p % 2 = 0 := by omega
    simp only [hpEven, Nat.mul_zero, Nat.zero_mod] at hOdd
    omega
  have hqTwo : 2 ∣ q + 1 := (pow_dvd_pow 2 (by omega : 1 ≤ w)).trans hWeight
  have hqOdd : q % 2 = 1 := by
    have hEven := Nat.dvd_iff_mod_eq_zero.mp hqTwo
    omega
  have hk2 : 2 ≤ k := by
    by_contra! hLow
    have hkOne : k = 1 := by omega
    rw [hkOne, Nat.mul_one] at hLink
    omega
  have hTwice : 2 * M ≤ 2 * (2 ^ 7 * c * k) := calc
    _ ≤ 2 * (85 * c * (k + 1)) := Nat.mul_le_mul_left _ hPow
    _ = (85 * c) * (2 * (k + 1)) := by ring
    _ ≤ (85 * c) * (3 * k) := Nat.mul_le_mul_left _ (by omega)
    _ = 255 * c * k := by ring
    _ ≤ 256 * c * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hTwice (by decide)

/-- The coarser power-of-two scale needed by the two-link budget. -/
theorem binary_link_power_le_1024_of_sophie_block {m c p q k w : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318) (hc : 0 < c) (hk : 0 < k)
    (hA : block m negative = c * p) (hLink : p + 1 = q * k)
    (hw : w ≤ m / 4 + 5) (hWeight : (2 : ℕ) ^ w ∣ q + 1) :
    (2 : ℕ) ^ w ≤ 2 ^ 10 * c * k :=
  (binary_link_power_le_128_of_sophie_block negative hm hc hk hA hLink hw hWeight).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

#print axioms binary_link_power_le_128_of_sophie_block
#print axioms binary_link_power_le_1024_of_sophie_block

end OMA.Erdos1052Z11SophieLinkedBinaryGap
