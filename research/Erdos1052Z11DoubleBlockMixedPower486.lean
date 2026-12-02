import Erdos1052Z11SixLargeSophie486Data
import Erdos1052Z11EarlyBinaryBlockWeights
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DoubleBlockMixedPower486

open OMA.Erdos1052Z11SixLargeSophie486Data (SophieBlock486Checks)
open private single_factor_weight_lt from Erdos1052Z11EarlyBinaryBlockWeights

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 650

/-- The nonseed and the two factors of its supplier's block contribute
at most eight times that block. The opposite singleton has eleven weight
at most 485. -/
theorem double_block_mixed_power_le_486 {s A D u p v d t q : ℕ}
    (hA : SophieBlock486Checks s A) (hD : SophieBlock486Checks s D)
    (hAShape : A = u * d) (hDShape : D = p * v * t)
    (hdCap : d ≤ 10 ^ 503) (ht : 0 < t)
    (hp : 0 < p) (hv : 0 < v) (hq : 0 < q) (hq11 : Nat.Coprime 11 q)
    (hLink : q ∣ p + 1) :
    (2 : ℕ) ^ padicValNat 2 (q + 1) *
        11 ^ (padicValNat 11 (q + 1) +
          (padicValNat 11 (u + 1) + (padicValNat 11 (p + 1) + padicValNat 11 (v + 1)))) ≤
      11 ^ 485 * 2 ^ (s + 4) := by
  let w := padicValNat 2 (q + 1)
  let a := padicValNat 11 (q + 1)
  let b := padicValNat 11 (p + 1)
  let c := padicValNat 11 (v + 1)
  let k := padicValNat 11 (u + 1)
  have hqDvd : (2 : ℕ) ^ w * 11 ^ a ∣ q + 1 :=
    ((by decide : Nat.Coprime 2 11).pow w a).mul_dvd_of_dvd_of_dvd
      pow_padicValNat_dvd pow_padicValNat_dvd
  have hpDvd : (11 : ℕ) ^ b * q ∣ p + 1 :=
    (hq11.pow_left b).mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd hLink
  have hLinkPower : (2 : ℕ) ^ w * 11 ^ (a + b) ≤ 4 * p := calc
    _ = (2 ^ w * 11 ^ a) * 11 ^ b := by rw [pow_add, Nat.mul_assoc]
    _ ≤ (q + 1) * 11 ^ b := Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.succ_pos q) hqDvd)
    _ ≤ (2 * q) * 11 ^ b := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (11 ^ b * q) := by ac_rfl
    _ ≤ 2 * (p + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos p) hpDvd)
    _ ≤ 4 * p := by omega
  have hvPower : (11 : ℕ) ^ c ≤ 2 * v :=
    (Nat.le_of_dvd (Nat.succ_pos v) pow_padicValNat_dvd).trans (by omega)
  have hDoubled : 8 * D ≤ (2 : ℕ) ^ (s + 4) := calc
    _ = 2 * (4 * D) := by omega
    _ ≤ 2 * 2 ^ (s + 3) := Nat.mul_le_mul_left _ hD.2.1
    _ = _ := by rw [show s + 4 = s + 3 + 1 by omega, pow_succ (2 : ℕ) (s + 3), Nat.mul_comm]
  have hDoublePower : ((2 : ℕ) ^ w * 11 ^ (a + b)) * 11 ^ c ≤ 2 ^ (s + 4) := calc
    _ ≤ (4 * p) * (2 * v) := Nat.mul_le_mul hLinkPower hvPower
    _ = 8 * (p * v) := by ring
    _ ≤ 8 * D := Nat.mul_le_mul_left _ (hDShape ▸ Nat.le_mul_of_pos_right (p * v) ht)
    _ ≤ _ := hDoubled
  have hk : k < 486 := single_factor_weight_lt hAShape hdCap hA.2.2.1 hA.2.2.2
  change 2 ^ w * 11 ^ (a + (k + (b + c))) ≤ _
  calc
    _ = 11 ^ k * ((2 ^ w * 11 ^ (a + b)) * 11 ^ c) := by simp only [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hDoublePower

#print axioms double_block_mixed_power_le_486

end OMA.Erdos1052Z11DoubleBlockMixedPower486
