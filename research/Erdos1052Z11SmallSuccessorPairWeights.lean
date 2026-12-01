import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11SmallSuccessorPairWeights

private theorem exponent_le_150_of_power_le {a x : ℕ} (hx : x ≤ (10 : ℕ) ^ 45)
    (h : (2 : ℕ) ^ a ≤ 2 * (x + 1)) : a ≤ 150 := by
  have hStrict : (2 : ℕ) ^ a < 2 ^ 151 :=
    h.trans_lt ((Nat.mul_le_mul_left 2 (Nat.succ_le_succ hx)).trans_lt (by decide +kernel))
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hStrict)

/-- An odd prime dividing a bounded successor shares its binary valuation budget. -/
theorem binary_successor_pair_weight_le_of_dvd {r d : ℕ} (hdPrime : d.Prime)
    (hd2 : d ≠ 2) (hDvd : d ∣ r + 1) (hrCap : r ≤ (10 : ℕ) ^ 45) :
    padicValNat 2 (r + 1) + padicValNat 2 (d + 1) ≤ 150 := by
  let a := padicValNat 2 (r + 1)
  let b := padicValNat 2 (d + 1)
  have hCoprime : d.Coprime ((2 : ℕ) ^ a) :=
    ((Nat.coprime_primes hdPrime Nat.prime_two).mpr hd2).pow_right a
  have hCombined : d * 2 ^ a ∣ r + 1 :=
    hCoprime.mul_dvd_of_dvd_of_dvd hDvd pow_padicValNat_dvd
  have hWeightD : (2 : ℕ) ^ b ≤ 2 * d :=
    (Nat.le_of_dvd (Nat.succ_pos d) pow_padicValNat_dvd).trans (by have := hdPrime.pos; omega)
  apply exponent_le_150_of_power_le hrCap
  change (2 : ℕ) ^ (a + b) ≤ 2 * (r + 1)
  calc
    _ = 2 ^ b * 2 ^ a := by rw [pow_add, Nat.mul_comm]
    _ ≤ (2 * d) * 2 ^ a := Nat.mul_le_mul_right _ hWeightD
    _ = 2 * (d * 2 ^ a) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_of_dvd (Nat.succ_pos r) hCombined)

/-- Distinct odd prime factors of a bounded successor share the same budget. -/
theorem binary_successor_pair_weight_le_of_common_supplier {r d x : ℕ}
    (hrPrime : r.Prime) (hdPrime : d.Prime) (hr2 : r ≠ 2) (hd2 : d ≠ 2) (hNe : r ≠ d)
    (hrDvd : r ∣ x + 1) (hdDvd : d ∣ x + 1) (hxCap : x ≤ (10 : ℕ) ^ 45) :
    padicValNat 2 (r + 1) + padicValNat 2 (d + 1) ≤ 150 := by
  have hrLo : 3 ≤ r := by have := hrPrime.two_le; omega
  have hdLo : 3 ≤ d := by have := hdPrime.two_le; omega
  have hProd : r * d ≤ x + 1 :=
    Nat.le_of_dvd (Nat.succ_pos x) (Nat.Prime.dvd_mul_of_dvd_ne hNe hrPrime hdPrime hrDvd hdDvd)
  have hScaled : 9 * ((r + 1) * (d + 1)) ≤ 16 * (r * d) := calc
    _ = (3 * (r + 1)) * (3 * (d + 1)) := by rw [Nat.mul_mul_mul_comm]
    _ ≤ (4 * r) * (4 * d) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [Nat.mul_mul_mul_comm]
  have hSuccessors : (r + 1) * (d + 1) ≤ 2 * (r * d) := by omega
  apply exponent_le_150_of_power_le hxCap
  calc
    _ ≤ (r + 1) * (d + 1) := by
      apply Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos d))
      rw [pow_add]
      exact Nat.mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd
    _ ≤ 2 * (r * d) := hSuccessors
    _ ≤ _ := Nat.mul_le_mul_left 2 hProd

#print axioms binary_successor_pair_weight_le_of_dvd
#print axioms binary_successor_pair_weight_le_of_common_supplier

end OMA.Erdos1052Z11SmallSuccessorPairWeights
