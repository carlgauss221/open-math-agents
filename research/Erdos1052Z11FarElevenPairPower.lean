import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11FarElevenPairPower

private theorem pow_pred_le_of_le_succ {k x : ℕ} (hk : 0 < k)
    (hPow : (2 : ℕ) ^ k ≤ x + 1) : (2 : ℕ) ^ (k - 1) ≤ x := by
  have hDouble : (2 : ℕ) ^ (k - 1) * 2 ≤ x + 1 := by
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hPos : 0 < (2 : ℕ) ^ (k - 1) := Nat.pow_pos Nat.zero_lt_two
  omega

/-- Two distinct primes that divide the same successor give a lower
bound on its predecessor in terms of their two binary weights. -/
theorem star_pair_power_le {r s y a b : ℕ}
    (hPr : r.Prime) (hPs : s.Prime) (hrs : r ≠ s)
    (ha : 0 < a) (hb : 0 < b) (hSum : 3 ≤ a + b)
    (haPow : (2 : ℕ) ^ a ≤ r + 1) (hbPow : (2 : ℕ) ^ b ≤ s + 1)
    (hrDvd : r ∣ y + 1) (hsDvd : s ∣ y + 1) :
    (2 : ℕ) ^ (a + b - 3) ≤ y := by
  have hProdDvd : r * s ∣ y + 1 :=
    ((Nat.coprime_primes hPr hPs).mpr hrs).mul_dvd_of_dvd_of_dvd hrDvd hsDvd
  have hPow : (2 : ℕ) ^ (a + b - 2) ≤ y + 1 := calc
    _ = 2 ^ ((a - 1) + (b - 1)) := by
      rw [show a + b - 2 = (a - 1) + (b - 1) by omega]
    _ = 2 ^ (a - 1) * 2 ^ (b - 1) := pow_add _ _ _
    _ ≤ r * s := Nat.mul_le_mul (pow_pred_le_of_le_succ ha haPow) (pow_pred_le_of_le_succ hb hbPow)
    _ ≤ y + 1 := Nat.le_of_dvd (Nat.succ_pos y) hProdDvd
  rw [show a + b - 3 = (a + b - 2) - 1 by omega]
  exact pow_pred_le_of_le_succ (by omega) hPow

/-- In a chain the odd prime in the intermediate successor is coprime
with the power of two dividing that successor. -/
theorem chain_pair_power_le {r s y a b : ℕ}
    (hPr : r.Prime) (hrTwo : r ≠ 2) (ha : 0 < a)
    (haPow : (2 : ℕ) ^ a ≤ r + 1) (hbDvd : (2 : ℕ) ^ b ∣ s + 1)
    (hrDvd : r ∣ s + 1) (hs : s + 1 ≤ y) :
    (2 : ℕ) ^ (a + b - 3) ≤ y := by
  have hCoprime : r.Coprime ((2 : ℕ) ^ b) :=
    Nat.Coprime.pow_right b ((Nat.coprime_primes hPr Nat.prime_two).mpr hrTwo)
  have hProdDvd : r * 2 ^ b ∣ s + 1 := hCoprime.mul_dvd_of_dvd_of_dvd hrDvd hbDvd
  calc
    (2 : ℕ) ^ (a + b - 3) ≤ 2 ^ ((a - 1) + b) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ = 2 ^ (a - 1) * 2 ^ b := pow_add _ _ _
    _ ≤ r * 2 ^ b := Nat.mul_le_mul_right _ (pow_pred_le_of_le_succ ha haPow)
    _ ≤ s + 1 := Nat.le_of_dvd (Nat.succ_pos s) hProdDvd
    _ ≤ y := hs

#print axioms star_pair_power_le
#print axioms chain_pair_power_le

end OMA.Erdos1052Z11FarElevenPairPower
