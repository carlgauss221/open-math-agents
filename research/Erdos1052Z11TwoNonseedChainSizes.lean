import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11TwoNonseedChainSizes

private theorem two_nonseed_chain_exceeds_seeds_of_loss {m r s p loss : ℕ} (hLoss : loss ≤ 1465) (hm : 5006 ≤ m)
    (hrPrime : r.Prime) (hr2 : r ≠ 2) (hrS : r ∣ s + 1) (hSP : s + 1 ≤ p)
    (hBudget : m - loss ≤ padicValNat 2 (r + 1) + padicValNat 2 (s + 1)) :
    2 ^ (m / 2 + 1) < p ∧ 2 ^ 1351 < p := by
  let a := padicValNat 2 (r + 1)
  let b := padicValNat 2 (s + 1)
  have ha : (2 : ℕ) ^ a ∣ r + 1 := pow_padicValNat_dvd
  have hb : (2 : ℕ) ^ b ∣ s + 1 := pow_padicValNat_dvd
  have hCoprime : r.Coprime ((2 : ℕ) ^ b) :=
    Nat.Coprime.pow_right b ((Nat.coprime_primes hrPrime Nat.prime_two).mpr hr2)
  have hDiv : r * 2 ^ b ∣ s + 1 := hCoprime.mul_dvd_of_dvd_of_dvd hrS hb
  have hLEr : (2 : ℕ) ^ a ≤ 2 * r := (Nat.le_of_dvd (Nat.succ_pos r) ha).trans
    (by have hr := hrPrime.pos; omega)
  have hUpper : (2 : ℕ) ^ (m - loss) ≤ 2 * p := calc
    _ ≤ 2 ^ (a + b) := Nat.pow_le_pow_right Nat.zero_lt_two hBudget
    _ = 2 ^ a * 2 ^ b := pow_add _ _ _
    _ ≤ (2 * r) * 2 ^ b := Nat.mul_le_mul_right _ hLEr
    _ = 2 * (r * 2 ^ b) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (s + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos s) hDiv)
    _ ≤ _ := Nat.mul_le_mul_left _ hSP
  have hSize (k : ℕ) (hk : k + 1 < m - loss) : (2 : ℕ) ^ k < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    calc
      2 * (2 : ℕ) ^ k = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      _ < 2 ^ (m - loss) := Nat.pow_lt_pow_right (by decide) hk
      _ ≤ 2 * p := hUpper
  exact ⟨hSize (m / 2 + 1) (by omega), hSize 1351 (by omega)⟩

/-- When the first nonseed prime divides the successor of the second, the
product of their binary valuations forces the last supplier above both cuts. -/
theorem two_nonseed_chain_exceeds_seeds {m r s p : ℕ} (hm : 5006 ≤ m)
    (hrPrime : r.Prime) (hr2 : r ≠ 2) (hrS : r ∣ s + 1) (hSP : s + 1 ≤ p)
    (hBudget : m - 1386 ≤ padicValNat 2 (r + 1) + padicValNat 2 (s + 1)) :
    2 ^ (m / 2 + 1) < p ∧ 2 ^ 1351 < p :=
  two_nonseed_chain_exceeds_seeds_of_loss (loss := 1386) (by decide) hm hrPrime hr2 hrS hSP hBudget

/-- A chain with a binary valuation loss of 1465 still exceeds both seed bounds. -/
theorem two_nonseed_chain_exceeds_seeds_1465 {m r s p : ℕ} (hm : 5006 ≤ m)
    (hrPrime : r.Prime) (hr2 : r ≠ 2) (hrS : r ∣ s + 1) (hSP : s + 1 ≤ p)
    (hBudget : m - 1465 ≤ padicValNat 2 (r + 1) + padicValNat 2 (s + 1)) :
    2 ^ (m / 2 + 1) < p ∧ 2 ^ 1351 < p :=
  two_nonseed_chain_exceeds_seeds_of_loss (loss := 1465) (by decide) hm hrPrime hr2 hrS hSP hBudget

end OMA.Erdos1052Z11TwoNonseedChainSizes
