import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11ThreeNonseedSupplierArithmetic

private theorem successor_weight_le_double {r : ℕ} (hr : 0 < r) :
    (2 : ℕ) ^ padicValNat 2 (r + 1) ≤ 2 * r :=
  (Nat.le_of_dvd (Nat.succ_pos r) pow_padicValNat_dvd).trans (by omega)

private theorem supplier_mul_pow_le_successor {r s : ℕ} (hCoprime : r.Coprime 2)
    (hDiv : r ∣ s + 1) : r * 2 ^ padicValNat 2 (s + 1) ≤ s + 1 :=
  Nat.le_of_dvd (Nat.succ_pos s)
    ((hCoprime.pow_right _).mul_dvd_of_dvd_of_dvd hDiv pow_padicValNat_dvd)

private theorem exceeds_bound_of_weight_sum {w p k : ℕ}
    (hUpper : (2 : ℕ) ^ w ≤ 4 * p) (hWeight : k + 2 < w) :
    2 ^ k < p := by
  apply Nat.lt_of_mul_lt_mul_left (a := 4)
  calc
    4 * (2 : ℕ) ^ k = 2 ^ (k + 2) := by
      rw [pow_add, Nat.mul_comm 4]
      rfl
    _ < 2 ^ w := Nat.pow_lt_pow_right (by decide) hWeight
    _ ≤ 4 * p := hUpper

/-- Two successive divisibilities place the final prime above the
bound obtained from the three binary successor valuations. -/
theorem three_nonseed_chain_exceeds_bounds {r q s p k : ℕ}
    (hrPrime : r.Prime) (hr2 : r ≠ 2) (hqPrime : q.Prime) (hq2 : q ≠ 2)
    (hrq : r ∣ q + 1) (hqs : q ∣ s + 1) (hsp : s + 1 ≤ p)
    (hWeight : k + 2 < padicValNat 2 (r + 1) + padicValNat 2 (q + 1) +
      padicValNat 2 (s + 1)) :
    2 ^ k < p := by
  let a := padicValNat 2 (r + 1)
  let b := padicValNat 2 (q + 1)
  let c := padicValNat 2 (s + 1)
  have hrTwo := (Nat.coprime_primes hrPrime Nat.prime_two).mpr hr2
  have hqTwo := (Nat.coprime_primes hqPrime Nat.prime_two).mpr hq2
  have hqPositive := hqPrime.pos
  have hFirst : (2 : ℕ) ^ (a + b) ≤ 4 * q := calc
    _ = 2 ^ a * 2 ^ b := pow_add _ _ _
    _ ≤ (2 * r) * 2 ^ b := Nat.mul_le_mul_right _ (successor_weight_le_double hrPrime.pos)
    _ = 2 * (r * 2 ^ b) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (q + 1) := Nat.mul_le_mul_left _ (supplier_mul_pow_le_successor hrTwo hrq)
    _ ≤ 4 * q := by omega
  have hUpper : (2 : ℕ) ^ (a + b + c) ≤ 4 * p := calc
    _ = 2 ^ (a + b) * 2 ^ c := pow_add _ _ _
    _ ≤ (4 * q) * 2 ^ c := Nat.mul_le_mul_right _ hFirst
    _ = 4 * (q * 2 ^ c) := Nat.mul_assoc _ _ _
    _ ≤ 4 * (s + 1) := Nat.mul_le_mul_left _ (supplier_mul_pow_le_successor hqTwo hqs)
    _ ≤ 4 * p := Nat.mul_le_mul_left _ hsp
  exact exceeds_bound_of_weight_sum hUpper hWeight

/-- Two distinct primes dividing the same successor give the same
three-valuation bound for the final prime. -/
theorem three_nonseed_fork_exceeds_bounds {r q s p k : ℕ}
    (hrPrime : r.Prime) (hr2 : r ≠ 2) (hqPrime : q.Prime) (hq2 : q ≠ 2)
    (hrq : r ≠ q) (hrs : r ∣ s + 1) (hqs : q ∣ s + 1) (hsp : s + 1 ≤ p)
    (hWeight : k + 2 < padicValNat 2 (r + 1) + padicValNat 2 (q + 1) +
      padicValNat 2 (s + 1)) :
    2 ^ k < p := by
  let a := padicValNat 2 (r + 1)
  let b := padicValNat 2 (q + 1)
  let c := padicValNat 2 (s + 1)
  have hrTwo := (Nat.coprime_primes hrPrime Nat.prime_two).mpr hr2
  have hqTwo := (Nat.coprime_primes hqPrime Nat.prime_two).mpr hq2
  have hrqCoprime := (Nat.coprime_primes hrPrime hqPrime).mpr hrq
  have hPairDiv : r * q ∣ s + 1 := hrqCoprime.mul_dvd_of_dvd_of_dvd hrs hqs
  have hFirst : (2 : ℕ) ^ (a + b) ≤ 4 * (r * q) := calc
    _ = 2 ^ a * 2 ^ b := pow_add _ _ _
    _ ≤ (2 * r) * (2 * q) := Nat.mul_le_mul (successor_weight_le_double hrPrime.pos)
      (successor_weight_le_double hqPrime.pos)
    _ = (2 * 2) * (r * q) := by ac_rfl
    _ = 4 * (r * q) := rfl
  have hUpper : (2 : ℕ) ^ (a + b + c) ≤ 4 * p := calc
    _ = 2 ^ (a + b) * 2 ^ c := pow_add _ _ _
    _ ≤ (4 * (r * q)) * 2 ^ c := Nat.mul_le_mul_right _ hFirst
    _ = 4 * ((r * q) * 2 ^ c) := Nat.mul_assoc _ _ _
    _ ≤ 4 * (s + 1) := Nat.mul_le_mul_left _
      (supplier_mul_pow_le_successor (hrTwo.mul_left hqTwo) hPairDiv)
    _ ≤ 4 * p := Nat.mul_le_mul_left _ hsp
  exact exceeds_bound_of_weight_sum hUpper hWeight

#print axioms three_nonseed_chain_exceeds_bounds
#print axioms three_nonseed_fork_exceeds_bounds

end OMA.Erdos1052Z11ThreeNonseedSupplierArithmetic
