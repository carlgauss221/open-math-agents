import Mathlib

namespace OMA.Erdos1052Z11SmallTailSuccessorConflicts

private theorem successor_power_le_twice {p : ℕ} (hp : 0 < p) :
    (2 : ℕ) ^ padicValNat 2 (p + 1) ≤ 2 * p :=
  (Nat.le_of_dvd (Nat.succ_pos p) pow_padicValNat_dvd).trans (by omega)

/-- The sum of successor weights precludes an edge between two small exteriors. -/
theorem small_tail_not_dvd_successor {p q : ℕ}
    (hqOdd : Odd q) (hqPos : 0 < q) (hpHi : p + 1 ≤ 10 ^ 45 + 1)
    (hSum : 151 ≤ padicValNat 2 (p + 1) + padicValNat 2 (q + 1)) : ¬ q ∣ p + 1 := by
  intro hDvd
  let a := padicValNat 2 (p + 1)
  let b := padicValNat 2 (q + 1)
  have hBoth : q * 2 ^ a ∣ p + 1 :=
    (hqOdd.coprime_two_right.pow_right a).mul_dvd_of_dvd_of_dvd hDvd pow_padicValNat_dvd
  have hBound : (2 : ℕ) ^ 151 ≤ 2 * (10 ^ 45 + 1) := calc
    _ ≤ (2 : ℕ) ^ (a + b) := Nat.pow_le_pow_right Nat.zero_lt_two hSum
    _ = (2 : ℕ) ^ a * 2 ^ b := pow_add _ _ _
    _ ≤ (2 : ℕ) ^ a * (2 * q) := Nat.mul_le_mul_left _ (successor_power_le_twice hqPos)
    _ = 2 * (q * 2 ^ a) := by ac_rfl
    _ ≤ 2 * (p + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos p) hBoth)
    _ ≤ 2 * (10 ^ 45 + 1) := Nat.mul_le_mul_left 2 hpHi
  exact (by decide +kernel : ¬ (2 : ℕ) ^ 151 ≤ 2 * (10 ^ 45 + 1)) hBound

/-- A small odd successor cannot contain both distinct primes of a pair with this weight. -/
theorem small_tail_not_dvd_same_successor {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpOdd : Odd p) (hqOdd : Odd q) (hne : p ≠ q)
    (hxOdd : Odd x) (hxHi : x + 1 ≤ 10 ^ 45 + 1)
    (hSum : 151 ≤ padicValNat 2 (p + 1) + padicValNat 2 (q + 1))
    (hpDvd : p ∣ x + 1) : ¬ q ∣ x + 1 := by
  intro hqDvd
  have hTwoP : 2 * p ∣ x + 1 :=
    hpOdd.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd hxOdd.add_one.two_dvd hpDvd
  have hCoprime : (2 * p).Coprime q :=
    (hqOdd.coprime_two_right.mul_right ((Nat.coprime_primes hq hp).mpr hne.symm)).symm
  have hProd := hCoprime.mul_dvd_of_dvd_of_dvd hTwoP hqDvd
  have hBound : (2 : ℕ) ^ 151 ≤ 2 * (10 ^ 45 + 1) := calc
    _ ≤ (2 : ℕ) ^ (padicValNat 2 (p + 1) + padicValNat 2 (q + 1)) :=
      Nat.pow_le_pow_right Nat.zero_lt_two hSum
    _ = (2 : ℕ) ^ padicValNat 2 (p + 1) * 2 ^ padicValNat 2 (q + 1) := pow_add _ _ _
    _ ≤ (2 * p) * (2 * q) :=
      Nat.mul_le_mul (successor_power_le_twice hp.pos) (successor_power_le_twice hq.pos)
    _ = 2 * ((2 * p) * q) := by ac_rfl
    _ ≤ 2 * (x + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos x) hProd)
    _ ≤ 2 * (10 ^ 45 + 1) := Nat.mul_le_mul_left 2 hxHi
  exact (by decide +kernel : ¬ (2 : ℕ) ^ 151 ≤ 2 * (10 ^ 45 + 1)) hBound

#print axioms small_tail_not_dvd_successor
#print axioms small_tail_not_dvd_same_successor

end OMA.Erdos1052Z11SmallTailSuccessorConflicts
