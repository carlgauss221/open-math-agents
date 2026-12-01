import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PureHighBinarySuccessors

open scoped BigOperators
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 512

/-- Possible small primes with successor supported on two and eleven and
with binary successor weight at least 127. -/
def pureHighBinaryPrimes : Finset ℕ :=
  {170141183460469231731687303715884105727,
    1811663321487076379479006409966733957791743,
    239558786312340678278215723631964820865023,
    337298771127775675015727738873806467777953791}

private def check (a j : ℕ) : Bool :=
  let x := 2 ^ a * 11 ^ j - 1
  if 10 ^ 45 < x ∨ x ∈ pureHighBinaryPrimes then true else
    decide (squarePower x 2 150 (x - 1) % x ≠ 1 % x) ||
      decide (squarePower x 3 150 (x - 1) % x ≠ 1 % x)

private theorem rows_checked : (List.range' 127 23).all (fun a => (List.range 7).all (check a)) = true := by
  decide +kernel

/-- The two Fermat tests leave just four possible primes in the large-weight range. -/
theorem pure_high_binary_prime_mem {x a j : ℕ} (hxPrime : x.Prime) (hxLo : 3 < x)
    (hxHi : x ≤ 10 ^ 45) (ha : 127 ≤ a) (hShape : x + 1 = 2 ^ a * 11 ^ j) :
    x ∈ pureHighBinaryPrimes := by
  have hPos : 0 < (11 : ℕ) ^ j := by positivity
  have haHi : a < 150 := by
    by_contra! hLarge
    have hLo : (2 : ℕ) ^ 150 ≤ 2 ^ a * 11 ^ j :=
      (Nat.pow_le_pow_right (by decide) hLarge).trans (Nat.le_mul_of_pos_right _ hPos)
    have hGap : (10 : ℕ) ^ 45 + 1 < 2 ^ 150 := by decide +kernel
    omega
  have hjHi : j < 7 := by
    by_contra! hLarge
    have hLo : (2 : ℕ) ^ 127 * 11 ^ 7 ≤ 2 ^ a * 11 ^ j := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hLarge)
    have hGap : (10 : ℕ) ^ 45 + 1 < 2 ^ 127 * 11 ^ 7 := by decide +kernel
    omega
  have haMem : a ∈ List.range' 127 23 := by
    exact List.mem_range'.mpr ⟨a - 127, by omega, by omega⟩
  have hRow := List.all_eq_true.mp (List.all_eq_true.mp rows_checked a haMem) j
    (List.mem_range.mpr hjHi)
  by_contra hxOut
  have hxEq : (2 : ℕ) ^ a * 11 ^ j - 1 = x := by omega
  have hBits : x - 1 < (2 : ℕ) ^ 150 :=
    ((Nat.sub_le x 1).trans hxHi).trans_lt (by decide +kernel : (10 : ℕ) ^ 45 < 2 ^ 150)
  have hFermat {b : ℕ} (hbPos : 0 < b) (hbLt : b < x) :
      squarePower x b 150 (x - 1) % x = 1 % x := by
    have hNoDvd : ¬ x ∣ b := fun hd => hbLt.not_ge (Nat.le_of_dvd hbPos hd)
    exact (squarePower_modEq x b 150 (x - 1) hBits).trans
      (Nat.ModEq.pow_card_sub_one_eq_one hxPrime (hxPrime.coprime_iff_not_dvd.mpr hNoDvd).symm)
  simp only [check, hxEq, not_lt_of_ge hxHi, hxOut, or_self, if_false, Bool.or_eq_true,
    decide_eq_true_eq] at hRow
  exact hRow.elim (fun hd => hd (hFermat (by decide) (by omega)))
    (fun hd => hd (hFermat (by decide) hxLo))

#print axioms pure_high_binary_prime_mem

end OMA.Erdos1052Z11PureHighBinarySuccessors
