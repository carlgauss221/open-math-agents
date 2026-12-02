import Erdos1052Z11NineSophieSecondWeightFactor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieSmallFirstPrimeSecondWeight

open scoped BigOperators
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (divisor_prime_factors_of_prime_product raw_sophie_block_scale twice_raw_sophie_block_modEq)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private mul_neg_unit_add_modEq_zero product_modEq_signed_unit
  from Erdos1052Z11NineSophieSecondWeightFactor

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1000

/-- A gap away from zero and from the modulus forces a second block factor
with bounded eleven-adic weight. -/
theorem second_eleven_prime_factor_of_sophie_gap_of_power {u p K size : ℕ} {B : Finset ℕ}
    (hOdd : Odd u) (hLo : 2503 ≤ u) (hProduct : (∏ q ∈ B, q) = (2 ^ (2 * u) + 1) / 5)
    (hPrimes : ∀ q ∈ B, q.Prime) (sign : Bool)
    (hp : p ∈ B) (hpDvd : p ∣ (if sign then plusBlock u else minusBlock u)) (hpBound : p < 10 ^ size)
    (hGap :
      let M : ℕ := 11 ^ K
      let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
      10 ^ (size + 1) < r ∧ r + 10 ^ (size + 1) < M) :
    ∃ q ∈ B, q ∣ (if sign then plusBlock u else minusBlock u) ∧
      q ≠ p ∧ padicValNat 11 (q + 1) < K := by
  let Q := if sign then plusBlock u else minusBlock u
  let M : ℕ := 11 ^ K
  let x := ((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1
  change 10 ^ (size + 1) < x % M ∧ x % M + 10 ^ (size + 1) < M at hGap
  have hM : 0 < M := pow_pos (by decide : 0 < (11 : ℕ)) _
  obtain ⟨hBlocks,hPlus,hMinus⟩ := normalized_sophie_blocks_large_product hOdd hLo
  have hQdvd : Q ∣ ∏ q ∈ B, q := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hQpos : 0 < Q := by
    cases sign
    · exact (by decide : 0 < (10 : ℕ) ^ 45).trans hMinus
    · exact (by decide : 0 < (10 : ℕ) ^ 45).trans hPlus
  obtain ⟨hSubset,hFactors⟩ := divisor_prime_factors_of_prime_product hPrimes hQdvd
  have hpFactors : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hPrimes p hp, hpDvd, hQpos.ne'⟩
  let S := Q.primeFactors.erase p
  have hQprod : Q = p * ∏ q ∈ S, q :=
    hFactors.symm.trans (Finset.mul_prod_erase Q.primeFactors (fun q => q) hpFactors).symm
  by_contra hNone
  have hOthers : ∀ q ∈ S, q ≡ M - 1 [MOD M] := by
    intro q hq
    obtain ⟨hNe,hqFactors⟩ := Finset.mem_erase.mp hq
    have hWeight : K ≤ padicValNat 11 (q + 1) := by
      by_contra hSmall
      exact hNone ⟨q, hSubset hqFactors, Nat.dvd_of_mem_primeFactors hqFactors, hNe, by omega⟩
    have hDvd : M ∣ q + 1 :=
      (Nat.pow_dvd_iff_le_padicValNat (p := 11) (k := K) (by decide) (Nat.succ_ne_zero q)).mpr hWeight
    have hNegPlus : M - 1 + 1 ≡ 0 [MOD M] := by
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hM)]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
    exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hDvd).trans hNegPlus.symm)
  obtain ⟨c,hScale,hNorm⟩ := raw_sophie_block_scale hOdd sign
  let A := 2 * c * p
  have hScaleBound : 2 * c ≤ 10 := by rcases hScale with rfl | rfl <;> decide
  have hA : A < (10 : ℕ) ^ (size + 1) := calc
    _ ≤ 10 * p := Nat.mul_le_mul_right p hScaleBound
    _ < 10 * 10 ^ size := Nat.mul_lt_mul_of_pos_left hpBound (by decide)
    _ = _ := (pow_succ' 10 size).symm
  have hRaw := twice_raw_sophie_block_modEq (M := M) hOdd hM sign
  rw [hNorm] at hRaw
  change x ≡ 2 * (c * Q) [MOD M] at hRaw
  have hRawProduct : x ≡ A * (∏ q ∈ S, q) [MOD M] := by
    rw [hQprod] at hRaw
    simpa only [A, mul_assoc] using hRaw
  rcases product_modEq_signed_unit hM hOthers with hPos | hNeg
  · have hResidue : x ≡ A [MOD M] :=
      hRawProduct.trans (by simpa only [mul_one] using hPos.mul_left A)
    have hUpper : x % M < 10 ^ (size + 1) := by
      rw [show x % M = A % M from hResidue]
      exact (Nat.mod_le _ _).trans_lt hA
    exact Nat.lt_asymm hGap.1 hUpper
  · have hResidue := (Nat.mod_modEq x M).trans (hRawProduct.trans (hNeg.mul_left A))
    have hSum : x % M + A ≡ 0 [MOD M] :=
      (hResidue.add_right A).trans (mul_neg_unit_add_modEq_zero hM A)
    have hSumLt : x % M + A < M := (Nat.add_le_add_left hA.le _).trans_lt hGap.2
    have hZero : (x % M + A) % M = 0 % M := hSum
    rw [Nat.mod_eq_of_lt hSumLt, Nat.zero_mod] at hZero
    omega

/-- A first prime below 10^258 and a gap modulo 11^260 force another
factor whose eleven-adic successor weight is at most 259. -/
theorem second_eleven_factor_after_small_first {u p : ℕ} {B : Finset ℕ}
    (hOdd : Odd u) (hLo : 2503 ≤ u) (hProduct : (∏ q ∈ B, q) = (2 ^ (2 * u) + 1) / 5)
    (hPrimes : ∀ q ∈ B, q.Prime) (sign : Bool)
    (hp : p ∈ B) (hpDvd : p ∣ (if sign then plusBlock u else minusBlock u)) (hpBound : p < 10 ^ 258)
    (hGap :
      let M : ℕ := 11 ^ 260
      let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
      10 ^ 259 < r ∧ r + 10 ^ 259 < M) :
    ∃ q ∈ B, q ∣ (if sign then plusBlock u else minusBlock u) ∧
      q ≠ p ∧ padicValNat 11 (q + 1) ≤ 259 := by
  obtain ⟨q, hq, hDiv, hNe, hWeight⟩ :=
    second_eleven_prime_factor_of_sophie_gap_of_power (K := 260) (size := 258)
      hOdd hLo hProduct hPrimes sign hp hpDvd hpBound hGap
  exact ⟨q, hq, hDiv, hNe, by omega⟩

#print axioms second_eleven_prime_factor_of_sophie_gap_of_power
#print axioms second_eleven_factor_after_small_first

end OMA.Erdos1052Z11NineSophieSmallFirstPrimeSecondWeight
