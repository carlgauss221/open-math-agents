import Erdos1052Z11NineSophieLowElevenFactor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieSecondWeightFactor

open scoped BigOperators
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (divisor_prime_factors_of_prime_product raw_sophie_block_scale twice_raw_sophie_block_modEq)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1000

private theorem mul_neg_unit_add_modEq_zero {M : ℕ} (hM : 0 < M) (a : ℕ) :
    a * (M - 1) + a ≡ 0 [MOD M] := calc
  _ = a * ((M - 1) + 1) := by ring
  _ = a * M := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hM)]
  _ ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M a)

private theorem product_modEq_signed_unit {M : ℕ} (hM : 0 < M) {S : Finset ℕ}
    (h : ∀ q ∈ S, q ≡ M - 1 [MOD M]) :
    (∏ q ∈ S, q) ≡ 1 [MOD M] ∨ (∏ q ∈ S, q) ≡ M - 1 [MOD M] := by
  classical
  have hSquare : (M - 1) * (M - 1) ≡ 1 [MOD M] := by
    apply Nat.ModEq.add_right_cancel' (M - 1)
    have hOne : 1 + (M - 1) ≡ 0 [MOD M] := by
      rw [Nat.add_comm 1 (M - 1), Nat.sub_add_cancel (Nat.succ_le_of_lt hM)]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
    exact (mul_neg_unit_add_modEq_zero hM (M - 1)).trans hOne.symm
  induction S using Finset.induction_on with
  | empty => exact Or.inl (by rw [Finset.prod_empty])
  | insert q S hq ih =>
    rw [Finset.prod_insert hq]
    have hHead := h q (Finset.mem_insert_self _ _)
    rcases ih (fun z hz => h z (Finset.mem_insert_of_mem hz)) with hTail | hTail
    · exact Or.inr (by simpa only [mul_one] using hHead.mul hTail)
    · exact Or.inl ((hHead.mul hTail).trans hSquare)

/-- A gap away from zero and from the modulus forces a second block factor
with bounded eleven-adic weight. -/
theorem second_eleven_prime_factor_of_sophie_gap {u p : ℕ} {B : Finset ℕ}
    (hOdd : Odd u) (hLo : 2503 ≤ u) (hProduct : (∏ q ∈ B, q) = (2 ^ (2 * u) + 1) / 5)
    (hPrimes : ∀ q ∈ B, q.Prime) (sign : Bool)
    (hp : p ∈ B) (hpDvd : p ∣ (if sign then plusBlock u else minusBlock u)) (hpBound : p < 10 ^ 512)
    (hGap :
      let M : ℕ := 11 ^ 499
      let r := (((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
      10 ^ 513 < r ∧ r + 10 ^ 513 < M) :
    ∃ q ∈ B, q ∣ (if sign then plusBlock u else minusBlock u) ∧
      q ≠ p ∧ padicValNat 11 (q + 1) ≤ 498 := by
  let Q := if sign then plusBlock u else minusBlock u
  let M : ℕ := 11 ^ 499
  let x := ((2 : ℕ) ^ ((u + 1) / 2) % M + (if sign then 1 else M - 1)) ^ 2 + 1
  change 10 ^ 513 < x % M ∧ x % M + 10 ^ 513 < M at hGap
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
    have hWeight : 499 ≤ padicValNat 11 (q + 1) := by
      by_contra hSmall
      exact hNone ⟨q, hSubset hqFactors, Nat.dvd_of_mem_primeFactors hqFactors, hNe, by omega⟩
    have hDvd : M ∣ q + 1 :=
      (Nat.pow_dvd_iff_le_padicValNat (p := 11) (k := 499) (by decide) (Nat.succ_ne_zero q)).mpr hWeight
    have hNegPlus : M - 1 + 1 ≡ 0 [MOD M] := by
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hM)]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)
    exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hDvd).trans hNegPlus.symm)
  obtain ⟨c,hScale,hNorm⟩ := raw_sophie_block_scale hOdd sign
  let A := 2 * c * p
  have hScaleBound : 2 * c ≤ 10 := by rcases hScale with rfl | rfl <;> decide
  have hA : A < (10 : ℕ) ^ 513 := calc
    _ ≤ 10 * p := Nat.mul_le_mul_right p hScaleBound
    _ < 10 * 10 ^ 512 := Nat.mul_lt_mul_of_pos_left hpBound (by decide)
    _ = _ := (pow_succ' 10 512).symm
  have hRaw := twice_raw_sophie_block_modEq (M := M) hOdd hM sign
  rw [hNorm] at hRaw
  change x ≡ 2 * (c * Q) [MOD M] at hRaw
  have hRawProduct : x ≡ A * (∏ q ∈ S, q) [MOD M] := by
    rw [hQprod] at hRaw
    simpa only [A, mul_assoc] using hRaw
  rcases product_modEq_signed_unit hM hOthers with hPos | hNeg
  · have hResidue : x ≡ A [MOD M] :=
      hRawProduct.trans (by simpa only [mul_one] using hPos.mul_left A)
    have hUpper : x % M < 10 ^ 513 := by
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

#print axioms second_eleven_prime_factor_of_sophie_gap

end OMA.Erdos1052Z11NineSophieSecondWeightFactor
