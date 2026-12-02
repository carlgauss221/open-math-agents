import Erdos1052Z11NineSophieEarlyPairArithmetic
import Erdos1052Z11NineSophieEarlyTwoFactorRows
import Erdos1052Z11NineSophieEarlyTripleCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieEarlyBlockBounds

open scoped BigOperators
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NineSophieEarlyPairArithmetic
  (early_two_factor_eleven_weight_le_409 other_cofactor_bound_of_two_factor_block)
open OMA.Erdos1052Z11NineSophieEarlyTwoFactorRows (early_sophie_two_factor_row)
open OMA.Erdos1052Z11NineSophieEarlyTripleCaps
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

/-- A clean two-factor block leaves a restricted budget for all
ordinary cofactors outside its two factors. -/
theorem early_two_factor_opposite_cofactor_bound {u p q j k A D Z : ℕ}
    (huLo : 2657 ≤ u) (huHi : u ≤ 4156) (huOdd : Odd u) (sign : Bool)
    (hQ : (if sign then plusBlock u else minusBlock u) = p * q)
    (hP : p + 1 = 2 * 11 ^ j * A) (hNext : q + 1 = 2 * 11 ^ k * D)
    (hj : j ≤ 3) (hk : k ≤ 498) (hJoint : A * D * Z ≤ 10 ^ 508) :
    Z ≤ 2 ^ 638 ∧ (u ≤ 2788 → Z ≤ 2 ^ 465) := by
  let Q := if sign then plusBlock u else minusBlock u
  let R := if sign then sophiePlus u else sophieMinus u
  obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale huOdd sign
  change R = c * Q at hScale
  change Q = p * q at hQ
  have hR := early_sophie_raw_floor (show 3 ≤ u by omega) sign
  change (2 : ℕ) ^ (u - 1) ≤ R at hR
  rw [hScale, hQ] at hR
  have hLower : (2 : ℕ) ^ (u - 1) ≤ 5 * (p * q) :=
    hR.trans (Nat.mul_le_mul_right _ (show c ≤ 5 by omega))
  by_cases huLow : u ≤ 2788
  · obtain ⟨hSize, _, hNo⟩ := early_sophie_two_factor_row huLo huLow huOdd sign
    have hkLow : k ≤ 409 := early_two_factor_eleven_weight_le_409 hQ hNext hSize hNo
    have hTight : Z ≤ 2 ^ 465 := other_cofactor_bound_of_two_factor_block huLo
      (show j + k ≤ 412 by omega) hP hNext hLower hJoint (by decide +kernel)
    exact ⟨hTight.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by decide)), fun _ => hTight⟩
  · have huHigh : 2789 ≤ u := by omega
    exact ⟨other_cofactor_bound_of_two_factor_block huHigh
      (show j + k ≤ 501 by omega) hP hNext hLower hJoint (by decide +kernel),
      fun h => (huLow h).elim⟩

/-- The two residue margins force a lower bound for the cofactor product
of a clean three-factor block. -/
theorem early_three_factor_cofactor_bounds {u : ℕ} {cf j : ℕ → ℕ}
    (huLo : 2657 ≤ u) (huHi : u ≤ 4156) (huOdd : Odd u) (sign : Bool) :
    let Q := if sign then plusBlock u else minusBlock u
    let S := Q.primeFactors
    S.card = 3 →
    (∏ v ∈ S, v) = Q →
    (∀ v ∈ S, 0 < v) →
    (∀ v ∈ S, v + 1 = 2 * 11 ^ j v * cf v) →
    (∃ p ∈ S, j p ≤ 3) →
      2 ^ 605 < (∏ v ∈ S, cf v) ∧
      (u ≤ 2788 → 2 ^ 465 < (∏ v ∈ S, cf v)) ∧
      (2789 ≤ u → 2 ^ 638 < (∏ v ∈ S, cf v)) := by
  intro Q S hCard hProd hPos hShape hLow
  obtain ⟨p, hp, hjp⟩ := hLow
  have hEraseCard : (S.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hCard]
  obtain ⟨q, r, hqr, hErase⟩ := Finset.card_eq_two.mp hEraseCard
  have hqE : q ∈ S.erase p := hErase.symm ▸ Finset.mem_insert_self _ _
  have hrE : r ∈ S.erase p := hErase.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
  obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hqE
  obtain ⟨hrp, hr⟩ := Finset.mem_erase.mp hrE
  have hS : S = {p, q, r} := by rw [← Finset.insert_erase hp, hErase]
  have hpOut : p ∉ ({q,r} : Finset ℕ) := by simp [hqp.symm, hrp.symm]
  have hProduct : Q = p * q * r := by
    rw [← hProd, hS, Finset.prod_insert hpOut, Finset.prod_pair hqr, Nat.mul_assoc]
  have hCofactor : (∏ v ∈ S, cf v) = cf p * cf q * cf r := by
    rw [hS, Finset.prod_insert hpOut, Finset.prod_pair hqr, Nat.mul_assoc]
  rw [hCofactor]
  exact ⟨early_sophie_triple_exceeds_small_cofactor_cap huLo huHi huOdd sign hProduct
      (hPos p hp) (hPos q hq) (hPos r hr) (hShape p hp) (hShape q hq) (hShape r hr) hjp,
    fun hu => early_sophie_triple_exceeds_lower_cap huLo hu huOdd sign hProduct
      (hPos p hp) (hPos q hq) (hPos r hr) (hShape p hp) (hShape q hq) (hShape r hr) hjp,
    fun hu => early_sophie_triple_exceeds_upper_cap hu huHi huOdd sign hProduct
      (hPos p hp) (hPos q hq) (hPos r hr) (hShape p hp) (hShape q hq) (hShape r hr) hjp⟩

#print axioms early_two_factor_opposite_cofactor_bound
#print axioms early_three_factor_cofactor_bounds

end OMA.Erdos1052Z11NineSophieEarlyBlockBounds
