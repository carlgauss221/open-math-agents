import Erdos1052Z11FarLowerBinaryShapeData
import Erdos1052Z11FarLowerBinaryCatalog
import Erdos1052Z11FarShortCappedPowers
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace OMA.Erdos1052Z11FarLowerBinaryShapeChecks

open OMA.Erdos1052Z11FarShortCappedPowers
  (scaled_pow_mem_cappedPowerMultiples)
open OMA.Erdos1052Z11FarLowerBinaryCatalog (farLowerBinaryHalfIndices)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private lowerBinaryIndexProduct lowerBinarySquarePower lowerBinarySeedCheck
  lowerBinaryCandidateCheck from Erdos1052Z11FarLowerBinaryShapeData

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

/-- The light evaluator uses the same indices as the verified project catalog. -/
theorem lower_binary_shape_indices_eq : lowerBinaryShapeIndices = farLowerBinaryHalfIndices := by
  decide +kernel

private theorem lower_binary_index_product_eq :
    lowerBinaryShapeIndices.prod = lowerBinaryIndexProduct := by
  decide +kernel

private theorem lower_binary_index_bounds {t : ℕ} (ht : t ∈ farLowerBinaryHalfIndices) :
    2657 ≤ t ∧ t ≤ 13259 := by
  have hAll : lowerBinaryShapeIndices.all (fun s => decide (2657 ≤ s ∧ s ≤ 13259)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hAll t (lower_binary_shape_indices_eq.symm ▸ ht))

private theorem lower_binary_square_power_eq (m a fuel d : ℕ) :
    lowerBinarySquarePower m a fuel d = squarePower m a fuel d := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih => simp only [lowerBinarySquarePower, squarePower, ih]

private theorem lower_binary_seed_not_dvd {q t : ℕ}
    (hCheck : lowerBinarySeedCheck q t = true) (ht : t ≤ 13259) :
    ¬ q ∣ 2 ^ (2 * t) + 1 := by
  have hBits : 2 * t < 2 ^ 15 := by omega
  have hEq : (lowerBinarySquarePower q 2 15 (2 * t) + 1) % q = (2 ^ (2 * t) + 1) % q := by
    rw [lower_binary_square_power_eq]
    exact Nat.ModEq.add_right 1 (squarePower_modEq q 2 15 (2 * t) hBits)
  intro hDiv
  exact (of_decide_eq_true hCheck) (hEq.trans (Nat.dvd_iff_mod_eq_zero.mp hDiv))

private theorem lower_binary_single_index {g t : ℕ}
    (hg : g ∣ lowerBinaryIndexProduct) (htg : t ∣ g)
    (htLo : 2657 ≤ t) (hgHi : g ≤ 13259) : g = t := by
  obtain ⟨k, hk⟩ := htg
  have hkHi : k < 5 := by
    by_contra! hkLarge
    have hLower : 2657 * 5 ≤ t * k := Nat.mul_le_mul htLo hkLarge
    omega
  have hkTwo : k % 2 ≠ 0 := by
    intro hEven
    have hDvd : 2 ∣ g := by
      rw [hk]
      exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hEven) _
    exact (by decide +kernel : ¬ (2 : ℕ) ∣ lowerBinaryIndexProduct) (hDvd.trans hg)
  have hkThree : k % 3 ≠ 0 := by
    intro hMultiple
    have hDvd : 3 ∣ g := by
      rw [hk]
      exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hMultiple) _
    exact (by decide +kernel : ¬ (3 : ℕ) ∣ lowerBinaryIndexProduct) (hDvd.trans hg)
  have hkOne : k = 1 := by omega
  rw [hk, hkOne, Nat.mul_one]

private theorem lower_binary_candidate_not_dvd {q t : ℕ}
    (hCheck : lowerBinaryCandidateCheck q = true) (ht : t ∈ farLowerBinaryHalfIndices)
    (hLo : 58922351164924629223 ≤ q) (hOrder : 4 * t ∣ q - 1) :
    ¬ q ∣ 2 ^ (2 * t) + 1 := by
  have hFour : 4 ∣ q - 1 := (dvd_mul_right 4 t).trans hOrder
  have hDiv : t ∣ (q - 1) / 4 := by
    obtain ⟨k, hk⟩ := hOrder
    refine ⟨k, ?_⟩
    rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < (4 : ℕ))]
  have htData : t ∈ lowerBinaryShapeIndices := lower_binary_shape_indices_eq.symm ▸ ht
  have hProduct : t ∣ lowerBinaryIndexProduct := by
    rw [← lower_binary_index_product_eq]
    exact List.dvd_prod htData
  let g := ((q - 1) / 4).gcd lowerBinaryIndexProduct
  have htg : t ∣ g := Nat.dvd_gcd hDiv hProduct
  obtain ⟨htLo, htHi⟩ := lower_binary_index_bounds ht
  have hgOne : g ≠ 1 := by
    intro hOne
    have hLe := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) (hOne ▸ htg)
    omega
  rw [lowerBinaryCandidateCheck, if_pos ⟨hLo, Nat.dvd_iff_mod_eq_zero.mp hFour⟩] at hCheck
  change (if g = 1 then true else if g ≤ 13259 then lowerBinarySeedCheck q g
    else lowerBinaryShapeIndices.all fun u => if g % u = 0 then lowerBinarySeedCheck q u else true) = true at hCheck
  rw [if_neg hgOne] at hCheck
  by_cases hgHi : g ≤ 13259
  · have heq : g = t := lower_binary_single_index (Nat.gcd_dvd_right _ _) htg htLo hgHi
    rw [if_pos hgHi, heq] at hCheck
    exact lower_binary_seed_not_dvd hCheck htHi
  · rw [if_neg hgHi] at hCheck
    have hSeed := List.all_eq_true.mp hCheck t htData
    rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp htg)] at hSeed
    exact lower_binary_seed_not_dvd hSeed htHi

/-- A checked multiplier excludes the binary seed divisor whenever the order condition holds. -/
theorem lower_binary_shape_not_dvd_of_multiplier_check {q j M t maxPower : ℕ}
    (hCheck : lowerBinaryMultiplierCheck maxPower M = true)
    (ht : t ∈ farLowerBinaryHalfIndices) (hj : j ≤ 32) (hjMax : j ≤ maxPower)
    (hLo : 58922351164924629223 ≤ q) (hHi : q ≤ 10 ^ 34)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M) :
    ¬ q ∣ 2 ^ (2 * t) + 1 := by
  have hPower : 11 ^ j * (2 * M) = q + 1 := by
    rw [hShape, ← Nat.mul_assoc, Nat.mul_comm (11 ^ j) 2]
  have hBound : 11 ^ j * (2 * M) ≤ 10 ^ 34 + 1 := by
    rw [hPower]
    exact Nat.add_le_add_right hHi 1
  have hjFuel : j < min (maxPower + 1) 33 := by omega
  have hMem := scaled_pow_mem_cappedPowerMultiples (by decide : (1 : ℕ) ≤ 11) hjFuel hBound
  have hCandidate := List.all_eq_true.mp hCheck _ hMem
  rw [hPower, Nat.add_sub_cancel] at hCandidate
  exact lower_binary_candidate_not_dvd hCandidate ht hLo hOrder

#print axioms lower_binary_shape_indices_eq
#print axioms lower_binary_candidate_not_dvd
#print axioms lower_binary_shape_not_dvd_of_multiplier_check

end OMA.Erdos1052Z11FarLowerBinaryShapeChecks
