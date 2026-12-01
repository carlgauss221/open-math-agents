import Erdos1052Z11FarThreeNonseedHighShapeData
import Erdos1052Z11FarThreeNonseedElevenCatalog
import Erdos1052Z11FarShortCappedPowers
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeCheck

open OMA.Erdos1052Z11FarShortCappedPowers
  (scaled_pow_mem_cappedPowerMultiples)
open OMA.Erdos1052Z11FarThreeNonseedElevenCatalog (farThreeNonseedElevenHalves)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private highElevenIndexProduct highElevenSquarePower highElevenSeedCheck
  highElevenCandidateCheck from Erdos1052Z11FarThreeNonseedHighShapeData

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

/-- The light evaluator uses the same indices as the verified project catalog. -/
theorem high_eleven_half_indices_eq : highElevenHalfIndices = farThreeNonseedElevenHalves := by
  decide +kernel

private theorem high_eleven_index_product_eq :
    highElevenHalfIndices.prod = highElevenIndexProduct := by
  decide +kernel

private theorem high_eleven_index_bounds {t : ℕ} (ht : t ∈ farThreeNonseedElevenHalves) :
    4129 ≤ t ∧ t ≤ 9439 := by
  rw [farThreeNonseedElevenHalves] at ht
  exact of_decide_eq_true (List.mem_filter.mp ht).2

private theorem high_eleven_square_power_eq (m a fuel d : ℕ) :
    highElevenSquarePower m a fuel d = squarePower m a fuel d := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih => simp only [highElevenSquarePower, squarePower, ih]

private theorem high_eleven_seed_not_dvd {q t : ℕ}
    (hCheck : highElevenSeedCheck q t = true) (ht : t ≤ 9439) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hBits : 2 * t < 2 ^ 15 := by omega
  have hEq : (1 + highElevenSquarePower q 11 15 (2 * t)) % q = (1 + 11 ^ (2 * t)) % q := by
    rw [high_eleven_square_power_eq]
    exact Nat.ModEq.add_left 1 (squarePower_modEq q 11 15 (2 * t) hBits)
  intro hDiv
  exact (of_decide_eq_true hCheck) (hEq.trans (Nat.dvd_iff_mod_eq_zero.mp hDiv))

private theorem high_eleven_single_index {g t : ℕ}
    (hg : g ∣ highElevenIndexProduct) (htg : t ∣ g)
    (htLo : 4129 ≤ t) (hgHi : g ≤ 9439) : g = t := by
  obtain ⟨k, hk⟩ := htg
  have hkPos : k ≠ 0 := by
    intro hZero
    have hgZero : g = 0 := by rw [hk, hZero, Nat.mul_zero]
    exact (by decide +kernel : ¬ (0 : ℕ) ∣ highElevenIndexProduct) (hgZero ▸ hg)
  have hkHi : k < 3 := by
    by_contra! hkLarge
    have hLower : 4129 * 3 ≤ t * k := Nat.mul_le_mul htLo hkLarge
    omega
  have hkTwo : k ≠ 2 := by
    intro hTwo
    have hEven : 2 ∣ g := ⟨t, by simpa only [hTwo, Nat.mul_comm] using hk⟩
    exact (by decide +kernel : ¬ (2 : ℕ) ∣ highElevenIndexProduct) (hEven.trans hg)
  have hkOne : k = 1 := by omega
  rw [hk, hkOne, Nat.mul_one]

private theorem high_eleven_candidate_not_dvd {q t : ℕ}
    (hCheck : highElevenCandidateCheck q = true) (ht : t ∈ farThreeNonseedElevenHalves)
    (hLo : 58922351164924629223 ≤ q) (hOrder : 4 * t ∣ q - 1) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hFour : 4 ∣ q - 1 := (dvd_mul_right 4 t).trans hOrder
  have hDiv : t ∣ (q - 1) / 4 := by
    obtain ⟨k, hk⟩ := hOrder
    refine ⟨k, ?_⟩
    rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < (4 : ℕ))]
  have htData : t ∈ highElevenHalfIndices := high_eleven_half_indices_eq.symm ▸ ht
  have hProduct : t ∣ highElevenIndexProduct := by
    rw [← high_eleven_index_product_eq]
    exact List.dvd_prod htData
  let g := ((q - 1) / 4).gcd highElevenIndexProduct
  have htg : t ∣ g := Nat.dvd_gcd hDiv hProduct
  obtain ⟨htLo, htHi⟩ := high_eleven_index_bounds ht
  have hgOne : g ≠ 1 := by
    intro hOne
    have hLe := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) (hOne ▸ htg)
    omega
  rw [highElevenCandidateCheck, if_pos ⟨hLo, Nat.dvd_iff_mod_eq_zero.mp hFour⟩] at hCheck
  change (if g = 1 then true else if g ≤ 9439 then highElevenSeedCheck q g
    else highElevenHalfIndices.all fun u => if g % u = 0 then highElevenSeedCheck q u else true) = true at hCheck
  rw [if_neg hgOne] at hCheck
  by_cases hgHi : g ≤ 9439
  · have heq : g = t := high_eleven_single_index (Nat.gcd_dvd_right _ _) htg htLo hgHi
    rw [if_pos hgHi, heq] at hCheck
    exact high_eleven_seed_not_dvd hCheck htHi
  · rw [if_neg hgHi] at hCheck
    have hSeed := List.all_eq_true.mp hCheck t htData
    rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp htg)] at hSeed
    exact high_eleven_seed_not_dvd hSeed htHi

/-- A checked multiplier excludes the eleven seed divisor whenever the order condition holds. -/
theorem high_eleven_shape_not_dvd_of_multiplier_check {q j M t maxPower : ℕ}
    (hCheck : highElevenMultiplierCheck maxPower M = true)
    (ht : t ∈ farThreeNonseedElevenHalves) (hj : j ≤ 32) (hjMax : j ≤ maxPower)
    (hLo : 58922351164924629223 ≤ q) (hHi : q ≤ 10 ^ 34)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hPower : 11 ^ j * (2 * M) = q + 1 := by
    rw [hShape, ← Nat.mul_assoc, Nat.mul_comm (11 ^ j) 2]
  have hBound : 11 ^ j * (2 * M) ≤ 10 ^ 34 + 1 := by
    rw [hPower]
    exact Nat.add_le_add_right hHi 1
  have hjFuel : j < min (maxPower + 1) 33 := by omega
  have hMem := scaled_pow_mem_cappedPowerMultiples (by decide : (1 : ℕ) ≤ 11) hjFuel hBound
  have hCandidate := List.all_eq_true.mp hCheck _ hMem
  rw [hPower, Nat.add_sub_cancel] at hCandidate
  exact high_eleven_candidate_not_dvd hCandidate ht hLo hOrder

#print axioms high_eleven_half_indices_eq
#print axioms high_eleven_candidate_not_dvd
#print axioms high_eleven_shape_not_dvd_of_multiplier_check

end OMA.Erdos1052Z11FarThreeNonseedHighShapeCheck
