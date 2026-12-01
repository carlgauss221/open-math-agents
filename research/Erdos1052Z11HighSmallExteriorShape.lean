import Erdos1052Z11HighSmallExteriorShapeData
import Erdos1052Z11BoundedOddSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11HighSmallExteriorShape

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11BoundedOddSuccessorShapes (core45_odd_successor_shapes_of_lt_free_cube)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

private theorem high_small_core_multiplier_mem {A : ℕ} (hA : A ∈ farTwoFreeMultiplierList)
    (hSize : A < (907039141 : ℕ) ^ 2) : A ∈ highSmallCoreMultipliers := by
  have hChecked : (farTwoFreeMultiplierList.all fun x =>
      decide (x < (907039141 : ℕ) ^ 2 → x ∈ highSmallCoreMultipliers)) = true := by
    decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hChecked A hA)) hSize

/-- A small exterior of binary successor weight at least 90 has at most
one unused core factor besides its power of eleven. -/
theorem core45_small_exterior_weight_ninety_shape {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun r => r ≤ 10 ^ 45)
    let a := padicValNat 2 (p + 1)
    p ∈ S → 90 ≤ a → a ≤ 149 ∧
      ∃ j A : ℕ, j ≤ 17 ∧ A ∈ highSmallCoreMultipliers ∧ p + 1 = 2 ^ a * 11 ^ j * A := by
  intro P T S a hp ha
  obtain ⟨hpT, hpSize⟩ := Finset.mem_filter.mp hp
  have hSuccCap : p + 1 ≤ (10 : ℕ) ^ 45 + 1 := Nat.succ_le_succ hpSize
  have hTwoPow : (2 : ℕ) ^ a ∣ p + 1 := pow_padicValNat_dvd
  have hTwoCap : (2 : ℕ) ^ a ≤ 10 ^ 45 + 1 :=
    (Nat.le_of_dvd (Nat.succ_pos p) hTwoPow).trans hSuccCap
  have haHi : a ≤ 149 := by
    by_contra! haLarge
    have hLo : (2 : ℕ) ^ 150 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide +kernel : (10 : ℕ) ^ 45 + 1 < 2 ^ 150).not_ge (hLo.trans hTwoCap)
  obtain ⟨q, hPow⟩ := hTwoPow
  have hQPos : 0 < q := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero p (by simpa only [hZero, mul_zero] using hPow)
  have hQSquare : q < (907039141 : ℕ) ^ 2 := by
    by_contra! hLarge
    have hLo : (2 : ℕ) ^ 90 * 907039141 ^ 2 ≤ 2 ^ a * q :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) hLarge
    rw [← hPow] at hLo
    exact (by decide +kernel : (10 : ℕ) ^ 45 + 1 < 2 ^ 90 * 907039141 ^ 2).not_ge (hLo.trans hSuccCap)
  have hQCube : q < (907039141 : ℕ) ^ 3 := hQSquare.trans (by decide +kernel)
  rcases core45_odd_successor_shapes_of_lt_free_cube h hS hm4 he4 hb hCore hpT hPow hQCube with
    ⟨j, A, hA, hQEq⟩ | ⟨j, d, hdT, _, hQEq⟩
  · have hAPos : 0 < A := Nat.pos_of_ne_zero fun hZero =>
      hQPos.ne' (by simp only [hQEq, hZero, mul_zero])
    have hASize : A < (907039141 : ℕ) ^ 2 := by
      have hALe : A ≤ q := by
        rw [hQEq]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      exact hALe.trans_lt hQSquare
    have hj : j ≤ 17 := by
      by_contra! hjLarge
      have hElevenLe : (11 : ℕ) ^ j ≤ q := by
        rw [hQEq]
        exact Nat.le_mul_of_pos_right _ hAPos
      have hLower : (11 : ℕ) ^ 18 ≤ q :=
        (Nat.pow_le_pow_right (by decide) (show 18 ≤ j by omega)).trans hElevenLe
      exact hQSquare.not_ge ((by decide +kernel : (907039141 : ℕ) ^ 2 ≤ 11 ^ 18).trans hLower)
    exact ⟨haHi, j, A, hj, high_small_core_multiplier_mem hA hASize,
      by simpa only [hQEq, Nat.mul_assoc] using hPow⟩
  · obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
    obtain ⟨hdP, hdC⟩ := Finset.mem_sdiff.mp hdT
    have hdLo := (floor_and_cases_of_balance hP E hm4 he4 hb hCP d hdP hdC).1
    have hdLe : d ≤ q := by
      rw [hQEq]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hQLt := hQSquare.trans (by decide +kernel : (907039141 : ℕ) ^ 2 < 25364273089539473407)
    exact (hQLt.not_ge (hdLo.trans hdLe)).elim

#print axioms core45_small_exterior_weight_ninety_shape

end OMA.Erdos1052Z11HighSmallExteriorShape
