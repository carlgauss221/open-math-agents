import Erdos1052Z11NineSophieSingleLeafCompositesPage01
import Erdos1052Z11NineSophieSingleLeafCompositesPage02
import Erdos1052Z11NineSophieSingleLeafCompositesPage03
import Erdos1052Z11NineSophieSingleLeafCompositesPage04
import Erdos1052Z11NineSophieSingleLeafCompositesPage05
import Erdos1052Z11NineSophieSingleLeafCompositesPage06
import Erdos1052Z11NineSophieSingleLeafCompositesPage07
import Erdos1052Z11NineSophieSingleLeafCompositesPage08
import Erdos1052Z11NineSophieSingleLeafCompositesPage09
import Erdos1052Z11NineSophieSingleLeafCompositesPage10

namespace OMA.Erdos1052Z11NineSophieSingleLeafComposites

set_option Elab.async false

private def primeIndices : List ℕ :=
  nineSophieSingleLeafPrimesPage01 ++
  nineSophieSingleLeafPrimesPage02 ++
  nineSophieSingleLeafPrimesPage03 ++
  nineSophieSingleLeafPrimesPage04 ++
  nineSophieSingleLeafPrimesPage05 ++
  nineSophieSingleLeafPrimesPage06 ++
  nineSophieSingleLeafPrimesPage07 ++
  nineSophieSingleLeafPrimesPage08 ++
  nineSophieSingleLeafPrimesPage09 ++
  nineSophieSingleLeafPrimesPage10

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def survivesTrialDivision (u : ℕ) : Bool :=
  trialDivisors.all (fun d => decide (u % d ≠ 0))

private theorem survives_trial_division_of_prime {u : ℕ}
    (hu : u.Prime) (hLo : 4157 ≤ u) : survivesTrialDivision u = true := by
  unfold survivesTrialDivision
  apply List.all_eq_true.mpr
  intro d hd
  have hAll : trialDivisors.all (fun d => decide (2 ≤ d ∧ d ≤ 71)) = true := by decide +kernel
  have hBound := of_decide_eq_true (List.all_eq_true.mp hAll d hd)
  apply decide_eq_true
  intro hMod
  rcases (Nat.dvd_prime hu).mp (Nat.dvd_of_mod_eq_zero hMod) with hOne | huEq <;> omega

private theorem prime_indices_page_01 :
    (List.range' 4157 102).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage01 := by
  decide +kernel

private theorem prime_indices_page_02 :
    (List.range' 4259 104).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage02 := by
  decide +kernel

private theorem prime_indices_page_03 :
    (List.range' 4363 118).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage03 := by
  decide +kernel

private theorem prime_indices_page_04 :
    (List.range' 4481 102).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage04 := by
  decide +kernel

private theorem prime_indices_page_05 :
    (List.range' 4583 90).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage05 := by
  decide +kernel

private theorem prime_indices_page_06 :
    (List.range' 4673 116).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage06 := by
  decide +kernel

private theorem prime_indices_page_07 :
    (List.range' 4789 120).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage07 := by
  decide +kernel

private theorem prime_indices_page_08 :
    (List.range' 4909 84).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage08 := by
  decide +kernel

private theorem prime_indices_page_09 :
    (List.range' 4993 94).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage09 := by
  decide +kernel

private theorem prime_indices_page_10 :
    (List.range' 5087 49).filter survivesTrialDivision =
      nineSophieSingleLeafPrimesPage10 := by
  decide +kernel

private theorem prime_index_range_partition :
    List.range' 4157 979 =
      List.range' 4157 102 ++
      List.range' 4259 104 ++
      List.range' 4363 118 ++
      List.range' 4481 102 ++
      List.range' 4583 90 ++
      List.range' 4673 116 ++
      List.range' 4789 120 ++
      List.range' 4909 84 ++
      List.range' 4993 94 ++
      List.range' 5087 49 := by
  decide +kernel

private theorem prime_indices_eq :
    (List.range' 4157 979).filter survivesTrialDivision = primeIndices := by
  rw [prime_index_range_partition]
  simp only [primeIndices, List.filter_append,
    prime_indices_page_01, prime_indices_page_02, prime_indices_page_03,
    prime_indices_page_04, prime_indices_page_05, prime_indices_page_06,
    prime_indices_page_07, prime_indices_page_08, prime_indices_page_09, prime_indices_page_10]

private theorem prime_indices_checked :
    primeIndices.all nineSophieSingleLeafRowCheck = true := by
  simp only [primeIndices, List.all_append,
    nine_sophie_single_leaf_page_01_checked, nine_sophie_single_leaf_page_02_checked,
    nine_sophie_single_leaf_page_03_checked, nine_sophie_single_leaf_page_04_checked,
    nine_sophie_single_leaf_page_05_checked, nine_sophie_single_leaf_page_06_checked,
    nine_sophie_single_leaf_page_07_checked, nine_sophie_single_leaf_page_08_checked,
    nine_sophie_single_leaf_page_09_checked, nine_sophie_single_leaf_page_10_checked, Bool.and_self]

/-- Both normalized Sophie Germain factors have base-three Fermat witnesses
throughout the prime half-index window from 4157 to 5135. -/
theorem nine_sophie_single_leaf_composites {u : ℕ} (hu : u.Prime)
    (hLo : 4157 ≤ u) (hHi : u ≤ 5135) :
    nineSophiePlusBlock u * nineSophieMinusBlock u = (2 ^ (2 * u) + 1) / 5 ∧
      10 ^ 361 < nineSophiePlusBlock u ∧ 10 ^ 361 < nineSophieMinusBlock u ∧
      ¬ (nineSophiePlusBlock u).Prime ∧ ¬ (nineSophieMinusBlock u).Prime := by
  have hMember : u ∈ (List.range' 4157 979).filter survivesTrialDivision := by
    refine List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨u - 4157, ?_, ?_⟩, survives_trial_division_of_prime hu hLo⟩ <;> omega
  rw [prime_indices_eq] at hMember
  exact nine_sophie_single_leaf_composites_of_check
    (List.all_eq_true.mp prime_indices_checked u hMember)

theorem nine_sophie_single_leaf_block_not_prime {u : ℕ} (sign : Bool) (hu : u.Prime)
    (hLo : 4157 ≤ u) (hHi : u ≤ 5135) :
    ¬ (if sign then nineSophiePlusBlock u else nineSophieMinusBlock u).Prime := by
  obtain ⟨_, _, _, hPlus, hMinus⟩ := nine_sophie_single_leaf_composites hu hLo hHi
  cases sign
  · exact hMinus
  · exact hPlus

#print axioms nine_sophie_single_leaf_composites
#print axioms nine_sophie_single_leaf_block_not_prime

end OMA.Erdos1052Z11NineSophieSingleLeafComposites
