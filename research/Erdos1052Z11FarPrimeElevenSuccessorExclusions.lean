import Erdos1052Z11FarPrimeElevenCoreOnlyRows
import Erdos1052Z11FarPrimeElevenNoCoreRows
import Erdos1052Z11FarPrimeElevenOneCoreRows
import Erdos1052Z11FarPrimeElevenTwoCoreRows
import Erdos1052Z11FarPrimeElevenTwoParentRows
import Erdos1052Z11FarOneParentShortBlock
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarPrimeElevenSuccessorExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarTwoParentRowCheck (farTwoParentFirstCandidates)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck
  (farPrimeElevenSuccessorCheck far_prime_eleven_successor_check_sound farPrimeElevenCoreOnlyRow
    farPrimeElevenOneParentRow farPrimeElevenTwoParentRow)
open OMA.Erdos1052Z11FarPrimeElevenCoreOnlyRows (far_prime_eleven_core_only_rows)
open OMA.Erdos1052Z11FarPrimeElevenNoCoreRows (far_prime_eleven_rows_no_core)
open OMA.Erdos1052Z11FarPrimeElevenOneCoreRows (far_prime_eleven_rows_one_core)
open OMA.Erdos1052Z11FarPrimeElevenTwoCoreRows (far_prime_eleven_rows_two_core)
open OMA.Erdos1052Z11FarPrimeElevenTwoParentRows (far_prime_eleven_rows_two_parent)
open private free free_lower from Erdos1052Z11Core45FarSieveData
open private core_product_mem from Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
open private core_multiplier_mem from Erdos1052Z11FarOneParentShortBlock
open private scale successorCap from Erdos1052Z11FarPrimeElevenSuccessorCheck

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10500000

/-- A successor using only core factors cannot supply the eleven seed. -/
theorem far_prime_eleven_core_only_avoids {b q t j : ℕ} {R : Finset ℕ}
    (hb : b ∈ partners) (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q) (hqHi : q ≤ 10 ^ 45)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) (hj : j ≤ 42) (hjEven : j % 2 = 0)
    (hR : R ⊆ free b) (hShape : q + 1 = 2 * 11 ^ j * ∏ d ∈ R, d) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hScale : 2 ≤ (2 : ℕ) * 11 ^ j :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
  have hCap : (2 : ℕ) * (∏ d ∈ R,d) ≤ 10 ^ 45 + 1 :=
    ((Nat.mul_le_mul_right _ hScale).trans_eq hShape.symm).trans (by omega)
  have hMem := core_product_mem hb hR hCap
  have hCheck := List.all_eq_true.mp (far_prime_eleven_core_only_rows hb hj hjEven) _ hMem
  change farPrimeElevenSuccessorCheck (2 * 11 ^ j * (∏ d ∈ R, d) - 1) = true at hCheck
  rw [← hShape,Nat.add_sub_cancel] at hCheck
  exact far_prime_eleven_successor_check_sound hq hqLo hqHi ht hCheck

/-- A successor with exactly one earlier exterior cannot supply the eleven seed. -/
theorem far_prime_eleven_one_parent_avoids {b q t j a : ℕ} {R : Finset ℕ}
    (hb : b ∈ partners) (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q) (hqHi : q ≤ 10 ^ 45)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) (hjEven : j % 2 = 0)
    (ha : a ∈ farTenthPrimeCandidates) (haLo : 58922351164924629223 ≤ a)
    (hR : R ⊆ free b) (hCard : R.card ≤ 2) (hj : j ≤ 22)
    (hjOne : 0 < R.card → j ≤ 14) (hjTwo : R.card = 2 → j ≤ 6)
    (hShape : q + 1 = 2 * 11 ^ j * a * ∏ d ∈ R, d) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  let M := ∏ d ∈ R, d
  have hVal : scale j M * a = q + 1 := by rw [hShape]; dsimp only [scale,M]; ac_rfl
  have hCap : scale j M * a ≤ successorCap := by rw [hVal]; exact Nat.add_le_add_right hqHi 1
  have hScalePos : 0 < scale j M := by
    unfold scale
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (Finset.prod_pos fun d hd => (by decide : 0 < 907039141).trans_le (free_lower b hb d (hR hd)))
  have hCoeff : 2 ≤ (2 : ℕ) * 11 ^ j :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
  have hCapBase : 2 * M ≤ 10 ^ 45 + 1 :=
    ((Nat.mul_le_mul_right M hCoeff).trans
      (Nat.le_mul_of_pos_right (scale j M) (by omega : 0 < a))).trans hCap
  have hCore := core_multiplier_mem hb hR hCapBase
  have hM : M ∈ farOneParentMultiplierRows R.card j := List.mem_filter.mpr
    ⟨hCore,decide_eq_true ((Nat.mul_le_mul_left (scale j M) haLo).trans hCap)⟩
  have hRows : (farOneParentMultiplierRows R.card j).all (farPrimeElevenOneParentRow j) = true := by
    have hSizes : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
    rcases hSizes with h0 | h1 | h2
    · rw [h0]; exact far_prime_eleven_rows_no_core hj hjEven
    · rw [h1]; exact far_prime_eleven_rows_one_core (hjOne (by omega)) hjEven
    · rw [h2]; exact far_prime_eleven_rows_two_core (hjTwo h2) hjEven
  have hRow := List.all_eq_true.mp hRows M hM
  change farTenthPrimeCandidates.all (fun a =>
    if a ≤ successorCap / scale j M then farPrimeElevenSuccessorCheck (scale j M * a - 1) else true) = true at hRow
  have hCut : a ≤ successorCap / scale j M :=
    (Nat.le_div_iff_mul_le hScalePos).mpr (by simpa only [Nat.mul_comm a] using hCap)
  have hCheck := List.all_eq_true.mp hRow a ha
  rw [if_pos hCut,hVal,Nat.add_sub_cancel] at hCheck
  exact far_prime_eleven_successor_check_sound hq hqLo hqHi ht hCheck

/-- A successor with two earlier exteriors cannot supply the eleven seed. -/
theorem far_prime_eleven_two_parents_avoids {q t j a b : ℕ}
    (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q) (hqHi : q ≤ 10 ^ 45)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) (hj : j ≤ 4) (hjEven : j % 2 = 0)
    (ha : a ∈ farNinePrimeList) (hb : b ∈ farTenthPrimeCandidates) (hAB : a < b)
    (hShape : q + 1 = 2 * 11 ^ j * a * b) : ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have haLo := far_nine_prime_list_floor ha
  have hCap : scale j a * b ≤ successorCap := by
    change 2 * 11 ^ j * a * b ≤ 10 ^ 45 + 1
    omega
  have hFirst : a ∈ farTwoParentFirstCandidates j := List.mem_filter.mpr
    ⟨ha,decide_eq_true ((Nat.mul_le_mul_left (scale j a) hAB.le).trans hCap)⟩
  have hScalePos : 0 < scale j a := by
    unfold scale
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega)
  have hUpper : b ≤ successorCap / scale j a :=
    (Nat.le_div_iff_mul_le hScalePos).mpr (by simpa only [Nat.mul_comm b] using hCap)
  have hRow := List.all_eq_true.mp (far_prime_eleven_rows_two_parent hj hjEven) a hFirst
  change farTenthPrimeCandidates.all (fun b => if a < b ∧ b ≤ successorCap / scale j a then
    farPrimeElevenSuccessorCheck (scale j a * b - 1) else true) = true at hRow
  have hCheck := List.all_eq_true.mp hRow b hb
  rw [if_pos (And.intro hAB hUpper),show scale j a * b - 1 = q by unfold scale; omega] at hCheck
  exact far_prime_eleven_successor_check_sound hq hqLo hqHi ht hCheck

#print axioms far_prime_eleven_core_only_avoids
#print axioms far_prime_eleven_one_parent_avoids
#print axioms far_prime_eleven_two_parents_avoids

end OMA.Erdos1052Z11FarPrimeElevenSuccessorExclusions
