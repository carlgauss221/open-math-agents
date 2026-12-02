import Erdos1052Z11FarPrimeElevenSuccessorCheck
import Erdos1052Z11FarOneParentShortBlock
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLastSmallSeedRowCoverage

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarOneParentRowCheck (farOneParentMultiplierRows)
open OMA.Erdos1052Z11FarTwoParentRowCheck (farTwoParentFirstCandidates)
open private free free_lower from Erdos1052Z11Core45FarSieveData
open private coreProducts core_product_mem from Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
open private core_multiplier_mem from Erdos1052Z11FarOneParentShortBlock
open private scale successorCap from Erdos1052Z11FarPrimeElevenSuccessorCheck

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10500000

def farCoreOnlySeedRow (check : ℕ → Bool) (b j : ℕ) : Bool :=
  (coreProducts b).all fun m => check (2 * 11 ^ j * m - 1)

def farOneParentSeedRow (check : ℕ → Bool) (j m : ℕ) : Bool :=
  let factor := scale j m
  let cutoff := successorCap / factor
  farTenthPrimeCandidates.all fun a =>
    if a ≤ cutoff then check (factor * a - 1) else true

def farTwoParentSeedRow (check : ℕ → Bool) (j a : ℕ) : Bool :=
  let factor := scale j a
  let cutoff := successorCap / factor
  farTenthPrimeCandidates.all fun b =>
    if a < b ∧ b ≤ cutoff then check (factor * b - 1) else true

/-- Apply the core-only row to the successor of an exterior. -/
theorem far_core_only_seed_check {check : ℕ → Bool} {b q j : ℕ} {R : Finset ℕ}
    (hRow : farCoreOnlySeedRow check b j = true)
    (hb : b ∈ partners) (hqHi : q ≤ 10 ^ 45)
    (hR : R ⊆ free b) (hShape : q + 1 = 2 * 11 ^ j * ∏ d ∈ R, d) :
    check q = true := by
  have hScale : 2 ≤ (2 : ℕ) * 11 ^ j :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
  have hCap : (2 : ℕ) * (∏ d ∈ R,d) ≤ 10 ^ 45 + 1 :=
    ((Nat.mul_le_mul_right _ hScale).trans_eq hShape.symm).trans (by omega)
  have hMem := core_product_mem hb hR hCap
  have hCheck := List.all_eq_true.mp hRow _ hMem
  change check (2 * 11 ^ j * (∏ d ∈ R, d) - 1) = true at hCheck
  rw [← hShape,Nat.add_sub_cancel] at hCheck
  exact hCheck

/-- Apply the one-parent rows using the number of free core factors. -/
theorem far_one_parent_seed_check {check : ℕ → Bool} {b q j a : ℕ} {R : Finset ℕ}
    (hNoCore : j ≤ 22 → (farOneParentMultiplierRows 0 j).all (farOneParentSeedRow check j) = true)
    (hOneCore : j ≤ 14 → (farOneParentMultiplierRows 1 j).all (farOneParentSeedRow check j) = true)
    (hTwoCore : j ≤ 6 → (farOneParentMultiplierRows 2 j).all (farOneParentSeedRow check j) = true)
    (hb : b ∈ partners) (hqHi : q ≤ 10 ^ 45)
    (ha : a ∈ farTenthPrimeCandidates) (haLo : 58922351164924629223 ≤ a)
    (hR : R ⊆ free b) (hCard : R.card ≤ 2) (hj : j ≤ 22)
    (hjOne : 0 < R.card → j ≤ 14) (hjTwo : R.card = 2 → j ≤ 6)
    (hShape : q + 1 = 2 * 11 ^ j * a * ∏ d ∈ R, d) : check q = true := by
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
  have hRows : (farOneParentMultiplierRows R.card j).all (farOneParentSeedRow check j) = true := by
    have hSizes : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
    rcases hSizes with h0 | h1 | h2
    · rw [h0]; exact hNoCore hj
    · rw [h1]; exact hOneCore (hjOne (by omega))
    · rw [h2]; exact hTwoCore (hjTwo h2)
  have hRow := List.all_eq_true.mp hRows M hM
  change farTenthPrimeCandidates.all (fun a =>
    if a ≤ successorCap / scale j M then check (scale j M * a - 1) else true) = true at hRow
  have hCut : a ≤ successorCap / scale j M :=
    (Nat.le_div_iff_mul_le hScalePos).mpr (by simpa only [Nat.mul_comm a] using hCap)
  have hCheck := List.all_eq_true.mp hRow a ha
  rw [if_pos hCut,hVal,Nat.add_sub_cancel] at hCheck
  exact hCheck

/-- Apply the two-parent row to the increasing pair of exteriors. -/
theorem far_two_parent_seed_check {check : ℕ → Bool} {q j a b : ℕ}
    (hRows : (farTwoParentFirstCandidates j).all (farTwoParentSeedRow check j) = true)
    (hqHi : q ≤ 10 ^ 45) (ha : a ∈ farNinePrimeList) (hb : b ∈ farTenthPrimeCandidates) (hAB : a < b)
    (hShape : q + 1 = 2 * 11 ^ j * a * b) : check q = true := by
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
  have hRow := List.all_eq_true.mp hRows a hFirst
  change farTenthPrimeCandidates.all (fun b => if a < b ∧ b ≤ successorCap / scale j a then
    check (scale j a * b - 1) else true) = true at hRow
  have hCheck := List.all_eq_true.mp hRow b hb
  rw [if_pos (And.intro hAB hUpper),show scale j a * b - 1 = q by unfold scale; omega] at hCheck
  exact hCheck

#print axioms far_core_only_seed_check
#print axioms far_one_parent_seed_check
#print axioms far_two_parent_seed_check

end OMA.Erdos1052Z11FarLastSmallSeedRowCoverage
