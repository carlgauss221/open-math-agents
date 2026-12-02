import Erdos1052Z11FarTwoParentRowsZero
import Erdos1052Z11FarTwoParentRowsUpper
import Erdos1052Z11FarTenthSuccessorShape
import Erdos1052Z11FarTenthShapeWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoParentShortBlock

open scoped BigOperators
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList farTenthShapeTree far_tenth_shape_tree_valid)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt)
open OMA.Erdos1052Z11CompositeElevenShortBlocks (compositeElevenShortBlockIndices)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlySmallDivisors)
open OMA.Erdos1052Z11ElevenGcdResidueCheck (even_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11FarTwoParentRowCheck
  (farTwoParentFirstCandidates farTwoParentCheckRows farTwoParentCheckRow treeAllWithin tree_all_within_iff)
open OMA.Erdos1052Z11FarTwoParentRowsZero (far_two_parent_rows_zero)
open OMA.Erdos1052Z11FarTwoParentRowsUpper (far_two_parent_rows_two far_two_parent_rows_four)
open private scale successorCap from Erdos1052Z11FarTwoParentRowCheck
open private checkCandidate shortBlockIndexProduct short_block_index_product_odd short_block_index_data
  from Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
open private coprime_core_only_wheel from Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 9500000

private theorem far_nine_members_checked : farNinePrimeList.all farTenthShapeTree.contains = true := by
  decide +kernel

/-- The first-nine catalog is included in the successor-shape catalog. -/
theorem far_nine_mem_tenth_shape {p : ℕ} (hp : p ∈ farNinePrimeList) : p ∈ farTenthShapeList :=
  CoreTree.mem_of_contains (List.all_eq_true.mp far_nine_members_checked p hp)

/-- A prime formed from a pair of earlier exteriors and an admissible eleven
coefficient cannot divide any of the short eleven blocks. -/
theorem far_two_parent_short_block_not_dvd {p a b j i : ℕ}
    (hp : p.Prime) (hpLo : 58922351164924629223 ≤ p) (hpHi : p ≤ 10 ^ 45)
    (ha : a ∈ farNinePrimeList) (hb : b ∈ farTenthShapeList) (hAB : a < b)
    (hj : j ≤ 4) (hjEven : j % 2 = 0) (hEq : p + 1 = 2 * 11 ^ j * a * b)
    (hi : i ∈ compositeElevenShortBlockIndices) : ¬ p ∣ seedAt i := by
  have hALo := far_nine_prime_list_floor ha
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
  have hAll : farTwoParentCheckRows j (farTwoParentFirstCandidates j) = true := by
    have hjValue : j = 0 ∨ j = 2 ∨ j = 4 := by omega
    rcases hjValue with rfl | rfl | rfl
    · exact far_two_parent_rows_zero
    · exact far_two_parent_rows_two
    · exact far_two_parent_rows_four
  have hRow : farTwoParentCheckRow j a = true := List.all_eq_true.mp hAll a hFirst
  change treeAllWithin farTenthShapeTree (a + 1) (successorCap / scale j a)
    (fun b => checkCandidate (scale j a * b - 1)) = true at hRow
  have hCell := (tree_all_within_iff far_tenth_shape_tree_valid).mp hRow b hb (by omega) hUpper
  rw [show scale j a * b - 1 = p by unfold scale; omega] at hCell
  have hWheel := coprime_core_only_wheel hp
    ((by decide : (25364273089539473407 : ℕ) ≤ 58922351164924629223).trans hpLo)
  rw [checkCandidate, if_neg (fun h => h.elim hpLo.not_gt hpHi.not_gt), if_pos hWheel] at hCell
  obtain ⟨hiOdd,hiExact⟩ := short_block_index_data i hi
  have hRaw := even_seed_not_dvd_of_gcd_residue_check hp (by decide : 0 < (11 : ℕ))
    ((by decide : (11 : ℕ) ^ 2 + 1 < 58922351164924629223).trans_le hpLo)
    short_block_index_product_odd hiOdd (Finset.dvd_prod_of_mem (fun i : ℕ => i) hi) hCell
  intro hDvd
  exact hRaw (dvd_of_mul_left_dvd (Nat.mul_dvd_of_dvd_div hiExact hDvd))

#print axioms far_nine_mem_tenth_shape
#print axioms far_two_parent_short_block_not_dvd

end OMA.Erdos1052Z11FarTwoParentShortBlock
