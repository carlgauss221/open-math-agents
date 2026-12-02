import Erdos1052Z11FarOneParentNoCoreRows
import Erdos1052Z11FarOneParentOneCoreRows
import Erdos1052Z11FarOneParentTwoCoreRows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarOneParentShortBlock

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt)
open OMA.Erdos1052Z11CompositeElevenShortBlocks (compositeElevenShortBlockIndices)
open OMA.Erdos1052Z11ElevenGcdResidueCheck (even_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates)
open OMA.Erdos1052Z11FarOneParentRowCheck
  (farOneParentCoreProducts farOneParentMultiplierRows farOneParentCheckRow farOneParentCheckRows)
open OMA.Erdos1052Z11FarOneParentNoCoreRows (far_one_parent_rows_no_core)
open OMA.Erdos1052Z11FarOneParentOneCoreRows (far_one_parent_rows_one_core)
open OMA.Erdos1052Z11FarOneParentTwoCoreRows (far_one_parent_rows_two_core)
open private free freeList free_lower from Erdos1052Z11Core45FarSieveData
open private coreProductsAtSize checkCandidate short_block_index_data short_block_index_product_odd
  from Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
open private scale successorCap from Erdos1052Z11FarOneParentRowCheck
open private coprime_core_only_wheel from Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

private theorem product_at_size_mem {b : ℕ} {R : Finset ℕ} (hR : R ⊆ free b)
    (hCap : 2 * (∏ r ∈ R, r) ≤ 10 ^ 45 + 1) :
    (∏ r ∈ R, r) ∈ coreProductsAtSize b R.card := by
  have hSubset : R.val ≤ (freeList b : Multiset ℕ) := by
    apply Finset.val_le_iff_val_subset.mpr
    intro d hd
    exact Multiset.mem_coe.mpr (List.mem_toFinset.mp (hR (Finset.mem_val.mp hd)))
  have hCard : R.val ∈ Multiset.powersetCard R.card (freeList b : Multiset ℕ) :=
    Multiset.mem_powersetCard.mpr ⟨hSubset,rfl⟩
  rw [Multiset.powersetCard_coe] at hCard
  obtain ⟨ds,hds,hEq⟩ := List.mem_map.mp (Multiset.mem_coe.mp hCard)
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨ds,hds,?_⟩,decide_eq_true hCap⟩
  calc
    ds.prod = (ds : Multiset ℕ).prod := (Multiset.prod_coe ds).symm
    _ = R.val.prod := congrArg Multiset.prod hEq
    _ = ∏ r ∈ R, r := Finset.prod_val R

private theorem core_multiplier_mem {b : ℕ} {R : Finset ℕ} (hb : b ∈ partners)
    (hR : R ⊆ free b) (hCap : 2 * (∏ r ∈ R, r) ≤ 10 ^ 45 + 1) :
    (∏ r ∈ R, r) ∈ farOneParentCoreProducts R.card := by
  have hMem := product_at_size_mem hR hCap
  unfold farOneParentCoreProducts
  apply List.mem_eraseDups.mpr
  simp only [partners,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact List.mem_append_left _ hMem
  · exact List.mem_append_right _ hMem

/-- The remaining successor shapes with one earlier exterior do not supply
any of the sixteen short eleven blocks. -/
theorem far_one_parent_short_block_not_dvd {b p a j i : ℕ} {R : Finset ℕ}
    (hb : b ∈ partners) (hp : p.Prime) (hpLo : 58922351164924629223 ≤ p)
    (hpHi : p ≤ 10 ^ 45) (ha : a ∈ farTenthPrimeCandidates) (haLo : 58922351164924629223 ≤ a)
    (hR : R ⊆ free b) (hCard : R.card ≤ 2) (hjEven : j % 2 = 0)
    (hj : j ≤ 22) (hjOne : 0 < R.card → j ≤ 14) (hjTwo : R.card = 2 → j ≤ 6)
    (hEq : p + 1 = 2 * 11 ^ j * a * ∏ d ∈ R, d)
    (hi : i ∈ compositeElevenShortBlockIndices) : ¬ p ∣ seedAt i := by
  let M := ∏ d ∈ R, d
  have hVal : scale j M * a = p + 1 := by rw [hEq]; dsimp only [scale,M]; ac_rfl
  have hCap : scale j M * a ≤ successorCap := by
    rw [hVal]
    exact Nat.add_le_add_right hpHi 1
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
  have hAll : farOneParentCheckRows j (farOneParentMultiplierRows R.card j) = true := by
    have hSizes : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
    rcases hSizes with h0 | h1 | h2
    · rw [h0]
      exact far_one_parent_rows_no_core hj hjEven
    · rw [h1]
      exact far_one_parent_rows_one_core (hjOne (by omega)) hjEven
    · rw [h2]
      exact far_one_parent_rows_two_core (hjTwo h2) hjEven
  have hRow : farOneParentCheckRow j M = true := List.all_eq_true.mp hAll M hM
  change farTenthPrimeCandidates.all (fun a =>
    if a ≤ successorCap / scale j M then checkCandidate (scale j M * a - 1) else true) = true at hRow
  have hCut : a ≤ successorCap / scale j M :=
    (Nat.le_div_iff_mul_le hScalePos).mpr (by simpa only [Nat.mul_comm a] using hCap)
  have hCell := List.all_eq_true.mp hRow a ha
  rw [if_pos hCut,hVal,Nat.add_sub_cancel] at hCell
  have hWheel := coprime_core_only_wheel hp
    ((by decide : (25364273089539473407 : ℕ) ≤ 58922351164924629223).trans hpLo)
  rw [checkCandidate,if_neg (fun h => h.elim hpLo.not_gt hpHi.not_gt),if_pos hWheel] at hCell
  obtain ⟨hiOdd,hiExact⟩ := short_block_index_data i hi
  have hRaw := even_seed_not_dvd_of_gcd_residue_check hp (by decide : 0 < (11 : ℕ))
    ((by decide : (11 : ℕ) ^ 2 + 1 < 58922351164924629223).trans_le hpLo)
    short_block_index_product_odd hiOdd (Finset.dvd_prod_of_mem (fun i : ℕ => i) hi) hCell
  intro hDvd
  exact hRaw (dvd_of_mul_left_dvd (Nat.mul_dvd_of_dvd_div hiExact hDvd))

#print axioms far_one_parent_short_block_not_dvd

end OMA.Erdos1052Z11FarOneParentShortBlock
