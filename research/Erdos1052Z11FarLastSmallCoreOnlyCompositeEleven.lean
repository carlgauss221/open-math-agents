import Erdos1052Z11Core45FarSieveData
import Erdos1052Z11CompositeElevenShortBlocks
import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt)
open OMA.Erdos1052Z11CompositeElevenShortBlocks (compositeElevenShortBlockIndices)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlySmallDivisors)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (evenSeedGcdResidueCheck even_seed_not_dvd_of_gcd_residue_check)
open private free freeList free_lower from Erdos1052Z11Core45FarSieveData
open private coprime_core_only_wheel from Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2600

private def coreProductsAtSize (b k : ℕ) : List ℕ :=
  ((List.sublistsLen k (freeList b)).map List.prod).filter
    (fun d => decide (2 * d ≤ 10 ^ 45 + 1))

private def coreProducts (b : ℕ) : List ℕ :=
  (List.range 5).flatMap (coreProductsAtSize b)

private theorem core_product_mem {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b) (hCap : 2 * (∏ d ∈ F, d) ≤ 10 ^ 45 + 1) :
    (∏ d ∈ F, d) ∈ coreProducts b := by
  have hLower : 907039141 ^ F.card ≤ ∏ d ∈ F, d := by
    rw [← Finset.prod_const (s := F)]
    exact Finset.prod_le_prod' fun d hd => free_lower b hb d (hF hd)
  have hCard : F.card < 5 := by
    by_contra! hMany
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hMany
    exact (by decide : ¬ 2 * (907039141 : ℕ) ^ 5 ≤ 10 ^ 45 + 1)
      ((Nat.mul_le_mul_left 2 (hPow.trans hLower)).trans hCap)
  apply List.mem_flatMap.mpr
  refine ⟨F.card, List.mem_range.mpr hCard, List.mem_filter.mpr ⟨?_, decide_eq_true hCap⟩⟩
  have hFle : F.val ≤ (freeList b : Multiset ℕ) := by
    apply Finset.val_le_iff_val_subset.mpr
    intro d hd
    exact Multiset.mem_coe.mpr (List.mem_toFinset.mp (hF (Finset.mem_val.mp hd)))
  have hPower : F.val ∈ Multiset.powersetCard F.card (freeList b : Multiset ℕ) :=
    Multiset.mem_powersetCard.mpr ⟨hFle, rfl⟩
  rw [Multiset.powersetCard_coe] at hPower
  obtain ⟨ds, hDs, hEq⟩ := List.mem_map.mp (Multiset.mem_coe.mp hPower)
  refine List.mem_map.mpr ⟨ds, hDs, ?_⟩
  calc
    ds.prod = (ds : Multiset ℕ).prod := (Multiset.prod_coe ds).symm
    _ = F.val.prod := congrArg Multiset.prod hEq
    _ = ∏ d ∈ F, d := Finset.prod_val F

private def shortBlockIndexProduct : ℕ := ∏ i ∈ compositeElevenShortBlockIndices, i

private def checkCandidate (q : ℕ) : Bool :=
  if q < 58922351164924629223 ∨ 10 ^ 45 < q then true
  else if Nat.gcd q coreOnlySmallDivisors.prod = 1 then
    evenSeedGcdResidueCheck 11 66 shortBlockIndexProduct q
  else true

private def checkRow (b j : ℕ) : Bool :=
  (coreProducts b).all fun d => checkCandidate (2 * 11 ^ j * d - 1)

private theorem checked_rows {b : ℕ} (hb : b ∈ partners) :
    (List.range 22).all (fun k => checkRow b (2 * k)) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem short_block_index_product_odd : Odd shortBlockIndexProduct := by
  decide +kernel

private theorem short_block_index_data :
    ∀ i ∈ compositeElevenShortBlockIndices, Odd i ∧ 122 ∣ 1 + 11 ^ (2 * i) := by
  decide +kernel

/-- A prime with a last-small successor supported by the far core cannot divide a short eleven block. -/
theorem far_core_only_last_small_not_dvd_short_block {b q j i : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hq : q.Prime) (hqLo : 58922351164924629223 ≤ q)
    (hqHi : q ≤ 10 ^ 45) (hj : j ≤ 42) (hjEven : j % 2 = 0) (hF : F ⊆ free b)
    (hShape : q + 1 = 2 * 11 ^ j * ∏ d ∈ F, d) (hi : i ∈ compositeElevenShortBlockIndices) :
    ¬ q ∣ seedAt i := by
  have hScale : 2 ≤ (2 : ℕ) * 11 ^ j :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
  have hCap : 2 * 11 ^ j * (∏ d ∈ F, d) ≤ 10 ^ 45 + 1 := by
    rw [← hShape]
    exact Nat.add_le_add_right hqHi 1
  have hMem := core_product_mem hb hF ((Nat.mul_le_mul_right _ hScale).trans hCap)
  have hIndex : j / 2 ∈ List.range 22 := List.mem_range.mpr (by omega)
  have hRow := List.all_eq_true.mp (checked_rows hb) (j / 2) hIndex
  rw [show 2 * (j / 2) = j by omega] at hRow
  have hCell := List.all_eq_true.mp hRow _ hMem
  change checkCandidate (2 * 11 ^ j * (∏ d ∈ F, d) - 1) = true at hCell
  rw [← hShape, Nat.add_sub_cancel] at hCell
  have hWheel := coprime_core_only_wheel hq
    ((by decide : (25364273089539473407 : ℕ) ≤ 58922351164924629223).trans hqLo)
  rw [checkCandidate, if_neg (fun h => h.elim hqLo.not_gt hqHi.not_gt), if_pos hWheel] at hCell
  obtain ⟨hiOdd, hiExact⟩ := short_block_index_data i hi
  have hRaw := even_seed_not_dvd_of_gcd_residue_check hq (by decide : 0 < (11 : ℕ))
    ((by decide : (11 : ℕ) ^ 2 + 1 < 58922351164924629223).trans_le hqLo)
    short_block_index_product_odd hiOdd (Finset.dvd_prod_of_mem (fun i : ℕ => i) hi) hCell
  intro hDvd
  exact hRaw (dvd_of_mul_left_dvd (Nat.mul_dvd_of_dvd_div hiExact hDvd))

#print axioms far_core_only_last_small_not_dvd_short_block

end OMA.Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
