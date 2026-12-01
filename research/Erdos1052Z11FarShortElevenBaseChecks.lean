import Erdos1052Z11FarShortElevenBaseCoreChecks
import Erdos1052Z11FarShortElevenBaseRows00
import Erdos1052Z11FarShortElevenBaseRows08
import Erdos1052Z11FarShortElevenBaseRows16
import Erdos1052Z11FarShortElevenBaseRows24

namespace OMA.Erdos1052Z11FarShortElevenSeedShapes

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
  (oneExteriorParentBlocks flatten_oneExteriorParentBlocks length_oneExteriorParentBlocks)

private theorem partner_cases :
    ∀ b ∈ partners, b = 57541523965341613 ∨ b = 57541523968855453 := by
  decide +kernel

private theorem block_check_of_batch {b start count i : ℕ}
    (hBatch : (List.range' start count).all
      (fun j => farShortEarlierBlockCheck b oneExteriorParentBlocks[j]!) = true)
    (hLo : start ≤ i) (hHi : i < start + count) :
    farShortEarlierBlockCheck b oneExteriorParentBlocks[i]! = true :=
  List.all_eq_true.mp hBatch i (List.mem_range'_1.mpr ⟨hLo, hHi⟩)

private theorem earlier_block_checked {b i : ℕ} (hb : b ∈ partners)
    (hi : i < oneExteriorParentBlocks.length) :
    farShortEarlierBlockCheck b oneExteriorParentBlocks[i]! = true := by
  rw [length_oneExteriorParentBlocks] at hi
  rcases partner_cases b hb with rfl | rfl
  · by_cases h8 : i < 8
    · exact block_check_of_batch far_short_first_blocks_0_checked (by omega) h8
    by_cases h16 : i < 16
    · exact block_check_of_batch far_short_first_blocks_8_checked (by omega) h16
    by_cases h24 : i < 24
    · exact block_check_of_batch far_short_first_blocks_16_checked (by omega) h24
    exact block_check_of_batch far_short_first_blocks_24_checked (by omega) hi
  · by_cases h8 : i < 8
    · exact block_check_of_batch far_short_second_blocks_0_checked (by omega) h8
    by_cases h16 : i < 16
    · exact block_check_of_batch far_short_second_blocks_8_checked (by omega) h16
    by_cases h24 : i < 24
    · exact block_check_of_batch far_short_second_blocks_16_checked (by omega) h24
    exact block_check_of_batch far_short_second_blocks_24_checked (by omega) hi

private theorem base_multiplier_checked {b M : ℕ} (hb : b ∈ partners)
    (hM : FarShortBaseMultiplier b M) : farShortBaseMultiplierCheck M = true := by
  rcases hM with hCore | ⟨d, hd, f, hf, rfl⟩
  · rcases partner_cases b hb with rfl | rfl
    · exact List.all_eq_true.mp far_short_first_core_checked M hCore
    · exact List.all_eq_true.mp far_short_second_core_checked M hCore
  · have hFlat : d ∈ oneExteriorParentBlocks.flatten := flatten_oneExteriorParentBlocks.symm ▸ hd
    obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatten.mp hFlat
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hBlock
    have hCheck : farShortEarlierBlockCheck b block = true := by
      simpa only [getElem!_pos oneExteriorParentBlocks i hi, hEq] using earlier_block_checked hb hi
    exact List.all_eq_true.mp (List.all_eq_true.mp hCheck d hdBlock) f hf

/-- No small ordered successor from a base multiplier divides the raw
eleven seed at one of the thirteen half-indices. -/
theorem far_short_eleven_base_shape_not_dvd {b t q j M : ℕ}
    (hb : b ∈ partners) (ht : t ∈ farShortElevenHalfIndices) (hM : FarShortBaseMultiplier b M)
    (hj : j ≤ 32) (hLo : 58922351164924629223 ≤ q) (hHi : q ≤ 10 ^ 34)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hCoeff : 2 ≤ 2 * 11 ^ j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hCap : 2 * M ≤ 10 ^ 34 + 1 :=
    (Nat.mul_le_mul_right M hCoeff).trans (hShape ▸ Nat.succ_le_succ hHi)
  have hCheck : farShortElevenMultiplierCheck 32 M = true := by
    simpa only [farShortBaseMultiplierCheck, if_pos hCap] using base_multiplier_checked hb hM
  exact far_short_eleven_shape_not_dvd_of_multiplier_check hCheck ht hj hj hLo hHi hOrder hShape

#print axioms far_short_eleven_base_shape_not_dvd

end OMA.Erdos1052Z11FarShortElevenSeedShapes
