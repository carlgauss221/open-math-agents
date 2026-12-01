import Erdos1052Z11FarUpperMiddleElevenBaseCoreChecks
import Erdos1052Z11FarUpperMiddleElevenBaseRows00
import Erdos1052Z11FarUpperMiddleElevenBaseRows04
import Erdos1052Z11FarUpperMiddleElevenBaseRows08
import Erdos1052Z11FarUpperMiddleElevenBaseRows12
import Erdos1052Z11FarUpperMiddleElevenBaseRows16
import Erdos1052Z11FarUpperMiddleElevenBaseRows20
import Erdos1052Z11FarUpperMiddleElevenBaseRows24
import Erdos1052Z11FarUpperMiddleElevenBaseRows28

namespace OMA.Erdos1052Z11FarUpperMiddleElevenBaseChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarUpperMiddleElevenComposite (farUpperMiddleElevenHalfIndices)
open OMA.Erdos1052Z11FarUpperMiddleElevenShapeCheck
  (upperMiddleElevenMultiplierCheck upper_middle_eleven_shape_not_dvd_of_multiplier_check)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (FarShortBaseMultiplier)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
  (oneExteriorParentBlocks flatten_oneExteriorParentBlocks length_oneExteriorParentBlocks)

private theorem partner_cases :
    ∀ b ∈ partners, b = 57541523965341613 ∨ b = 57541523968855453 := by
  decide +kernel

private theorem all_blocks_checked {check : ℕ → Bool}
    (h0 : (List.range' 0 4).all check = true) (h4 : (List.range' 4 4).all check = true)
    (h8 : (List.range' 8 4).all check = true) (h12 : (List.range' 12 4).all check = true)
    (h16 : (List.range' 16 4).all check = true) (h20 : (List.range' 20 4).all check = true)
    (h24 : (List.range' 24 4).all check = true) (h28 : (List.range' 28 4).all check = true) :
    (List.range 32).all check = true := by
  have hRange : List.range 32 =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 ++
      List.range' 16 4 ++ List.range' 20 4 ++ List.range' 24 4 ++ List.range' 28 4 := by
    decide +kernel
  simp only [hRange, List.all_append, h0, h4, h8, h12, h16, h20, h24, h28, Bool.and_self]

private theorem earlier_block_checked {b i : ℕ} (hb : b ∈ partners)
    (hi : i < oneExteriorParentBlocks.length) :
    upperMiddleElevenEarlierBlockCheck b oneExteriorParentBlocks[i]! = true := by
  have hiRange : i ∈ List.range 32 :=
    List.mem_range.mpr (length_oneExteriorParentBlocks ▸ hi)
  have hAll : (List.range 32).all
      (fun j => upperMiddleElevenEarlierBlockCheck b oneExteriorParentBlocks[j]!) = true := by
    rcases partner_cases b hb with rfl | rfl
    · exact all_blocks_checked
        far_upper_middle_first_blocks_0_checked far_upper_middle_first_blocks_4_checked
        far_upper_middle_first_blocks_8_checked far_upper_middle_first_blocks_12_checked
        far_upper_middle_first_blocks_16_checked far_upper_middle_first_blocks_20_checked
        far_upper_middle_first_blocks_24_checked far_upper_middle_first_blocks_28_checked
    · exact all_blocks_checked
        far_upper_middle_second_blocks_0_checked far_upper_middle_second_blocks_4_checked
        far_upper_middle_second_blocks_8_checked far_upper_middle_second_blocks_12_checked
        far_upper_middle_second_blocks_16_checked far_upper_middle_second_blocks_20_checked
        far_upper_middle_second_blocks_24_checked far_upper_middle_second_blocks_28_checked
  exact List.all_eq_true.mp hAll i hiRange

private theorem base_multiplier_checked {b M : ℕ} (hb : b ∈ partners)
    (hM : FarShortBaseMultiplier b M) : upperMiddleElevenBaseMultiplierCheck M = true := by
  rcases hM with hCore | ⟨d, hd, f, hf, rfl⟩
  · rcases partner_cases b hb with rfl | rfl
    · exact List.all_eq_true.mp far_upper_middle_first_core_checked M hCore
    · exact List.all_eq_true.mp far_upper_middle_second_core_checked M hCore
  · have hFlat : d ∈ oneExteriorParentBlocks.flatten := flatten_oneExteriorParentBlocks.symm ▸ hd
    obtain ⟨block, hBlock, hdBlock⟩ := List.mem_flatten.mp hFlat
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hBlock
    have hCheck : upperMiddleElevenEarlierBlockCheck b block = true := by
      simpa only [getElem!_pos oneExteriorParentBlocks i hi, hEq] using earlier_block_checked hb hi
    exact List.all_eq_true.mp (List.all_eq_true.mp hCheck d hdBlock) f hf

/-- For each of the nineteen half-indices, small ordered successors from
the two base families avoid the raw eleven seed. -/
theorem far_upper_middle_eleven_base_shape_not_dvd {b t q j M : ℕ}
    (hb : b ∈ partners) (ht : t ∈ farUpperMiddleElevenHalfIndices) (hM : FarShortBaseMultiplier b M)
    (hj : j ≤ 32) (hLo : 58922351164924629223 ≤ q) (hHi : q ≤ 10 ^ 34)
    (hOrder : 4 * t ∣ q - 1) (hShape : q + 1 = 2 * 11 ^ j * M) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  have hCoeff : 2 ≤ 2 * 11 ^ j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hCap : 2 * M ≤ 10 ^ 34 + 1 :=
    (Nat.mul_le_mul_right M hCoeff).trans (hShape ▸ Nat.succ_le_succ hHi)
  have hCheck : upperMiddleElevenMultiplierCheck 32 M = true := by
    simpa only [upperMiddleElevenBaseMultiplierCheck, if_pos hCap] using base_multiplier_checked hb hM
  exact upper_middle_eleven_shape_not_dvd_of_multiplier_check hCheck ht hj hj hLo hHi hOrder hShape

#print axioms far_upper_middle_eleven_base_shape_not_dvd

end OMA.Erdos1052Z11FarUpperMiddleElevenBaseChecks
