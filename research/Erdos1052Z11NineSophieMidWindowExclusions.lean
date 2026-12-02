import Erdos1052Z11NineSophieMidWindowCatalogData
import Erdos1052Z11NearBinarySmallDivisorData
import Erdos1052Z11NineExtendedBinaryDivisorData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
  (nearBinarySmallDivisorRows divisorRowsPart00 divisorRowsPart01 divisorRowsPart02
    divisorRowsPart03 divisorRowsPart04 divisorRowsPart05)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData
  (extendedBinaryRows extendedBinaryIndices extendedBinaryRowsPart00 extendedBinaryRowsPart01)
open private nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
  nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftLeftRight
  nearBinarySmallDivisorRowsLeftRight nearBinarySmallDivisorRowsLeftRightRight
  from Erdos1052Z11NearBinarySmallDivisorData
open private block_2503_40939 block_40939_106836 from Erdos1052Z11NineExtendedBinaryDivisorData

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def inMidWindow (u : ℕ) : Bool := decide (20000 ≤ u ∧ u ≤ 39999)

private theorem filter_block_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo mid m check) (B : DivisorBlock mid hi n check)
    (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    (A.append B hLo hHi).indices.filter inMidWindow =
      A.indices.filter inMidWindow ++ B.indices.filter inMidWindow := by
  simp only [DivisorBlock.indices, DivisorBlock.append, List.map_append, List.filter_append]

private theorem filter_block_empty {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo hi count check) (h : hi ≤ 20000 ∨ 39999 < lo) :
    A.indices.filter inMidWindow = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u hu hPass
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hLo, hHi, _⟩ := A.checked row hRow
  have hWindow : 20000 ≤ row.1 ∧ row.1 ≤ 39999 := of_decide_eq_true hPass
  omega

private theorem old_part_02_checked :
    divisorRowsPart02.indices.filter inMidWindow = midOldPart02 := by decide +kernel

private theorem old_part_03_checked :
    divisorRowsPart03.indices.filter inMidWindow = midOldPart03 := by decide +kernel

private theorem old_part_04_checked :
    divisorRowsPart04.indices.filter inMidWindow = midOldPart04 := by decide +kernel

private theorem extended_part_00_checked :
    extendedBinaryRowsPart00.indices.filter inMidWindow = midExtendedPart00 := by decide +kernel

private theorem extended_part_01_checked :
    extendedBinaryRowsPart01.indices.filter inMidWindow = midExtendedPart01 := by decide +kernel

private theorem old_indices_checked :
    nearBinarySmallDivisorRows.indices.filter inMidWindow = midOldExcluded := by
  unfold nearBinarySmallDivisorRows nearBinarySmallDivisorRowsLeft
    nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftLeftRight
    nearBinarySmallDivisorRowsLeftRight nearBinarySmallDivisorRowsLeftRightRight
  simp only [filter_block_append,
    filter_block_empty divisorRowsPart00 (by decide),
    filter_block_empty divisorRowsPart01 (by decide),
    filter_block_empty divisorRowsPart05 (by decide),
    filter_block_empty nearBinarySmallDivisorRowsRight (by decide),
    old_part_02_checked, old_part_03_checked, old_part_04_checked,
    midOldExcluded, List.nil_append, List.append_nil, List.append_assoc]

private theorem extended_indices_checked :
    extendedBinaryRows.indices.filter inMidWindow = midExtendedExcluded := by
  unfold extendedBinaryRows block_2503_40939
  simp only [filter_block_append, filter_block_empty block_40939_106836 (by decide),
    List.append_nil, extended_part_00_checked, extended_part_01_checked, midExtendedExcluded]

theorem mid_old_excluded_mem {u : ℕ} (hLo : 20000 ≤ u) (hHi : u ≤ 39999) :
    u ∈ midOldExcluded ↔ u ∈ nearBinarySmallDivisorRows.indices := by
  rw [← old_indices_checked, List.mem_filter]
  exact and_iff_left (decide_eq_true ⟨hLo, hHi⟩)

theorem mid_extended_excluded_mem {u : ℕ} (hLo : 20000 ≤ u) (hHi : u ≤ 39999) :
    u ∈ midExtendedExcluded ↔ u ∈ extendedBinaryIndices := by
  rw [← extended_indices_checked, List.mem_filter, extendedBinaryIndices, List.mem_toFinset]
  exact and_iff_left (decide_eq_true ⟨hLo, hHi⟩)

#print axioms mid_old_excluded_mem
#print axioms mid_extended_excluded_mem

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
