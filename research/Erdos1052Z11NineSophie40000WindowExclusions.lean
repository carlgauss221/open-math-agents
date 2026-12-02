import Erdos1052Z11NineSophie40000WindowCatalogData
import Erdos1052Z11NearBinarySmallDivisorData
import Erdos1052Z11NineExtendedBinaryDivisorData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
  (nearBinarySmallDivisorRows divisorRowsPart03 divisorRowsPart04 divisorRowsPart05
    divisorRowsPart06 divisorRowsPart07 divisorRowsPart08)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData
  (extendedBinaryRows extendedBinaryIndices extendedBinaryRowsPart00 extendedBinaryRowsPart01
    extendedBinaryRowsPart02 extendedBinaryRowsPart03 extendedBinaryRowsPart04)
open private nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
  nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftRight
  nearBinarySmallDivisorRowsLeftRightRight nearBinarySmallDivisorRowsRightLeft
  nearBinarySmallDivisorRowsRightLeftRight nearBinarySmallDivisorRowsRightRight
  from Erdos1052Z11NearBinarySmallDivisorData
open private block_2503_40939 block_40939_106836 block_57139_106836
  from Erdos1052Z11NineExtendedBinaryDivisorData

set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000

private def in40000Window (u : ℕ) : Bool := decide (40000 ≤ u ∧ u ≤ 59999)

private theorem filter_block_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo mid m check) (B : DivisorBlock mid hi n check)
    (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    (A.append B hLo hHi).indices.filter in40000Window =
      A.indices.filter in40000Window ++ B.indices.filter in40000Window := by
  simp only [DivisorBlock.indices, DivisorBlock.append, List.map_append, List.filter_append]

private theorem filter_block_empty {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo hi count check) (h : hi ≤ 40000 ∨ 59999 < lo) :
    A.indices.filter in40000Window = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u hu hPass
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hLo, hHi, _⟩ := A.checked row hRow
  have hWindow : 40000 ≤ row.1 ∧ row.1 ≤ 59999 := of_decide_eq_true hPass
  omega

private theorem old_part_04_checked :
    divisorRowsPart04.indices.filter in40000Window = window40000OldPart04 := by decide +kernel

private theorem old_part_05_checked :
    divisorRowsPart05.indices.filter in40000Window = window40000OldPart05 := by decide +kernel

private theorem old_part_06_checked :
    divisorRowsPart06.indices.filter in40000Window = window40000OldPart06 := by decide +kernel

private theorem old_part_07_checked :
    divisorRowsPart07.indices.filter in40000Window = window40000OldPart07 := by decide +kernel

private theorem extended_part_01_checked :
    extendedBinaryRowsPart01.indices.filter in40000Window = window40000ExtendedPart01 := by decide +kernel

private theorem extended_part_02_checked :
    extendedBinaryRowsPart02.indices.filter in40000Window = window40000ExtendedPart02 := by decide +kernel

private theorem extended_part_03_checked :
    extendedBinaryRowsPart03.indices.filter in40000Window = window40000ExtendedPart03 := by decide +kernel

private theorem old_indices_checked :
    nearBinarySmallDivisorRows.indices.filter in40000Window = window40000OldExcluded := by
  unfold nearBinarySmallDivisorRows nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
    nearBinarySmallDivisorRowsLeftRight nearBinarySmallDivisorRowsLeftRightRight
    nearBinarySmallDivisorRowsRightLeft nearBinarySmallDivisorRowsRightLeftRight
  simp only [filter_block_append,
    filter_block_empty nearBinarySmallDivisorRowsLeftLeft (by decide),
    filter_block_empty divisorRowsPart03 (by decide),
    filter_block_empty divisorRowsPart08 (by decide),
    filter_block_empty nearBinarySmallDivisorRowsRightRight (by decide),
    old_part_04_checked, old_part_05_checked, old_part_06_checked, old_part_07_checked,
    window40000OldExcluded, List.nil_append, List.append_nil, List.append_assoc]

private theorem extended_indices_checked :
    extendedBinaryRows.indices.filter in40000Window = window40000ExtendedExcluded := by
  unfold extendedBinaryRows block_2503_40939 block_40939_106836 block_57139_106836
  simp only [filter_block_append, filter_block_empty extendedBinaryRowsPart00 (by decide),
    filter_block_empty extendedBinaryRowsPart04 (by decide),
    extended_part_01_checked, extended_part_02_checked, extended_part_03_checked,
    window40000ExtendedExcluded, List.nil_append, List.append_nil]

theorem window40000_old_excluded_mem {u : ℕ} (hLo : 40000 ≤ u) (hHi : u ≤ 59999) :
    u ∈ window40000OldExcluded ↔ u ∈ nearBinarySmallDivisorRows.indices := by
  rw [← old_indices_checked, List.mem_filter]
  exact and_iff_left (decide_eq_true ⟨hLo, hHi⟩)

theorem window40000_extended_excluded_mem {u : ℕ}
    (hLo : 40000 ≤ u) (hHi : u ≤ 59999) :
    u ∈ window40000ExtendedExcluded ↔ u ∈ extendedBinaryIndices := by
  rw [← extended_indices_checked, List.mem_filter, extendedBinaryIndices, List.mem_toFinset]
  exact and_iff_left (decide_eq_true ⟨hLo, hHi⟩)

#print axioms window40000_old_excluded_mem
#print axioms window40000_extended_excluded_mem

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
