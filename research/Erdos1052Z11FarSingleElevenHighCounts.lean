import Erdos1052Z11NearSingleElevenDirectOverlap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSingleElevenHighCounts

open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
  (nearPrimeElevenIndexPass nearPrimeElevenIndexRange nearPrimeElevenIndexRange_length_add)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenDirectOverlap singleElevenIndexAllowed)
open OMA.Erdos1052Z11NearElevenSmallDivisorData (nearElevenSmallDivisorRows divisorRowsPart08 divisorRowsPart09)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open private nearElevenSmallDivisorRowsLeft nearElevenSmallDivisorRowsRight
  nearElevenSmallDivisorRowsRightLeft nearElevenSmallDivisorRowsRightLeftLeft
  nearElevenSmallDivisorRowsRightLeftRight nearElevenSmallDivisorRowsRightRight
  from Erdos1052Z11NearElevenSmallDivisorData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def highOriginal : List ℕ := nearPrimeElevenIndexRange 121238 3696

private theorem original_first_length : (nearPrimeElevenIndexRange 121238 1000).length = 43 := by
  decide +kernel

private theorem original_second_length : (nearPrimeElevenIndexRange 122238 1000).length = 29 := by
  decide +kernel

private theorem original_third_length : (nearPrimeElevenIndexRange 123238 1000).length = 32 := by
  decide +kernel

private theorem original_fourth_length : (nearPrimeElevenIndexRange 124238 696).length = 18 := by
  decide +kernel

private theorem range_count_add {start left right leftCount rightCount : ℕ}
    (hLeft : (nearPrimeElevenIndexRange start left).length = leftCount)
    (hRight : (nearPrimeElevenIndexRange (start + left) right).length = rightCount) :
    (nearPrimeElevenIndexRange start (left + right)).length = leftCount + rightCount := by
  rw [nearPrimeElevenIndexRange_length_add, hLeft, hRight]

private theorem high_original_length : highOriginal.length = 122 := by
  have hLast : (nearPrimeElevenIndexRange 123238 1696).length = 50 :=
    range_count_add (start := 123238) (left := 1000) (right := 696)
      original_third_length original_fourth_length
  have hUpper : (nearPrimeElevenIndexRange 122238 2696).length = 79 :=
    range_count_add (start := 122238) (left := 1000) (right := 1696)
      original_second_length hLast
  exact range_count_add (start := 121238) (left := 1000) (right := 2696)
    original_first_length hUpper

theorem high_original_card : highOriginal.toFinset.card = 122 := by
  have hNodup : highOriginal.Nodup :=
    (List.nodup_range' (s := 121238) (n := 3696)).filter nearPrimeElevenIndexPass
  exact (List.toFinset_card_of_nodup hNodup).trans high_original_length

def highOverlapTest (row : ℕ × ℕ) : Bool :=
  decide (121237 < row.1) && singleElevenIndexAllowed row.1

def highOverlap : List ℕ :=
  (nearElevenSmallDivisorRowsRightLeftLeft.rows.filter highOverlapTest).map Prod.fst

private theorem first_overlap_length :
    (divisorRowsPart08.rows.filter highOverlapTest).length = 12 := by decide +kernel

private theorem second_overlap_length :
    (divisorRowsPart09.rows.filter highOverlapTest).length = 27 := by decide +kernel

private theorem high_overlap_length : highOverlap.length = 39 := by
  simp only [highOverlap, nearElevenSmallDivisorRowsRightLeftLeft, DivisorBlock.append,
    List.length_map, List.filter_append, List.length_append, first_overlap_length, second_overlap_length]

theorem high_overlap_card : highOverlap.toFinset.card = 39 := by
  have hNodup : highOverlap.Nodup := List.pairwise_map.mpr
    ((nearElevenSmallDivisorRowsRightLeftLeft.ordered.filter highOverlapTest).imp ne_of_lt)
  exact (List.toFinset_card_of_nodup hNodup).trans high_overlap_length

private theorem mem_high_divisor_block_iff {row : ℕ × ℕ}
    (hLo : 121237 < row.1) (hHi : row.1 ≤ 124933) :
    row ∈ nearElevenSmallDivisorRows.rows ↔ row ∈ nearElevenSmallDivisorRowsRightLeftLeft.rows := by
  simp only [nearElevenSmallDivisorRows, nearElevenSmallDivisorRowsRight,
    nearElevenSmallDivisorRowsRightLeft, DivisorBlock.append, List.mem_append]
  constructor
  · rintro (hLeft | ((hBlock | hRightLeft) | hRight))
    · have := (nearElevenSmallDivisorRowsLeft.checked row hLeft).2.1
      omega
    · exact hBlock
    · have := (nearElevenSmallDivisorRowsRightLeftRight.checked row hRightLeft).1
      omega
    · have := (nearElevenSmallDivisorRowsRightRight.checked row hRight).1
      omega
  · exact fun hBlock => Or.inr (Or.inl (Or.inl hBlock))

private theorem allowed_index_le {t : ℕ} (hAllowed : singleElevenIndexAllowed t = true) :
    t ≤ 124933 := by
  change (decide (191 ≤ t ∧ t ≤ 124933) && nearPrimeElevenIndexPass t) = true at hAllowed
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hAllowed).1).2

theorem mem_high_overlap {t : ℕ} :
    t ∈ highOverlap.toFinset ↔ t ∈ singleElevenDirectOverlap.toFinset ∧ 121237 < t := by
  simp only [List.mem_toFinset, highOverlap, singleElevenDirectOverlap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨row, ⟨hBlock, hPass⟩, rfl⟩
    change (decide (121237 < row.1) && singleElevenIndexAllowed row.1) = true at hPass
    obtain ⟨hHigh, hAllowed⟩ := Bool.and_eq_true_iff.mp hPass
    have hLo : 121237 < row.1 := of_decide_eq_true hHigh
    have hRow := (mem_high_divisor_block_iff (row := row) hLo (allowed_index_le hAllowed)).mpr hBlock
    exact ⟨⟨row, ⟨hRow, hAllowed⟩, rfl⟩, hLo⟩
  · rintro ⟨⟨row, ⟨hRow, hAllowed⟩, rfl⟩, hLo⟩
    have hBlock := (mem_high_divisor_block_iff (row := row) hLo (allowed_index_le hAllowed)).mp hRow
    exact ⟨row, ⟨hBlock, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hLo, hAllowed⟩⟩, rfl⟩

theorem card_filter_le_of_high {A : Finset ℕ} (hA : A.card = 2626)
    (hHigh : (A.filter (fun t => 121237 < t)).card = 83) :
    (A.filter (fun t => t ≤ 121237)).card = 2543 := by
  have hPartition := Finset.card_filter_add_card_filter_not (s := A) (fun t => t ≤ 121237)
  simp only [Nat.not_le] at hPartition
  omega

#print axioms mem_high_overlap
#print axioms high_original_card
#print axioms high_overlap_card
#print axioms card_filter_le_of_high

end OMA.Erdos1052Z11FarSingleElevenHighCounts
