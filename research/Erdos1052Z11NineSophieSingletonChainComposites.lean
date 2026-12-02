import Erdos1052Z11NineSophieSingletonChainBlockData
import Erdos1052Z11NineExtendedBinaryRemainingWindow

namespace OMA.Erdos1052Z11NineSophieSingletonChainComposites

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange mem_near_binary_prime_index_range)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)
open OMA.Erdos1052Z11NearNineBinaryRemainingWindow (nearBinaryRemainingCandidates)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData (extendedBinaryIndices extendedBinaryRows)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
  (nearBinarySmallDivisorRows divisorRowsPart00 divisorRowsPart01 divisorRowsPart02)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData
  (extendedBinaryRowsPart00 extendedBinaryRowsPart01)
open private mem_window from Erdos1052Z11NearNineBinaryRemainingWindow
open private nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
  nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftLeftRight
  nearBinarySmallDivisorRowsLeftRight from Erdos1052Z11NearBinarySmallDivisorData
open private divisorRowsPart01Left divisorRowsPart01Right from Erdos1052Z11NearBinarySmallDivisorDataPart01
open private block_2503_40939 block_40939_106836 from Erdos1052Z11NineExtendedBinaryDivisorData
open private page00 page01 page02 page03 page04 page05 page06 page07 page08 from Erdos1052Z11NineSophieSingletonChainBlockData

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

private def inChainWindow (u : ℕ) : Bool := decide (12720 ≤ u ∧ u ≤ 15459)

private def oldWindow : List ℕ :=
  [12739, 12799, 12809, 12841, 12853, 12889, 12893, 12899, 12907, 12917, 12923, 12959, 12967,
   12973, 13001, 13037, 13043, 13063, 13093, 13099, 13103, 13147, 13151, 13171, 13177, 13183,
   13217, 13219, 13249, 13267, 13297, 13313, 13327, 13367, 13381, 13397, 13399, 13411, 13417,
   13421, 13451, 13477, 13499, 13513, 13523, 13553, 13567, 13577, 13591, 13649, 13679, 13691,
   13693, 13697, 13709, 13711, 13729, 13759, 13789, 13807, 13859, 13877, 13879, 13883, 13901,
   13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14033, 14051, 14071, 14083,
   14143, 14149, 14153, 14159, 14177, 14197, 14243, 14251, 14281, 14293, 14303, 14323, 14327,
   14347, 14369, 14389, 14411, 14419, 14431, 14437, 14479, 14503, 14519, 14533, 14537, 14551,
   14557, 14591, 14593, 14621, 14627, 14629, 14639, 14653, 14683, 14717, 14723, 14741, 14759,
   14767, 14813, 14827, 14843, 14851, 14867, 14869, 14887, 14891, 14897, 14923, 14929, 14939,
   14947, 14951, 14983, 15013, 15053, 15061, 15073, 15083, 15091, 15101, 15107, 15121, 15131,
   15137, 15139, 15149, 15187, 15193, 15199, 15217, 15233, 15241, 15259, 15263, 15271, 15277,
   15287, 15299, 15307, 15313, 15319, 15329, 15359, 15361, 15373, 15377, 15391, 15401, 15427,
   15439]

private def extendedWindow : List ℕ :=
  [12721, 12781, 12791, 12829, 12919, 12941, 13007, 13187, 13241, 13291, 13331, 13463, 13487,
   13613, 13627, 13751, 13799, 14107, 14173, 14321, 14341, 14489, 14543, 14561, 14633, 14713,
   14737, 14747, 14957, 14969, 15161, 15227, 15269, 15383, 15443, 15451]

private theorem filter_block_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo mid m check) (B : DivisorBlock mid hi n check)
    (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    (A.append B hLo hHi).indices.filter inChainWindow =
      A.indices.filter inChainWindow ++ B.indices.filter inChainWindow := by
  simp only [DivisorBlock.indices, DivisorBlock.append, List.map_append, List.filter_append]

private theorem filter_block_empty {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (B : DivisorBlock lo hi count check) (h : hi ≤ 12720 ∨ 15459 < lo) :
    B.indices.filter inChainWindow = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u hu hPass
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hu
  have hBounds := B.checked row hRow
  have hWindow : 12720 ≤ row.1 ∧ row.1 ≤ 15459 := of_decide_eq_true hPass
  omega

private theorem old_core_block_checked :
    divisorRowsPart01Right.indices.filter inChainWindow = oldWindow := by
  decide +kernel

private theorem old_window_checked :
    excludedNearBinaryHalfIndices.filter inChainWindow = oldWindow := by
  unfold excludedNearBinaryHalfIndices nearBinarySmallDivisorRows nearBinarySmallDivisorRowsLeft
    nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftLeftRight divisorRowsPart01
  simp only [filter_block_append,
    filter_block_empty divisorRowsPart00 (by decide),
    filter_block_empty divisorRowsPart01Left (by decide),
    filter_block_empty divisorRowsPart02 (by decide),
    filter_block_empty nearBinarySmallDivisorRowsLeftRight (by decide),
    filter_block_empty nearBinarySmallDivisorRowsRight (by decide),
    List.nil_append, List.append_nil, old_core_block_checked]

private theorem extended_core_block_checked :
    extendedBinaryRowsPart00.indices.filter inChainWindow = extendedWindow := by
  decide +kernel

private theorem extended_window_checked :
    extendedBinaryRows.indices.filter inChainWindow = extendedWindow := by
  unfold extendedBinaryRows block_2503_40939
  simp only [filter_block_append,
    filter_block_empty extendedBinaryRowsPart01 (by decide),
    filter_block_empty block_40939_106836 (by decide), List.append_nil, extended_core_block_checked]

private theorem old_window_exact {u : ℕ} (hLo : 12720 ≤ u) (hHi : u ≤ 15459) :
    u ∈ oldWindow ↔ u ∈ excludedNearBinaryHalfIndices := by
  rw [← old_window_checked, List.mem_filter]
  exact and_iff_left (decide_eq_true ⟨hLo, hHi⟩)

private theorem extended_window_exact {u : ℕ} (hLo : 12720 ≤ u) (hHi : u ≤ 15459) :
    u ∈ extendedWindow ↔ u ∈ extendedBinaryIndices := by
  rw [← extended_window_checked, List.mem_filter, extendedBinaryIndices, List.mem_toFinset]
  exact and_iff_left (decide_eq_true ⟨hLo, hHi⟩)

private def avoidsCatalogs (u : ℕ) : Bool := decide (u ∉ oldWindow ∧ u ∉ extendedWindow)

private theorem chain_indices_page00 :
    (nearBinaryPrimeIndexRange 12720 283).filter avoidsCatalogs =
      page00.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page01 :
    (nearBinaryPrimeIndexRange 13003 226).filter avoidsCatalogs =
      page01.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page02 :
    (nearBinaryPrimeIndexRange 13229 368).filter avoidsCatalogs =
      page02.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page03 :
    (nearBinaryPrimeIndexRange 13597 166).filter avoidsCatalogs =
      page03.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page04 :
    (nearBinaryPrimeIndexRange 13763 266).filter avoidsCatalogs =
      page04.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page05 :
    (nearBinaryPrimeIndexRange 14029 378).filter avoidsCatalogs =
      page05.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page06 :
    (nearBinaryPrimeIndexRange 14407 292).filter avoidsCatalogs =
      page06.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page07 :
    (nearBinaryPrimeIndexRange 14699 180).filter avoidsCatalogs =
      page07.map ChainRow.index := by
  decide +kernel

private theorem chain_indices_page08 :
    (nearBinaryPrimeIndexRange 14879 581).filter avoidsCatalogs =
      page08.map ChainRow.index := by
  decide +kernel

private theorem chain_index_range_partition :
    List.range' 12720 2740 =
      List.range' 12720 283 ++
      List.range' 13003 226 ++
      List.range' 13229 368 ++
      List.range' 13597 166 ++
      List.range' 13763 266 ++
      List.range' 14029 378 ++
      List.range' 14407 292 ++
      List.range' 14699 180 ++
      List.range' 14879 581 := by
  decide +kernel

private theorem chain_prime_range_partition :
    nearBinaryPrimeIndexRange 12720 2740 =
      nearBinaryPrimeIndexRange 12720 283 ++
      nearBinaryPrimeIndexRange 13003 226 ++
      nearBinaryPrimeIndexRange 13229 368 ++
      nearBinaryPrimeIndexRange 13597 166 ++
      nearBinaryPrimeIndexRange 13763 266 ++
      nearBinaryPrimeIndexRange 14029 378 ++
      nearBinaryPrimeIndexRange 14407 292 ++
      nearBinaryPrimeIndexRange 14699 180 ++
      nearBinaryPrimeIndexRange 14879 581 := by
  unfold nearBinaryPrimeIndexRange
  rw [chain_index_range_partition]
  simp only [List.filter_append]

private theorem chain_rows_indices_eq :
    singletonChainRows.map ChainRow.index =
      (nearBinaryPrimeIndexRange 12720 2740).filter avoidsCatalogs := by
  rw [chain_prime_range_partition]
  simp only [List.filter_append, singletonChainRows, List.map_append,
    chain_indices_page00, chain_indices_page01, chain_indices_page02, chain_indices_page03,
    chain_indices_page04, chain_indices_page05, chain_indices_page06, chain_indices_page07,
    chain_indices_page08]

/-- The singleton-chain rows cover exactly the extended binary candidates
among the prime half-indices in the specified window. -/
theorem singleton_chain_indices_exact {u : ℕ} (hu : u.Prime)
    (hLo : 12720 ≤ u) (hHi : u ≤ 15459) :
    u ∈ singletonChainRows.map ChainRow.index ↔ u ∈ extendedBinaryCandidates := by
  rw [chain_rows_indices_eq, List.mem_filter]
  have hPrimeWindow : u ∈ nearBinaryPrimeIndexRange 12720 2740 :=
    (mem_near_binary_prime_index_range (by omega)).mpr ⟨hLo, by omega, hu⟩
  constructor
  · intro h
    have hAvoid : u ∉ oldWindow ∧ u ∉ extendedWindow := of_decide_eq_true h.2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (mem_window (by omega) (by omega) hu),
        fun hOld => hAvoid.1 ((old_window_exact hLo hHi).mpr (List.mem_toFinset.mp hOld))⟩,
      fun hExt => hAvoid.2 ((extended_window_exact hLo hHi).mpr hExt)⟩
  · intro h
    have hCand : u ∈ nearBinaryRemainingCandidates ∧ u ∉ extendedBinaryIndices :=
      Finset.mem_sdiff.mp h
    have hOld : u ∉ excludedNearBinaryHalfIndices.toFinset := (Finset.mem_sdiff.mp hCand.1).2
    exact ⟨hPrimeWindow, decide_eq_true
      ⟨fun hOldWin => hOld (List.mem_toFinset.mpr ((old_window_exact hLo hHi).mp hOldWin)),
        fun hExtWin => hCand.2 ((extended_window_exact hLo hHi).mp hExtWin)⟩⟩

/-- In the singleton-chain window, each normalized Sophie Germain block is
composite or its successor has a small odd prime divisor other than eleven. -/
theorem nine_sophie_singleton_chain_block_obstruction {u : ℕ} (sign : Bool)
    (hu : u.Prime) (hCand : u ∈ extendedBinaryCandidates)
    (hLo : 12720 ≤ u) (hHi : u ≤ 15459) :
    ¬ (sophieSingletonChainBlock sign u).Prime ∨
      ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q < 907039141 ∧
        q ∣ sophieSingletonChainBlock sign u + 1 := by
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp ((singleton_chain_indices_exact hu hLo hHi).mpr hCand)
  exact singleton_chain_row_obstruction hRow sign

#print axioms singleton_chain_indices_exact
#print axioms nine_sophie_singleton_chain_block_obstruction

end OMA.Erdos1052Z11NineSophieSingletonChainComposites
