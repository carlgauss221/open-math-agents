import Erdos1052Z11NineSophieSingletonChainComposites
import Erdos1052Z11NineSophieLowWindowCoveragePart00
import Erdos1052Z11NineSophieLowWindowCoveragePart01
import Erdos1052Z11NineSophieLowWindowCoveragePart02
import Erdos1052Z11NineSophieLowWindowCoveragePart03
import Erdos1052Z11NineSophieLowWindowCoveragePart04

namespace OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction

open OMA.Erdos1052Z11NineSophieSingletonChainComposites
  (sophieSingletonChainBlock BlockObstruction ChainRow nine_sophie_singleton_chain_block_obstruction)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange mem_near_binary_prime_index_range)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)
open OMA.Erdos1052Z11NearNineBinaryRemainingWindow (nearBinaryRemainingCandidates)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData
  (extendedBinaryIndices extendedBinaryRows extendedBinaryRowsPart00 extendedBinaryRowsPart01)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
  (nearBinarySmallDivisorRows divisorRowsPart00 divisorRowsPart01 divisorRowsPart02)
open private mem_window from Erdos1052Z11NearNineBinaryRemainingWindow
open private nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
  nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftLeftRight
  nearBinarySmallDivisorRowsLeftRight from Erdos1052Z11NearBinarySmallDivisorData
open private divisorRowsPart01Left divisorRowsPart01Right
  from Erdos1052Z11NearBinarySmallDivisorDataPart01
open private divisorRowsPart02Left divisorRowsPart02Right leaf10 leaf11
  from Erdos1052Z11NearBinarySmallDivisorDataPart02
open private block_2503_40939 block_40939_106836 from Erdos1052Z11NineExtendedBinaryDivisorData
open private
  firstPage00 firstPage01 firstPage02 firstPage03 firstPage04 firstPage05 firstPage06
  firstPage07 lastPage00 lastPage01 lastPage02 lastPage03 lastPage04 lastPage05 lastPage06
  lastPage07 lastPage08 lastPage09 lastPage10
  from Erdos1052Z11NineSophieLowWindowBlockData

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

private def inFlanks (u : ℕ) : Bool :=
  decide ((9823 ≤ u ∧ u ≤ 12719) ∨ (15460 ≤ u ∧ u ≤ 19999))

private theorem oldWindow01Left_checked :
    divisorRowsPart01Left.indices.filter inFlanks = oldWindow01Left := by
  decide +kernel

private theorem oldWindow01Right_checked :
    divisorRowsPart01Right.indices.filter inFlanks = oldWindow01Right := by
  decide +kernel

private theorem oldWindow02Left_checked :
    divisorRowsPart02Left.indices.filter inFlanks = oldWindow02Left := by
  decide +kernel

private theorem oldWindow02Tail_checked :
    leaf10.indices.filter inFlanks = oldWindow02Tail := by
  decide +kernel

private theorem filter_block_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (A : DivisorBlock lo mid m check) (B : DivisorBlock mid hi n check)
    (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    (A.append B hLo hHi).indices.filter inFlanks =
      A.indices.filter inFlanks ++ B.indices.filter inFlanks := by
  simp only [DivisorBlock.indices, DivisorBlock.append, List.map_append, List.filter_append]

private theorem filter_block_empty {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (B : DivisorBlock lo hi count check) (h : hi ≤ 9823 ∨ 19999 < lo) :
    B.indices.filter inFlanks = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro u hu hPass
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hu
  have hBounds := B.checked row hRow
  have hWindow : (9823 ≤ row.1 ∧ row.1 ≤ 12719) ∨
      (15460 ≤ row.1 ∧ row.1 ≤ 19999) := of_decide_eq_true hPass
  omega

private theorem old_window_checked :
    excludedNearBinaryHalfIndices.filter inFlanks = oldWindow := by
  unfold excludedNearBinaryHalfIndices nearBinarySmallDivisorRows nearBinarySmallDivisorRowsLeft
    nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftLeftRight divisorRowsPart01
    divisorRowsPart02 divisorRowsPart02Right
  simp only [filter_block_append,
    filter_block_empty divisorRowsPart00 (by decide),
    filter_block_empty leaf11 (by decide),
    filter_block_empty nearBinarySmallDivisorRowsLeftRight (by decide),
    filter_block_empty nearBinarySmallDivisorRowsRight (by decide),
    oldWindow01Left_checked, oldWindow01Right_checked, oldWindow02Left_checked,
    oldWindow02Tail_checked, oldWindow, List.nil_append, List.append_nil, List.append_assoc]

private theorem extended_core_block_checked :
    extendedBinaryRowsPart00.indices.filter inFlanks = extendedWindow := by
  decide +kernel

private theorem extended_window_checked :
    extendedBinaryRows.indices.filter inFlanks = extendedWindow := by
  unfold extendedBinaryRows block_2503_40939
  simp only [filter_block_append,
    filter_block_empty extendedBinaryRowsPart01 (by decide),
    filter_block_empty block_40939_106836 (by decide), List.append_nil, extended_core_block_checked]

private theorem old_window_exact {u : ℕ}
    (hWindow : (9823 ≤ u ∧ u ≤ 12719) ∨ (15460 ≤ u ∧ u ≤ 19999)) :
    u ∈ oldWindow ↔ u ∈ excludedNearBinaryHalfIndices := by
  rw [← old_window_checked, List.mem_filter]
  exact and_iff_left (decide_eq_true hWindow)

private theorem extended_window_exact {u : ℕ}
    (hWindow : (9823 ≤ u ∧ u ≤ 12719) ∨ (15460 ≤ u ∧ u ≤ 19999)) :
    u ∈ extendedWindow ↔ u ∈ extendedBinaryIndices := by
  rw [← extended_window_checked, List.mem_filter, extendedBinaryIndices, List.mem_toFinset]
  exact and_iff_left (decide_eq_true hWindow)

#print axioms old_window_checked
#print axioms extended_window_checked

private theorem checked_flank_row_avoids_catalogs {u : ℕ}
    (h : u ∈ lowWindowFlankRows.map ChainRow.index) : avoidsCatalogs u = true := by
  simp only [lowWindowFlankRows, List.map_append, List.mem_append, or_assoc,
    ← firstPage00_indices, ← firstPage01_indices, ← firstPage02_indices, ←
    firstPage03_indices, ← firstPage04_indices, ← firstPage05_indices, ← firstPage06_indices,
    ← firstPage07_indices, ← lastPage00_indices, ← lastPage01_indices, ← lastPage02_indices, ←
    lastPage03_indices, ← lastPage04_indices, ← lastPage05_indices, ← lastPage06_indices, ←
    lastPage07_indices, ← lastPage08_indices, ← lastPage09_indices, ← lastPage10_indices] at h
  rcases h with hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow
  all_goals exact (List.mem_filter.mp hRow).2

private theorem flank_mem_from_bounds {u start length : ℕ} (hu : u.Prime)
    (huHi : u ≤ 106835) (hRange : start ≤ u ∧ u < start + length)
    (hAvoid : avoidsCatalogs u = true) :
    u ∈ (nearBinaryPrimeIndexRange start length).filter avoidsCatalogs :=
  List.mem_filter.mpr ⟨(mem_near_binary_prime_index_range huHi).mpr ⟨hRange.1, hRange.2, hu⟩,
    hAvoid⟩

private theorem checked_flank_row_of_bounds {u : ℕ} (hu : u.Prime)
    (hWindow : (9823 ≤ u ∧ u ≤ 12719) ∨ (15460 ≤ u ∧ u ≤ 19999))
    (hAvoid : avoidsCatalogs u = true) : u ∈ lowWindowFlankRows.map ChainRow.index := by
  have huHi : u ≤ 106835 := by omega
  have hSpan :
      (9823 ≤ u ∧ u < 10151) ∨
      (10151 ≤ u ∧ u < 10651) ∨
      (10651 ≤ u ∧ u < 10949) ∨
      (10949 ≤ u ∧ u < 11443) ∨
      (11443 ≤ u ∧ u < 11939) ∨
      (11939 ≤ u ∧ u < 12301) ∨
      (12301 ≤ u ∧ u < 12647) ∨
      (12647 ≤ u ∧ u < 12720) ∨
      (15460 ≤ u ∧ u < 15797) ∨
      (15797 ≤ u ∧ u < 16193) ∨
      (16193 ≤ u ∧ u < 16619) ∨
      (16619 ≤ u ∧ u < 17011) ∨
      (17011 ≤ u ∧ u < 17489) ∨
      (17489 ≤ u ∧ u < 17911) ∨
      (17911 ≤ u ∧ u < 18433) ∨
      (18433 ≤ u ∧ u < 19259) ∨
      (19259 ≤ u ∧ u < 19583) ∨
      (19583 ≤ u ∧ u < 19961) ∨
      (19961 ≤ u ∧ u < 20000) := by omega
  simp only [lowWindowFlankRows, List.map_append, List.mem_append, or_assoc,
    ← firstPage00_indices, ← firstPage01_indices, ← firstPage02_indices, ←
    firstPage03_indices, ← firstPage04_indices, ← firstPage05_indices, ← firstPage06_indices,
    ← firstPage07_indices, ← lastPage00_indices, ← lastPage01_indices, ← lastPage02_indices, ←
    lastPage03_indices, ← lastPage04_indices, ← lastPage05_indices, ← lastPage06_indices, ←
    lastPage07_indices, ← lastPage08_indices, ← lastPage09_indices, ← lastPage10_indices]
  rcases hSpan with h00 | h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · exact Or.inl (flank_mem_from_bounds (start := 9823) (length := 328) hu huHi h00 hAvoid)
  · exact Or.inr (Or.inl (flank_mem_from_bounds (start := 10151) (length := 500) hu huHi h01 hAvoid))
  · exact Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 10651) (length := 298) hu huHi h02 hAvoid)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 10949) (length := 494) hu huHi h03 hAvoid))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 11443) (length := 496) hu huHi h04 hAvoid)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 11939) (length := 362) hu huHi h05 hAvoid))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 12301) (length := 346) hu huHi h06 hAvoid)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 12647) (length := 73) hu huHi h07 hAvoid))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 15460) (length := 337) hu huHi h08 hAvoid)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 15797) (length := 396) hu huHi h09 hAvoid))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 16193) (length := 426) hu huHi h10 hAvoid)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 16619) (length := 392) hu huHi h11 hAvoid))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 17011) (length := 478) hu huHi h12 hAvoid)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 17489) (length := 422) hu huHi h13 hAvoid))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 17911) (length := 522) hu huHi h14 hAvoid)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 18433) (length := 826) hu huHi h15 hAvoid))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 19259) (length := 324) hu huHi h16 hAvoid)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (flank_mem_from_bounds (start := 19583) (length := 378) hu huHi h17 hAvoid))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (flank_mem_from_bounds (start := 19961) (length := 39) hu huHi h18 hAvoid))))))))))))))))))

/-- The two outer windows contain exactly the surviving prime indices in the catalog. -/
theorem low_window_flank_indices_exact {u : ℕ} (hu : u.Prime)
    (hWindow : (9823 ≤ u ∧ u ≤ 12719) ∨ (15460 ≤ u ∧ u ≤ 19999)) :
    u ∈ lowWindowFlankRows.map ChainRow.index ↔ u ∈ extendedBinaryCandidates := by
  constructor
  · intro h
    have hAvoid := avoids_catalogs_iff.mp (checked_flank_row_avoids_catalogs h)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (mem_window (by omega) (by omega) hu),
        fun hOld => hAvoid.1 ((old_window_exact hWindow).mpr (List.mem_toFinset.mp hOld))⟩,
      fun hExt => hAvoid.2 ((extended_window_exact hWindow).mpr hExt)⟩
  · intro h
    have hCand : u ∈ nearBinaryRemainingCandidates ∧ u ∉ extendedBinaryIndices :=
      Finset.mem_sdiff.mp h
    have hOld : u ∉ excludedNearBinaryHalfIndices.toFinset := (Finset.mem_sdiff.mp hCand.1).2
    exact checked_flank_row_of_bounds hu hWindow (avoids_catalogs_iff.mpr
      ⟨fun hOldWin => hOld (List.mem_toFinset.mpr ((old_window_exact hWindow).mp hOldWin)),
        fun hExtWin => hCand.2 ((extended_window_exact hWindow).mp hExtWin)⟩)

private theorem flank_block_obstruction {u : ℕ} (sign : Bool) (hu : u.Prime)
    (hCand : u ∈ extendedBinaryCandidates)
    (hWindow : (9823 ≤ u ∧ u ≤ 12719) ∨ (15460 ≤ u ∧ u ≤ 19999)) :
    BlockObstruction (sophieSingletonChainBlock sign u) := by
  obtain ⟨row, hRow, rfl⟩ :=
    List.mem_map.mp ((low_window_flank_indices_exact hu hWindow).mpr hCand)
  exact low_window_flank_row_obstruction hRow sign

/-- Throughout the low window, each block is composite or has a successor
with a small odd prime divisor other than eleven. -/
theorem nine_sophie_low_window_block_obstruction {u : ℕ} (sign : Bool)
    (hu : u.Prime) (hCand : u ∈ extendedBinaryCandidates)
    (hLo : 9823 ≤ u) (hHi : u ≤ 19999) :
    ¬ (sophieSingletonChainBlock sign u).Prime ∨
      ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q < 907039141 ∧
        q ∣ sophieSingletonChainBlock sign u + 1 := by
  by_cases hFirst : u ≤ 12719
  · exact flank_block_obstruction sign hu hCand (Or.inl ⟨hLo, hFirst⟩)
  by_cases hMiddle : u ≤ 15459
  · exact nine_sophie_singleton_chain_block_obstruction sign hu hCand (by omega) hMiddle
  · exact flank_block_obstruction sign hu hCand (Or.inr ⟨by omega, hHi⟩)

#print axioms low_window_flank_indices_exact
#print axioms nine_sophie_low_window_block_obstruction

end OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction
