import Erdos1052Z11NineSophieMidWindowCoveragePart00
import Erdos1052Z11NineSophieMidWindowCoveragePart01
import Erdos1052Z11NineSophieMidWindowCoveragePart02
import Erdos1052Z11NineSophieMidWindowCoveragePart03
import Erdos1052Z11NineSophieMidWindowCoveragePart04
import Erdos1052Z11NineSophieMidWindowCoveragePart05
import Erdos1052Z11NineSophieMidWindowCoveragePart06
import Erdos1052Z11NineSophieMidWindowCoveragePart07
import Erdos1052Z11NineSophieMidWindowExclusions
import Erdos1052Z11NineExtendedBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieMidWindowCatalog

open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexRange mem_near_binary_prime_index_range)
open OMA.Erdos1052Z11NearNineBinaryRemainingWindow (nearBinaryRemainingCandidates)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)
open OMA.Erdos1052Z11NineExtendedBinaryDivisorData (extendedBinaryIndices)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open private mem_window from Erdos1052Z11NearNineBinaryRemainingWindow

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- The surviving prime half-indices from 20000 through 39999, in order. -/
def midWindowIndices : List ℕ :=
  midWindowPart00 ++ (midWindowPart01 ++ (midWindowPart02 ++ (midWindowPart03 ++ (midWindowPart04 ++ (midWindowPart05 ++ (midWindowPart06 ++ midWindowPart07))))))

private theorem mid_indices_checked :
    (nearBinaryPrimeIndexRange 20000 20000).filter avoidsMidCatalogs = midWindowIndices := by
  unfold midWindowIndices
  have hTail6 : (nearBinaryPrimeIndexRange 35000 5000).filter avoidsMidCatalogs =
      midWindowPart06 ++ midWindowPart07 :=
    mid_filtered_range_join (start := 35000) (left := 2500) (right := 2500)
      (middle := 37500) (length := 5000) rfl rfl mid_window_part_06_exact mid_window_part_07_exact
  have hTail5 : (nearBinaryPrimeIndexRange 32500 7500).filter avoidsMidCatalogs =
      midWindowPart05 ++ (midWindowPart06 ++ midWindowPart07) :=
    mid_filtered_range_join (start := 32500) (left := 2500) (right := 5000)
      (middle := 35000) (length := 7500) rfl rfl mid_window_part_05_exact hTail6
  have hTail4 : (nearBinaryPrimeIndexRange 30000 10000).filter avoidsMidCatalogs =
      midWindowPart04 ++ (midWindowPart05 ++ (midWindowPart06 ++ midWindowPart07)) :=
    mid_filtered_range_join (start := 30000) (left := 2500) (right := 7500)
      (middle := 32500) (length := 10000) rfl rfl mid_window_part_04_exact hTail5
  have hTail3 : (nearBinaryPrimeIndexRange 27500 12500).filter avoidsMidCatalogs =
      midWindowPart03 ++ (midWindowPart04 ++ (midWindowPart05 ++ (midWindowPart06 ++ midWindowPart07))) :=
    mid_filtered_range_join (start := 27500) (left := 2500) (right := 10000)
      (middle := 30000) (length := 12500) rfl rfl mid_window_part_03_exact hTail4
  have hTail2 : (nearBinaryPrimeIndexRange 25000 15000).filter avoidsMidCatalogs =
      midWindowPart02 ++ (midWindowPart03 ++ (midWindowPart04 ++ (midWindowPart05 ++ (midWindowPart06 ++ midWindowPart07)))) :=
    mid_filtered_range_join (start := 25000) (left := 2500) (right := 12500)
      (middle := 27500) (length := 15000) rfl rfl mid_window_part_02_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 22500 17500).filter avoidsMidCatalogs =
      midWindowPart01 ++ (midWindowPart02 ++ (midWindowPart03 ++ (midWindowPart04 ++ (midWindowPart05 ++ (midWindowPart06 ++ midWindowPart07))))) :=
    mid_filtered_range_join (start := 22500) (left := 2500) (right := 15000)
      (middle := 25000) (length := 17500) rfl rfl mid_window_part_01_exact hTail2
  exact mid_filtered_range_join (start := 20000) (left := 2500) (right := 17500)
      (middle := 22500) (length := 20000) rfl rfl mid_window_part_00_exact hTail1

theorem mid_window_indices_length : midWindowIndices.length = 471 := by decide +kernel

/-- Membership in the mid-window catalog is exactly primality and membership in the extended window. -/
theorem nine_sophie_mid_window_index_exact {u : ℕ} :
    u ∈ midWindowIndices ↔ u.Prime ∧ u ∈ extendedBinaryCandidates ∧ 20000 ≤ u ∧ u ≤ 39999 := by
  constructor
  · intro hu
    have hFiltered : u ∈ (nearBinaryPrimeIndexRange 20000 20000).filter avoidsMidCatalogs :=
      mid_indices_checked.symm ▸ hu
    obtain ⟨hRange, hAvoid⟩ := List.mem_filter.mp hFiltered
    have hBounds : 20000 ≤ u ∧ u < 20000 + 20000 := by
      have hPrimeRange := hRange
      unfold nearBinaryPrimeIndexRange at hPrimeRange
      exact List.mem_range'_1.mp (List.mem_filter.mp hPrimeRange).1
    have hHi : u ≤ 39999 := by omega
    have hPrime : u.Prime :=
      ((mem_near_binary_prime_index_range (start := 20000) (length := 20000)
        (by omega : u ≤ 106835)).mp hRange).2.2
    obtain ⟨hOld, hExtended⟩ := avoids_mid_catalogs_iff.mp hAvoid
    have hRemaining : u ∈ nearBinaryRemainingCandidates := Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (mem_window (by omega) (by omega) hPrime),
        fun h => hOld ((mid_old_excluded_mem hBounds.1 hHi).mpr (List.mem_toFinset.mp h))⟩
    have hCandidate : u ∈ extendedBinaryCandidates := Finset.mem_sdiff.mpr
      ⟨hRemaining, fun h => hExtended ((mid_extended_excluded_mem hBounds.1 hHi).mpr h)⟩
    exact ⟨hPrime, hCandidate, hBounds.1, hHi⟩
  · rintro ⟨hPrime, hCandidate, hLo, hHi⟩
    have hRange : u ∈ nearBinaryPrimeIndexRange 20000 20000 :=
      (mem_near_binary_prime_index_range (by omega : u ≤ 106835)).mpr ⟨hLo, by omega, hPrime⟩
    have hParts : u ∈ nearBinaryRemainingCandidates ∧ u ∉ extendedBinaryIndices :=
      Finset.mem_sdiff.mp hCandidate
    obtain ⟨hRemaining, hExtended⟩ := hParts
    have hOld : u ∉ excludedNearBinaryHalfIndices.toFinset := (Finset.mem_sdiff.mp hRemaining).2
    have hAvoid : avoidsMidCatalogs u = true := avoids_mid_catalogs_iff.mpr
      ⟨fun h => hOld (List.mem_toFinset.mpr ((mid_old_excluded_mem hLo hHi).mp h)),
        fun h => hExtended ((mid_extended_excluded_mem hLo hHi).mp h)⟩
    exact mid_indices_checked ▸ List.mem_filter.mpr ⟨hRange, hAvoid⟩

theorem nine_sophie_mid_window_index_mem {u : ℕ} (huPrime : u.Prime)
    (huCand : u ∈ extendedBinaryCandidates) (huLo : 20000 ≤ u) (huHi : u ≤ 39999) :
    u ∈ midWindowIndices :=
  nine_sophie_mid_window_index_exact.mpr ⟨huPrime, huCand, huLo, huHi⟩

#print axioms mid_window_indices_length
#print axioms nine_sophie_mid_window_index_exact
#print axioms nine_sophie_mid_window_index_mem

end OMA.Erdos1052Z11NineSophieMidWindowCatalog
