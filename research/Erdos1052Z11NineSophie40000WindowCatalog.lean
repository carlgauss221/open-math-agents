import Erdos1052Z11NineSophie40000WindowCoveragePart00
import Erdos1052Z11NineSophie40000WindowCoveragePart01
import Erdos1052Z11NineSophie40000WindowCoveragePart02
import Erdos1052Z11NineSophie40000WindowCoveragePart03
import Erdos1052Z11NineSophie40000WindowCoveragePart04
import Erdos1052Z11NineSophie40000WindowCoveragePart05
import Erdos1052Z11NineSophie40000WindowCoveragePart06
import Erdos1052Z11NineSophie40000WindowCoveragePart07
import Erdos1052Z11NineSophie40000WindowExclusions
import Erdos1052Z11NineExtendedBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophie40000WindowCatalog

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

/-- The surviving prime half-indices from 40000 through 59999, in order. -/
def window40000Indices : List ℕ :=
  window40000Part00 ++ (window40000Part01 ++ (window40000Part02 ++ (window40000Part03 ++ (window40000Part04 ++ (window40000Part05 ++ (window40000Part06 ++ window40000Part07))))))

private theorem window40000_indices_checked :
    (nearBinaryPrimeIndexRange 40000 20000).filter avoids40000Catalogs = window40000Indices := by
  unfold window40000Indices
  have hTail6 : (nearBinaryPrimeIndexRange 55000 5000).filter avoids40000Catalogs =
      window40000Part06 ++ window40000Part07 :=
    window40000_filtered_range_join (start := 55000) (left := 2500) (right := 2500)
      (middle := 57500) (length := 5000) rfl rfl window_40000_part_06_exact window_40000_part_07_exact
  have hTail5 : (nearBinaryPrimeIndexRange 52500 7500).filter avoids40000Catalogs =
      window40000Part05 ++ (window40000Part06 ++ window40000Part07) :=
    window40000_filtered_range_join (start := 52500) (left := 2500) (right := 5000)
      (middle := 55000) (length := 7500) rfl rfl window_40000_part_05_exact hTail6
  have hTail4 : (nearBinaryPrimeIndexRange 50000 10000).filter avoids40000Catalogs =
      window40000Part04 ++ (window40000Part05 ++ (window40000Part06 ++ window40000Part07)) :=
    window40000_filtered_range_join (start := 50000) (left := 2500) (right := 7500)
      (middle := 52500) (length := 10000) rfl rfl window_40000_part_04_exact hTail5
  have hTail3 : (nearBinaryPrimeIndexRange 47500 12500).filter avoids40000Catalogs =
      window40000Part03 ++ (window40000Part04 ++ (window40000Part05 ++ (window40000Part06 ++ window40000Part07))) :=
    window40000_filtered_range_join (start := 47500) (left := 2500) (right := 10000)
      (middle := 50000) (length := 12500) rfl rfl window_40000_part_03_exact hTail4
  have hTail2 : (nearBinaryPrimeIndexRange 45000 15000).filter avoids40000Catalogs =
      window40000Part02 ++ (window40000Part03 ++ (window40000Part04 ++ (window40000Part05 ++ (window40000Part06 ++ window40000Part07)))) :=
    window40000_filtered_range_join (start := 45000) (left := 2500) (right := 12500)
      (middle := 47500) (length := 15000) rfl rfl window_40000_part_02_exact hTail3
  have hTail1 : (nearBinaryPrimeIndexRange 42500 17500).filter avoids40000Catalogs =
      window40000Part01 ++ (window40000Part02 ++ (window40000Part03 ++ (window40000Part04 ++ (window40000Part05 ++ (window40000Part06 ++ window40000Part07))))) :=
    window40000_filtered_range_join (start := 42500) (left := 2500) (right := 15000)
      (middle := 45000) (length := 17500) rfl rfl window_40000_part_01_exact hTail2
  exact window40000_filtered_range_join (start := 40000) (left := 2500) (right := 17500)
      (middle := 42500) (length := 20000) rfl rfl window_40000_part_00_exact hTail1

theorem window_40000_indices_length : window40000Indices.length = 423 := by decide +kernel

/-- Membership in the 40000-window catalog is exactly primality and membership in the extended window. -/
theorem nine_sophie_40000_window_index_exact {u : ℕ} :
    u ∈ window40000Indices ↔ u.Prime ∧ u ∈ extendedBinaryCandidates ∧ 40000 ≤ u ∧ u ≤ 59999 := by
  constructor
  · intro hu
    have hFiltered : u ∈ (nearBinaryPrimeIndexRange 40000 20000).filter avoids40000Catalogs :=
      window40000_indices_checked.symm ▸ hu
    obtain ⟨hRange, hAvoid⟩ := List.mem_filter.mp hFiltered
    have hBounds : 40000 ≤ u ∧ u < 40000 + 20000 := by
      have hPrimeRange := hRange
      unfold nearBinaryPrimeIndexRange at hPrimeRange
      exact List.mem_range'_1.mp (List.mem_filter.mp hPrimeRange).1
    have hHi : u ≤ 59999 := by omega
    have hPrime : u.Prime :=
      ((mem_near_binary_prime_index_range (start := 40000) (length := 20000)
        (by omega : u ≤ 106835)).mp hRange).2.2
    obtain ⟨hOld, hExtended⟩ := avoids_40000_catalogs_iff.mp hAvoid
    have hRemaining : u ∈ nearBinaryRemainingCandidates := Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (mem_window (by omega) (by omega) hPrime),
        fun h => hOld ((window40000_old_excluded_mem hBounds.1 hHi).mpr (List.mem_toFinset.mp h))⟩
    have hCandidate : u ∈ extendedBinaryCandidates := Finset.mem_sdiff.mpr
      ⟨hRemaining, fun h => hExtended ((window40000_extended_excluded_mem hBounds.1 hHi).mpr h)⟩
    exact ⟨hPrime, hCandidate, hBounds.1, hHi⟩
  · rintro ⟨hPrime, hCandidate, hLo, hHi⟩
    have hRange : u ∈ nearBinaryPrimeIndexRange 40000 20000 :=
      (mem_near_binary_prime_index_range (by omega : u ≤ 106835)).mpr ⟨hLo, by omega, hPrime⟩
    have hParts : u ∈ nearBinaryRemainingCandidates ∧ u ∉ extendedBinaryIndices :=
      Finset.mem_sdiff.mp hCandidate
    obtain ⟨hRemaining, hExtended⟩ := hParts
    have hOld : u ∉ excludedNearBinaryHalfIndices.toFinset := (Finset.mem_sdiff.mp hRemaining).2
    have hAvoid : avoids40000Catalogs u = true := avoids_40000_catalogs_iff.mpr
      ⟨fun h => hOld (List.mem_toFinset.mpr ((window40000_old_excluded_mem hLo hHi).mp h)),
        fun h => hExtended ((window40000_extended_excluded_mem hLo hHi).mp h)⟩
    exact window40000_indices_checked ▸ List.mem_filter.mpr ⟨hRange, hAvoid⟩

theorem nine_sophie_40000_window_index_mem {u : ℕ} (huPrime : u.Prime)
    (huCand : u ∈ extendedBinaryCandidates) (huLo : 40000 ≤ u) (huHi : u ≤ 59999) :
    u ∈ window40000Indices :=
  nine_sophie_40000_window_index_exact.mpr ⟨huPrime, huCand, huLo, huHi⟩

#print axioms window_40000_indices_length
#print axioms nine_sophie_40000_window_index_exact
#print axioms nine_sophie_40000_window_index_mem

end OMA.Erdos1052Z11NineSophie40000WindowCatalog
