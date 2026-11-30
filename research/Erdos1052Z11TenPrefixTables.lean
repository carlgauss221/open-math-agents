import Erdos1052Z11TenPrefixTablesData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TenPrefixTables

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11TenEighthCandidates (tenEighthCandidates tenEighthFloor)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

theorem four_sound : ∀ b ∈ partners, soundBlocks b (fourthBlocks b) := by decide +kernel

theorem five_sound : ∀ b ∈ partners, soundBlocks b (fifthBlocks b) := by decide +kernel

theorem six_sound : ∀ b ∈ partners, soundBlocks b (sixthBlocks b) := by decide +kernel

theorem seven_sound : ∀ b ∈ partners, soundBlocks b (seventhBlocks b) := by decide +kernel

theorem eight_sound : ∀ b ∈ partners, soundBlocks b (eighthBlocks b) := by decide +kernel

theorem fourth_covered : ∀ b ∈ partners, ∀ s ∈ shortFourthCandidates b,
    fifthCoreFloor b ≤ s → (s, 0) ∈ keys (fourthBlocks b) := by
  decide +kernel

theorem fifth_covered : ∀ b ∈ partners, ∀ t ∈ fifthCandidates b,
    t < 100000000000000000000000 → (t, 0) ∈ keys (fifthBlocks b) := by
  decide +kernel

theorem sixth_covered : ∀ b ∈ partners, ∀ u ∈ sixthCandidates b,
    u < 1700000000000000000000000 → (u, 0) ∈ keys (sixthBlocks b) := by
  decide +kernel

theorem seventh_covered : ∀ b ∈ partners, ∀ v ∈ seventhCandidates b,
    v < 90000000000000000000000000 → (v, 0) ∈ keys (seventhBlocks b) := by
  decide +kernel

theorem eighth_core_covered : ∀ b ∈ partners, ∀ w ∈ seventhCoreCandidates b,
    tenEighthFloor b < w → w < 600000000000000000000000000 → (w, 0) ∈ keys (eighthBlocks b) := by
  decide +kernel

theorem eighth_source_covered : ∀ b ∈ partners, ∀ dw ∈ eighthSourcePairs b,
    tenEighthFloor b < dw.2 → dw.2 < 600000000000000000000000000 → dw ∈
      ((keys (eighthBlocks b)).image fun wd => (wd.2, wd.1)) := by
  decide +kernel

theorem eighth_covered {b w : ℕ} {S : Finset ℕ} (hb : b ∈ partners)
    (hw : w ∈ tenEighthCandidates b)
    (hSource : w ∈ seventhCoreCandidates b ∨ ∃ d ∈ S, (d, w) ∈ eighthSourcePairs b) :
    ∃ d : ℕ, (w, d) ∈ keys (eighthBlocks b) ∧ (d = 0 ∨ d ∈ S) := by
  obtain ⟨_, hLo, hHi⟩ := Finset.mem_filter.mp hw
  rcases hSource with hCore | ⟨d, hd, hPair⟩
  · exact ⟨0, eighth_core_covered b hb w hCore hLo hHi, Or.inl rfl⟩
  · obtain ⟨wd, hKey, hEq⟩ := Finset.mem_image.mp (eighth_source_covered b hb (d, w) hPair hLo hHi)
    obtain ⟨hw, hd'⟩ := wd
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨_, hKey, Or.inr hd⟩

end OMA.Erdos1052Z11TenPrefixTables
