import Erdos1052Z11TwelvePrefixTableLookup
import Erdos1052Z11TenPrefixTables
import Erdos1052Z11TwelveNinthCandidateCases

namespace OMA.Erdos1052Z11TwelvePrefixTables

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11TenPrefixTables (keys soundBlocks)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11TenEighthCandidates (tenEighthFloor)
open OMA.Erdos1052Z11TwelveEighthCandidates (twelveEighthCandidates)
open OMA.Erdos1052Z11TwelveNinthCoreSieve (ninthCoreCandidates)
open OMA.Erdos1052Z11TwelveNinthSourceSieve (ninthSourcePairs)
open OMA.Erdos1052Z11TwelveNinthCandidateCases (twelveNinthCandidates)

set_option maxRecDepth 36000
set_option maxHeartbeats 28000000

theorem twelve_eighth_sound {b : ℕ} (hb : b ∈ partners) :
    soundBlocks b (twelveEighthBlocks b) :=
  (by decide +kernel : ∀ b ∈ partners, soundBlocks b (twelveEighthBlocks b)) b hb

private theorem twelve_eighth_core_keys {b : ℕ} (hb : b ∈ partners) :
    ∀ w ∈ seventhCoreCandidates b, tenEighthFloor b < w → w < 1000000000000000000000000000 →
      hasTableKey (twelveEighthBlocks b) w 0 = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem twelve_eighth_source_keys {b : ℕ} (hb : b ∈ partners) :
    ∀ dx ∈ eighthSourcePairs b, tenEighthFloor b < dx.2 → dx.2 < 1000000000000000000000000000 →
      hasTableKey (twelveEighthBlocks b) dx.2 dx.1 = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem twelve_eighth_covered {b w : ℕ} {S : Finset ℕ} (hb : b ∈ partners)
    (hList : w ∈ twelveEighthCandidates b)
    (hEligible : w ∈ seventhCoreCandidates b ∨ ∃ d ∈ S, (d, w) ∈ eighthSourcePairs b) :
    ∃ d : ℕ, (w, d) ∈ keys (twelveEighthBlocks b) ∧ (d = 0 ∨ d ∈ S) := by
  obtain ⟨_, hLo, hHi⟩ := Finset.mem_filter.mp hList
  rcases hEligible with hCore | ⟨d, hd, hPair⟩
  · exact ⟨0, mem_keys_of_hasTableKey (twelve_eighth_core_keys hb w hCore hLo hHi), Or.inl rfl⟩
  · exact ⟨d, mem_keys_of_hasTableKey (twelve_eighth_source_keys hb (d, w) hPair hLo hHi), Or.inr hd⟩

end OMA.Erdos1052Z11TwelvePrefixTables
