import Erdos1052Z11TwelvePrefixTableLookup
import Erdos1052Z11TenPrefixTables
import Erdos1052Z11TwelveNinthCandidateCases
import Batteries.Tactic.OpenPrivate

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

open private additionalPairs from Erdos1052Z11TwelveNinthSourceSieve

set_option maxRecDepth 36000
set_option maxHeartbeats 28000000

theorem twelve_ninth_sound {b : ℕ} (hb : b ∈ partners) :
    soundBlocks b (twelveNinthBlocks b) :=
  (by decide +kernel : ∀ b ∈ partners, soundBlocks b (twelveNinthBlocks b)) b hb

private theorem twelve_ninth_core_keys {b : ℕ} (hb : b ∈ partners) :
    ∀ y ∈ ninthCoreCandidates b, y < 13400000000000000000000000000 →
      hasTableKey (twelveNinthBlocks b) y 0 = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem twelve_ninth_old_keys_low {b : ℕ} (hb : b ∈ partners) :
    ∀ dx ∈ (eighthSourcePairs b).filter (fun dx => dx.2 < 200000000000000000000000000),
      hasTableKey (twelveNinthBlocks b) dx.2 dx.1 = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem twelve_ninth_old_keys_high {b : ℕ} (hb : b ∈ partners) :
    ∀ dx ∈ (eighthSourcePairs b).filter
      (fun dx => 200000000000000000000000000 ≤ dx.2 ∧ dx.2 < 13400000000000000000000000000),
      hasTableKey (twelveNinthBlocks b) dx.2 dx.1 = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem twelve_ninth_new_keys {b : ℕ} (hb : b ∈ partners) :
    ∀ dx ∈ additionalPairs b, dx.2 < 13400000000000000000000000000 →
      hasTableKey (twelveNinthBlocks b) dx.2 dx.1 = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem twelve_ninth_source_keys {b : ℕ} (hb : b ∈ partners) :
    ∀ dx ∈ ninthSourcePairs b, dx.2 < 13400000000000000000000000000 →
      hasTableKey (twelveNinthBlocks b) dx.2 dx.1 = true := by
  intro dx hPair hHi
  rcases Finset.mem_union.mp hPair with hOld | hNew
  · by_cases hLow : dx.2 < 200000000000000000000000000
    · exact twelve_ninth_old_keys_low hb dx (Finset.mem_filter.mpr ⟨hOld, hLow⟩)
    · exact twelve_ninth_old_keys_high hb dx (Finset.mem_filter.mpr ⟨hOld, le_of_not_gt hLow, hHi⟩)
  · exact twelve_ninth_new_keys hb dx hNew hHi

theorem twelve_ninth_covered {b y : ℕ} {S : Finset ℕ} (hb : b ∈ partners)
    (_hList : y ∈ twelveNinthCandidates b) (hHi : y < 13400000000000000000000000000)
    (hEligible : y ∈ ninthCoreCandidates b ∨ ∃ d ∈ S, (d, y) ∈ ninthSourcePairs b) :
    ∃ d : ℕ, (y, d) ∈ keys (twelveNinthBlocks b) ∧ (d = 0 ∨ d ∈ S) := by
  rcases hEligible with hCore | ⟨d, hd, hPair⟩
  · exact ⟨0, mem_keys_of_hasTableKey (twelve_ninth_core_keys hb y hCore hHi), Or.inl rfl⟩
  · exact ⟨d, mem_keys_of_hasTableKey (twelve_ninth_source_keys hb (d, y) hPair hHi), Or.inr hd⟩

end OMA.Erdos1052Z11TwelvePrefixTables
