import Erdos1052Z11TwelvePrefixTablesData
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

theorem twelve_fifth_sound {b : ℕ} (hb : b ∈ partners) :
    soundBlocks b (twelveFifthBlocks b) :=
  (by decide +kernel : ∀ b ∈ partners, soundBlocks b (twelveFifthBlocks b)) b hb

private theorem twelve_fifth_keys {b : ℕ} (hb : b ∈ partners) :
    keys (twelveFifthBlocks b) =
      (((fifthCandidates b).filter fun t => t < 134000000000000000000000).image fun t => (t, 0)) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem twelve_fifth_covered {b t : ℕ} (hb : b ∈ partners)
    (hList : t ∈ fifthCandidates b) (hHi : t < 134000000000000000000000) :
    (t, 0) ∈ keys (twelveFifthBlocks b) := by
  rw [twelve_fifth_keys hb]
  exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨hList, hHi⟩, rfl⟩

theorem twelve_sixth_sound {b : ℕ} (hb : b ∈ partners) :
    soundBlocks b (twelveSixthBlocks b) :=
  (by decide +kernel : ∀ b ∈ partners, soundBlocks b (twelveSixthBlocks b)) b hb

private theorem twelve_sixth_keys {b : ℕ} (hb : b ∈ partners) :
    keys (twelveSixthBlocks b) =
      (((sixthCandidates b).filter fun u => u < 2340000000000000000000000).image fun u => (u, 0)) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem twelve_sixth_covered {b u : ℕ} (hb : b ∈ partners)
    (hList : u ∈ sixthCandidates b) (hHi : u < 2340000000000000000000000) :
    (u, 0) ∈ keys (twelveSixthBlocks b) := by
  rw [twelve_sixth_keys hb]
  exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hList, hHi⟩, rfl⟩

theorem twelve_seventh_sound {b : ℕ} (hb : b ∈ partners) :
    soundBlocks b (twelveSeventhBlocks b) :=
  (by decide +kernel : ∀ b ∈ partners, soundBlocks b (twelveSeventhBlocks b)) b hb

private theorem twelve_seventh_keys {b : ℕ} (hb : b ∈ partners) :
    keys (twelveSeventhBlocks b) =
      (((seventhCoreCandidates b).filter fun v => v < 134000000000000000000000000).image
        fun v => (v, 0)) ∪
      (((seventhSourcePairs b).filter fun dx => dx.2 < 134000000000000000000000000).image
        fun dx => (dx.2, dx.1)) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem twelve_seventh_covered {b v : ℕ} {S : Finset ℕ} (hb : b ∈ partners)
    (_hList : v ∈ seventhCandidates b) (hHi : v < 134000000000000000000000000)
    (hEligible : v ∈ seventhCoreCandidates b ∨ ∃ d ∈ S, (d, v) ∈ seventhSourcePairs b) :
    ∃ d : ℕ, (v, d) ∈ keys (twelveSeventhBlocks b) ∧ (d = 0 ∨ d ∈ S) := by
  rw [twelve_seventh_keys hb]
  rcases hEligible with hCore | ⟨d, hd, hPair⟩
  · exact ⟨0, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hCore, hHi⟩, rfl⟩), Or.inl rfl⟩
  · exact ⟨d, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(d, v), Finset.mem_filter.mpr ⟨hPair, hHi⟩, rfl⟩), Or.inr hd⟩

end OMA.Erdos1052Z11TwelvePrefixTables
