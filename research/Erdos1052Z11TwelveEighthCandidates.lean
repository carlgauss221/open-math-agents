import Erdos1052Z11TenEighthCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveEighthCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeventhCoreMultiplier (shape_in_seventh_multipliers)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates seventh_core_cases)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthEarlierCandidates eighthSourcePairs)
open OMA.Erdos1052Z11TenEighthCandidates
  (tenEighthFloor tenEighthCandidates tenEighthAdditions ten_eighth_new_values)
open private seventh_floor from Erdos1052Z11TenEighthCandidates

set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

/-- Candidates for the eighth exterior prime below the twelve-exterior cutoff. -/
def twelveEighthCandidates (b : ℕ) : Finset ℕ :=
  (seventhCoreCandidates b ∪ (eighthSourcePairs b).image Prod.snd).filter
    (fun w => tenEighthFloor b < w ∧ w < 1000000000000000000000000000)

/-- Classify the eighth exterior prime with its core or earlier-prime support. -/
theorem twelve_eighth_candidates_of_support {m e b p q r s t u v w : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hwP : w ∈ P)
    (hwOut : w ∉ insert v (insert u (insert t (insert s (insert r (insert q
      (insert p (coreWith2179742219647188991 b))))))))
    (hvList : v ∈ seventhCandidates b) (huFloor : seventhCoreFloor b ≤ u)
    (huv : u < v) (hvw : v < w) (hwBound : w < 1000000000000000000000000000)
    (hwCoreSupport : (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ¬ d ∣ w + 1) →
      ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 → d ∈ coreWith2179742219647188991 b)
    (hwSupplying : ∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1 →
      (d, w) ∈ eighthSourcePairs b) :
    w ∈ twelveEighthCandidates b ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ),
        (d, w) ∈ eighthSourcePairs b) := by
  have hwFloor := (seventh_floor hb hvList).trans_lt hvw
  by_cases hSupplied : ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1
  · obtain ⟨d, hd, hDiv⟩ := hSupplied
    have hPair := hwSupplying d hd hDiv
    refine ⟨Finset.mem_filter.mpr ⟨?_, hwFloor, hwBound⟩, Or.inr ⟨d, hd, hPair⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d, w), hPair, rfl⟩)
  · have hwOutC : w ∉ coreWith2179742219647188991 b := by
      intro hwC
      exact hwOut (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwC)))))))
    have hNoSource (d : ℕ) (hd : d ∈ ({p, q, r, s, t, u, v} : Finset ℕ)) :
        ¬ d ∣ w + 1 :=
      fun hDiv => hSupplied ⟨d, hd, hDiv⟩
    have hwHi : w < 1200000000000000000000000000 := hwBound.trans (by decide)
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_seventh_multipliers hP E hm4 he4 hb hCoreP hwP hwOutC (hwCoreSupport hNoSource) hwHi
    have hwCore := seventh_core_cases hb hd ha hEq (huFloor.trans_lt (huv.trans hvw)) hwHi (hP w hwP).1
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hwCore, hwFloor, hwBound⟩, Or.inl hwCore⟩

/-- Sizes of the two bounded eighth candidate sets. -/
theorem twelve_eighth_candidate_counts :
    (twelveEighthCandidates 57541523965341613).card = 325 ∧
      (twelveEighthCandidates 57541523968855453).card = 314 := by
  constructor <;> decide +kernel

private def outerEighthBand (b : ℕ) : Finset ℕ :=
  (twelveEighthCandidates b).filter (fun w => 600000000000000000000000000 ≤ w)

private theorem split_eighth_candidates (b : ℕ) :
    twelveEighthCandidates b = tenEighthCandidates b ∪ outerEighthBand b := by
  ext w
  simp only [outerEighthBand, twelveEighthCandidates, tenEighthCandidates,
    Finset.mem_filter, Finset.mem_union]
  constructor
  · intro hw
    by_cases hOld : w < 600000000000000000000000000
    · exact Or.inl ⟨hw.1, hw.2.1, hOld⟩
    · exact Or.inr ⟨hw, le_of_not_gt hOld⟩
  · rintro (⟨hw, hFloor, hOld⟩ | ⟨hw, _⟩)
    · exact ⟨hw, hFloor, hOld.trans (by decide)⟩
    · exact hw

private def outerAdditions (b : ℕ) : Finset ℕ :=
  if b = 57541523965341613 then ∅ else {642464702228326085603390431, 934494112332110669968572343}

private theorem outer_new_values {b : ℕ} (hb : b ∈ partners) :
    outerEighthBand b \ eighthEarlierCandidates b = outerAdditions b := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

/-- Eighth candidates absent from the earlier lists, for the two partners. -/
def twelveEighthAdditions (b : ℕ) : Finset ℕ :=
  if b = 57541523965341613 then tenEighthAdditions
  else insert 642464702228326085603390431 (insert 934494112332110669968572343 tenEighthAdditions)

/-- The larger window adds three values in the first profile and five in the second. -/
theorem twelve_eighth_new_values {b : ℕ} (hb : b ∈ partners) :
    twelveEighthCandidates b \ eighthEarlierCandidates b = twelveEighthAdditions b := by
  rw [split_eighth_candidates, Finset.union_sdiff_distrib,
    ten_eighth_new_values hb, outer_new_values hb]
  by_cases h : b = 57541523965341613
  · simp [twelveEighthAdditions, outerAdditions, h]
  · simp only [twelveEighthAdditions, outerAdditions, if_neg h,
      Finset.union_insert, Finset.union_singleton]

theorem twelve_eighth_candidate_subset {b : ℕ} (hb : b ∈ partners) :
    twelveEighthCandidates b ⊆ eighthEarlierCandidates b ∪ twelveEighthAdditions b := by
  intro w hw
  by_cases hOld : w ∈ eighthEarlierCandidates b
  · exact Finset.mem_union_left _ hOld
  · apply Finset.mem_union_right (eighthEarlierCandidates b)
    rw [← twelve_eighth_new_values hb]
    exact Finset.mem_sdiff.mpr ⟨hw, hOld⟩

end OMA.Erdos1052Z11TwelveEighthCandidates
