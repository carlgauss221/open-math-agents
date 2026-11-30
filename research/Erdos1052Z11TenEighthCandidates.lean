import Erdos1052Z11EighthSupplyingCases

/-!
An eighth exterior prime below the cutoff for the ten-exterior case
comes from a successor supported in the core or from a listed earlier prime.
-/

namespace OMA.Erdos1052Z11TenEighthCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeventhCoreMultiplier (shape_in_seventh_multipliers)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates seventh_core_cases)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthEarlierCandidates eighthSourcePairs)

set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

/-- The minimum listed seventh exterior prime, for each partner. -/
def tenEighthFloor (b : ℕ) : ℕ :=
  if b = 57541523965341613 then 202913604079687311403 else 222800780807521697791

/-- Candidates for the eighth exterior prime below the ten-exterior cutoff. -/
def tenEighthCandidates (b : ℕ) : Finset ℕ :=
  (seventhCoreCandidates b ∪ (eighthSourcePairs b).image Prod.snd).filter
    (fun w => tenEighthFloor b < w ∧ w < 600000000000000000000000000)

private theorem seventh_floor {b v : ℕ} (hb : b ∈ partners) (hv : v ∈ seventhCandidates b) :
    tenEighthFloor b ≤ v := by
  have hCoreCheck : ∀ b ∈ partners, ∀ v ∈ seventhCoreCandidates b, tenEighthFloor b ≤ v := by
    decide +kernel
  have hSourceCheck : ∀ b ∈ partners, ∀ dv ∈ seventhSourcePairs b, tenEighthFloor b ≤ dv.2 := by
    decide +kernel
  rcases Finset.mem_union.mp hv with hCore | hSource
  · exact hCoreCheck b hb v hCore
  · obtain ⟨dv, hdv, rfl⟩ := Finset.mem_image.mp hSource
    exact hSourceCheck b hb dv hdv

/-- Classify the eighth exterior prime with its core or earlier-prime support. -/
theorem ten_eighth_candidates_of_support {m e b p q r s t u v w : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hwP : w ∈ P)
    (hwOut : w ∉ insert v (insert u (insert t (insert s (insert r (insert q
      (insert p (coreWith2179742219647188991 b))))))))
    (hvList : v ∈ seventhCandidates b) (huFloor : seventhCoreFloor b ≤ u)
    (huv : u < v) (hvw : v < w) (hwBound : w < 600000000000000000000000000)
    (hwCoreSupport : (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ¬ d ∣ w + 1) →
      ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 → d ∈ coreWith2179742219647188991 b)
    (hwSupplying : ∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1 →
      (d, w) ∈ eighthSourcePairs b) :
    w ∈ tenEighthCandidates b ∧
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
theorem ten_eighth_candidate_counts :
    (tenEighthCandidates 57541523965341613).card = 294 ∧
      (tenEighthCandidates 57541523968855453).card = 285 := by
  constructor <;> decide +kernel

/-- Eighth candidates that were absent from the preceding lists. -/
def tenEighthAdditions : Finset ℕ :=
  {809135113457220315153253, 35882288079037889932866343, 574116616797314831217249463}

/-- The bounded eighth set adds exactly three values for either partner. -/
theorem ten_eighth_new_values {b : ℕ} (hb : b ∈ partners) :
    tenEighthCandidates b \ eighthEarlierCandidates b = tenEighthAdditions := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

theorem ten_eighth_candidate_subset {b : ℕ} (hb : b ∈ partners) :
    tenEighthCandidates b ⊆ eighthEarlierCandidates b ∪ tenEighthAdditions := by
  intro w hw
  by_cases hOld : w ∈ eighthEarlierCandidates b
  · exact Finset.mem_union_left _ hOld
  · apply Finset.mem_union_right (eighthEarlierCandidates b)
    rw [← ten_eighth_new_values hb]
    exact Finset.mem_sdiff.mpr ⟨hw, hOld⟩

end OMA.Erdos1052Z11TenEighthCandidates
