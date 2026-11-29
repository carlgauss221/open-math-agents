import Erdos1052Z11ShortFourthExterior
import Erdos1052Z11SingleExteriorGapData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthPrefixGapSieve

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private free from Erdos1052Z11Core45FarSieveData
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

private def coreWeight (b : ℕ) : ℚ :=
  ((coreProducts b).1 : ℚ) / ((coreProducts b).2 : ℚ)

private theorem core_weight_eq {b : ℕ} (hb : b ∈ partners) :
    coreWeight b = ∏ x ∈ coreWith2179742219647188991 b, W x := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

section
open private candidateList from Erdos1052Z11Core45FarSieveTable

private def firstList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun p => decide (p < 90000000000000000000))
end

open private candidateList from Erdos1052Z11SecondCoreSieve

private def secondList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun q => decide (q < 100000000000000000000))

private def thirdList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun r => decide (r < 130000000000000000000))

private def fourthList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun s => decide (70243201813508792023 < s ∧ s < 648147725985517666303))

private def disjointSuccessors (b p q r s : ℕ) : Prop :=
  ∀ c ∈ free b, ∀ x ∈ ({p, q, r, s} : Finset ℕ), ∀ y ∈ ({p, q, r, s} : Finset ℕ),
    c ∣ x + 1 → c ∣ y + 1 → x = y

private instance (b p q r s : ℕ) : Decidable (disjointSuccessors b p q r s) := by
  unfold disjointSuccessors
  infer_instance

private def gap (b p q r s : ℕ) : Prop :=
  2 ≤ coreWeight b * W p * W q * W r * W s ∨
    seedRatio 382 78 * coreWeight b * W p * W q * W r * W s ≤ 2 - 12 / (10 : ℚ) ^ 23

private instance (b p q r s : ℕ) : Decidable (gap b p q r s) := by
  unfold gap
  infer_instance

private def row (b p : ℕ) : Bool :=
  (secondList b).all fun q =>
    if compatible b p q then
      (thirdList b).all fun r =>
        if q < r then
          (fourthList b).all fun s =>
            if r < s ∧ disjointSuccessors b p q r s then decide (gap b p q r s) else true
        else true
    else true

private theorem row_checked {b : ℕ} (hb : b ∈ partners) (i : Fin (firstList b).length) :
    row b ((firstList b).get i) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  all_goals fin_cases i <;> decide +kernel

/-- Each ordered, source-compatible prefix in the small window either already
reaches abundance two or falls below it by the indicated margin. -/
theorem fourth_prefix_gap {b p q r s : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (hqr : q < r) (hrs : r < s)
    (hpHi : p < 90000000000000000000) (hqHi : q < 100000000000000000000)
    (hrHi : r < 130000000000000000000) (hsHi : s < 648147725985517666303)
    (hDisjoint : ∀ c ∈ free b, ∀ x ∈ ({p, q, r, s} : Finset ℕ), ∀ y ∈ ({p, q, r, s} : Finset ℕ),
      c ∣ x + 1 → c ∣ y + 1 → x = y) :
    2 ≤ (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s ∨
      seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s ≤
        2 - 12 / (10 : ℚ) ^ 23 := by
  obtain ⟨hPairCases, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProduct, hCompatible⟩ := Finset.mem_filter.mp hPairCases
  obtain ⟨hpFar, hqSecond⟩ := Finset.mem_product.mp hProduct
  obtain ⟨hsSecond, hsLo, _⟩ := Finset.mem_filter.mp hsList
  have hp : p ∈ firstList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hpFar, decide_eq_true hpHi⟩
  have hq : q ∈ secondList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hqSecond, decide_eq_true hqHi⟩
  have hr : r ∈ thirdList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hrList, decide_eq_true hrHi⟩
  have hs : s ∈ fourthList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hsSecond, decide_eq_true ⟨hsLo, hsHi⟩⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  have hqRow := List.all_eq_true.mp (row_checked hb i) q hq
  rw [if_pos hCompatible] at hqRow
  have hrRow := List.all_eq_true.mp hqRow r hr
  rw [if_pos hqr] at hrRow
  have hsCell := List.all_eq_true.mp hrRow s hs
  have hDisjoint' : disjointSuccessors b ((firstList b).get i) q r s := hDisjoint
  rw [if_pos ⟨hrs, hDisjoint'⟩] at hsCell
  have hGap : gap b ((firstList b).get i) q r s := of_decide_eq_true hsCell
  simpa only [gap, core_weight_eq hb] using hGap

end OMA.Erdos1052Z11FourthPrefixGapSieve
