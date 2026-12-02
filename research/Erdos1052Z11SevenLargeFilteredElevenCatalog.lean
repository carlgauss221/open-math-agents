import Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenLargeFilteredElevenCatalog

open OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty
  (sevenLargeElevenPrimeIndicesAtTwenty seven_large_eleven_prime_indices_at_twenty_card)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog (nearSevenLargeElevenPrimeIndices)
open OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
  (elevenSurvivors61390 additionalElevenSurvivors61390 additional_eleven_survivor_range)
open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445)
open OMA.Erdos1052Z11ElevenHalfDivisorsAbove1e11 (furtherElevenExcluded furtherElevenWitnessRows)
open OMA.Erdos1052Z11ElevenHalfIndex62317Tail (elevenHalfTailSurvivors62317)
open OMA.Erdos1052Z11ElevenHalfIndex69679Tail
  (elevenHalfTailSurvivors69679 eleven_half_tail_lower69679)
open private additionalList additional_list_nodup augmented_eleven_upper
  from Erdos1052Z11SixLargeElevenHalfIndexCounts

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

/-- The published list of possible prime half-indices restricted by a bound
on the full eleven exponent. -/
def elevenHalfIndicesUpTo (cap : ℕ) : Finset ℕ :=
  sevenLargeElevenPrimeIndicesAtTwenty.filter fun t => 2 * t ≤ cap

theorem mem_eleven_half_indices_up_to {cap t : ℕ} :
    t ∈ elevenHalfIndicesUpTo cap ↔
      t ∈ sevenLargeElevenPrimeIndicesAtTwenty ∧ 2 * t ≤ cap := by
  rw [elevenHalfIndicesUpTo, Finset.mem_filter]

private theorem excluded_index_lt_20538 {t : ℕ} (ht : t ∈ furtherElevenExcluded) :
    t < 20538 := by
  rw [furtherElevenExcluded] at ht
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  have hCheck : (furtherElevenWitnessRows.all fun r => decide (r.1 < 20538)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck row hRow)

private theorem filtered_list_to_finset_card {xs : List ℕ} (hNodup : xs.Nodup) (cap : ℕ) :
    (xs.toFinset.filter fun t => cap < 2 * t).card =
      (xs.filter fun t => decide (cap < 2 * t)).length := by
  simpa only [List.toFinset_filter, decide_eq_true_eq] using
    List.toFinset_card_of_nodup (hNodup.filter (fun t => decide (cap < 2 * t)))

private theorem filter_discarded_prefix {F₀ F₁ F₂ F₃ R : Finset ℕ}
    {p : ℕ → Prop} [DecidablePred p] (hOld : ∀ t ∈ F₀, ¬ p t) (hRemoved : ∀ t ∈ R, ¬ p t) :
    ((((F₀ ∪ F₁) \ R) ∪ F₂) ∪ F₃).filter p =
      (F₁.filter p ∪ F₂.filter p) ∪ F₃.filter p := by
  ext t
  specialize hOld t
  specialize hRemoved t
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- Above the old catalog and the nine exclusions, only the disjoint
extension tails can contribute indices beyond the cutoff. -/
private theorem filtered_card_from_tails {cap : ℕ} (hCap : 41076 ≤ cap) :
    (elevenHalfIndicesUpTo cap).card = 2937 -
      ((additionalList.filter fun t => decide (cap < 2 * t)).length +
        (elevenHalfTailSurvivors62317.filter fun t => decide (cap < 2 * t)).length +
        (elevenHalfTailSurvivors69679.filter fun t => decide (cap < 2 * t)).length) := by
  let A := additionalElevenSurvivors61390.filter (fun t => cap < 2 * t)
  let B := elevenHalfTailSurvivors62317.toFinset.filter (fun t => cap < 2 * t)
  let C := elevenHalfTailSurvivors69679.toFinset.filter (fun t => cap < 2 * t)
  have hFilter : (sevenLargeElevenPrimeIndicesAtTwenty.filter fun t => cap < 2 * t) =
      (A ∪ B) ∪ C := by
    unfold sevenLargeElevenPrimeIndicesAtTwenty nearSevenLargeElevenPrimeIndices elevenSurvivors61390
    exact filter_discarded_prefix
      (F₀ := insert 191 (insert 193 elevenSurvivors19445))
      (F₁ := additionalElevenSurvivors61390) (R := furtherElevenExcluded)
      (F₂ := elevenHalfTailSurvivors62317.toFinset)
      (F₃ := elevenHalfTailSurvivors69679.toFinset) (p := fun t => cap < 2 * t)
      (fun t ht => by have ht' := augmented_eleven_upper ht; omega)
      (fun t ht => by have ht' := excluded_index_lt_20538 ht; omega)
  have hAUpper (t : ℕ) (ht : t ∈ A) : t < 61390 :=
    (additional_eleven_survivor_range (Finset.mem_filter.mp ht).1).2
  have hBCheck : (elevenHalfTailSurvivors62317.all fun t =>
      decide (61390 ≤ t ∧ t ≤ 62317)) = true := by decide +kernel
  have hBRange (t : ℕ) (ht : t ∈ B) : 61390 ≤ t ∧ t ≤ 62317 :=
    of_decide_eq_true (List.all_eq_true.mp hBCheck t
      (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1))
  have hCLower (t : ℕ) (ht : t ∈ C) : 62318 ≤ t :=
    eleven_half_tail_lower69679 (List.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun t htA htB =>
    (hAUpper t htA).not_ge (hBRange t htB).1
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun t htAB htC => by
    have htLower := hCLower t htC
    rcases Finset.mem_union.mp htAB with htA | htB
    · have htUpper := hAUpper t htA
      omega
    · have htUpper := (hBRange t htB).2
      omega
  have hACard : A.card = (additionalList.filter fun t => decide (cap < 2 * t)).length :=
    filtered_list_to_finset_card additional_list_nodup cap
  have hBCard : B.card =
      (elevenHalfTailSurvivors62317.filter fun t => decide (cap < 2 * t)).length :=
    filtered_list_to_finset_card (xs := elevenHalfTailSurvivors62317) (by decide +kernel) cap
  have hCOrder : elevenHalfTailSurvivors69679.IsChain (· < ·) := by decide +kernel
  have hCCard : C.card =
      (elevenHalfTailSurvivors69679.filter fun t => decide (cap < 2 * t)).length :=
    filtered_list_to_finset_card ((List.isChain_iff_pairwise.mp hCOrder).imp Nat.ne_of_lt) cap
  have hPartition := Finset.card_filter_add_card_filter_not
    (s := sevenLargeElevenPrimeIndicesAtTwenty) (fun t => 2 * t ≤ cap)
  simp only [not_le] at hPartition
  change (elevenHalfIndicesUpTo cap).card +
    (sevenLargeElevenPrimeIndicesAtTwenty.filter fun t => cap < 2 * t).card =
      sevenLargeElevenPrimeIndicesAtTwenty.card at hPartition
  rw [hFilter, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB,
    hACard, hBCard, hCCard, seven_large_eleven_prime_indices_at_twenty_card] at hPartition
  exact Nat.eq_sub_of_add_eq hPartition

theorem eleven_half_indices_up_to_card_74290 :
    (elevenHalfIndicesUpTo 74290).card = 1559 := by
  exact (filtered_card_from_tails (cap := 74290) (by decide)).trans (by decide +kernel)

theorem eleven_half_indices_up_to_card_111350 :
    (elevenHalfIndicesUpTo 111350).card = 2366 := by
  exact (filtered_card_from_tails (cap := 111350) (by decide)).trans (by decide +kernel)

theorem eleven_half_indices_up_to_card_129878 :
    (elevenHalfIndicesUpTo 129878).card = 2742 := by
  exact (filtered_card_from_tails (cap := 129878) (by decide)).trans (by decide +kernel)

theorem eleven_half_indices_up_to_card_139142 :
    (elevenHalfIndicesUpTo 139142).card = 2935 := by
  exact (filtered_card_from_tails (cap := 139142) (by decide)).trans (by decide +kernel)

theorem eleven_half_indices_up_to_card_73554 :
    (elevenHalfIndicesUpTo 73554).card = 1543 := by
  exact (filtered_card_from_tails (cap := 73554) (by decide)).trans (by decide +kernel)

theorem eleven_half_indices_up_to_card_110242 :
    (elevenHalfIndicesUpTo 110242).card = 2343 := by
  exact (filtered_card_from_tails (cap := 110242) (by decide)).trans (by decide +kernel)

theorem eleven_half_indices_up_to_card_128586 :
    (elevenHalfIndicesUpTo 128586).card = 2717 := by
  exact (filtered_card_from_tails (cap := 128586) (by decide)).trans (by decide +kernel)

theorem eleven_half_indices_up_to_card_137762 :
    (elevenHalfIndicesUpTo 137762).card = 2900 := by
  exact (filtered_card_from_tails (cap := 137762) (by decide)).trans (by decide +kernel)

#print axioms mem_eleven_half_indices_up_to
#print axioms eleven_half_indices_up_to_card_74290
#print axioms eleven_half_indices_up_to_card_111350
#print axioms eleven_half_indices_up_to_card_129878
#print axioms eleven_half_indices_up_to_card_139142
#print axioms eleven_half_indices_up_to_card_73554
#print axioms eleven_half_indices_up_to_card_110242
#print axioms eleven_half_indices_up_to_card_128586
#print axioms eleven_half_indices_up_to_card_137762

end OMA.Erdos1052Z11SevenLargeFilteredElevenCatalog
