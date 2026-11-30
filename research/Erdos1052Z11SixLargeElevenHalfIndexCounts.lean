import Erdos1052Z11ElevenHalfIndex61390Data
import Erdos1052Z11FiveLargeElevenHalfIndexSieve

namespace OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve

open OMA.Erdos1052Z11FiveLargeElevenHalfIndexSieve (elevenSurvivors19445 eleven_survivor_counts)
open OMA.Erdos1052Z11NearSixteenElevenHalfIndexSieve (nearSixteenElevenSurvivors)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

/-- The surviving half-indices in the added interval from 19445 to 61390. -/
def additionalElevenSurvivors61390 : Finset ℕ :=
  ((List.range 14).flatMap extraElevenSurvivorBlock).toFinset

/-- The uniform catalog includes the two short half-indices. -/
def elevenSurvivors61390 : Finset ℕ :=
  insert 191 (insert 193 elevenSurvivors19445) ∪ additionalElevenSurvivors61390

/-- The same catalog restricted to the far-profile cutoff. -/
def farElevenSurvivors60701 : Finset ℕ :=
  elevenSurvivors61390.filter (fun t => t < 60701)

theorem mem_additionalElevenSurvivors61390 {t : ℕ} :
    t ∈ additionalElevenSurvivors61390 ↔ ∃ block < 14, t ∈ extraElevenSurvivorBlock block := by
  simp only [additionalElevenSurvivors61390, List.mem_toFinset, List.mem_flatMap, List.mem_range]

theorem mem_elevenSurvivors61390 {t : ℕ} :
    t ∈ elevenSurvivors61390 ↔
      t = 191 ∨ t = 193 ∨ t ∈ elevenSurvivors19445 ∨ t ∈ additionalElevenSurvivors61390 := by
  simp only [elevenSurvivors61390, Finset.mem_union, Finset.mem_insert, or_assoc]

theorem mem_farElevenSurvivors60701 {t : ℕ} :
    t ∈ farElevenSurvivors60701 ↔
      (t = 191 ∨ t = 193 ∨ t ∈ elevenSurvivors19445 ∨ t ∈ additionalElevenSurvivors61390) ∧ t < 60701 := by
  rw [farElevenSurvivors60701, Finset.mem_filter, mem_elevenSurvivors61390]

private abbrev additionalList : List ℕ := (List.range 14).flatMap extraElevenSurvivorBlock

private theorem additional_list_chain : additionalList.IsChain (· < ·) := by
  decide +kernel

private theorem additional_list_nodup : additionalList.Nodup :=
  (List.isChain_iff_pairwise.mp additional_list_chain).imp Nat.ne_of_lt

private theorem additional_list_range_check :
    (additionalList.all fun t => decide (19445 ≤ t ∧ t < 61390)) = true := by
  decide +kernel

theorem additional_eleven_survivor_range {t : ℕ} (ht : t ∈ additionalElevenSurvivors61390) :
    19445 ≤ t ∧ t < 61390 :=
  of_decide_eq_true (List.all_eq_true.mp additional_list_range_check t (List.mem_toFinset.mp ht))

private theorem additional_eleven_card : additionalElevenSurvivors61390.card = 1798 :=
  (List.toFinset_card_of_nodup additional_list_nodup).trans (by decide +kernel)

private theorem additional_far_eleven_card :
    (additionalElevenSurvivors61390.filter (fun t => t < 60701)).card = 1775 := by
  let xs := additionalList.filter (fun t => decide (t < 60701))
  have hNodup : xs.Nodup := additional_list_nodup.filter _
  have hLength : xs.length = 1775 := by decide +kernel
  have hCard : xs.toFinset.card = 1775 := (List.toFinset_card_of_nodup hNodup).trans hLength
  change (additionalList.toFinset.filter (fun t => t < 60701)).card = 1775
  simpa only [xs, List.toFinset_filter, decide_eq_true_eq] using hCard

private theorem legacy_eleven_range {t : ℕ} (ht : t ∈ elevenSurvivors19445) :
    419 ≤ t ∧ t < 19445 := by
  obtain ⟨htNear, htUpper⟩ : t ∈ nearSixteenElevenSurvivors ∧ t < 19445 :=
    Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1
  rw [nearSixteenElevenSurvivors] at htNear
  refine ⟨?_, htUpper⟩
  rcases Finset.mem_union.mp htNear with htLow | htHigh
  · exact (by decide +kernel : ∀ u ∈ elevenSurvivors, 419 ≤ u) t htLow
  · have htIco := (Finset.mem_filter.mp (Finset.mem_sdiff.mp htHigh).1).1
    exact (by decide : 419 ≤ 1382).trans (Finset.mem_Ico.mp htIco).1

private theorem augmented_eleven_upper {t : ℕ} (ht : t ∈ insert 191 (insert 193 elevenSurvivors19445)) :
    t < 19445 := by
  simp only [Finset.mem_insert] at ht
  rcases ht with rfl | rfl | ht
  · decide
  · decide
  · exact (legacy_eleven_range ht).2

private theorem augmented_eleven_card : (insert 191 (insert 193 elevenSurvivors19445)).card = 811 := by
  have hNo191 : 191 ∉ elevenSurvivors19445 := fun h => (by decide : ¬ 419 ≤ 191) (legacy_eleven_range h).1
  have hNo193 : 193 ∉ elevenSurvivors19445 := fun h => (by decide : ¬ 419 ≤ 193) (legacy_eleven_range h).1
  have hFirst : 191 ∉ insert 193 elevenSurvivors19445 := fun h =>
    (Finset.mem_insert.mp h).elim (by decide) hNo191
  rw [Finset.card_insert_of_notMem hFirst, Finset.card_insert_of_notMem hNo193, eleven_survivor_counts.1]

/-- The uniform and far-profile catalogs have 2609 and 2586 entries. -/
theorem eleven_survivor_counts_61390 :
    elevenSurvivors61390.card = 2609 ∧ farElevenSurvivors60701.card = 2586 := by
  let old := insert 191 (insert 193 elevenSurvivors19445)
  have hDisjoint : Disjoint old additionalElevenSurvivors61390 :=
    Finset.disjoint_left.mpr fun _ htOld htNew =>
      (augmented_eleven_upper htOld).not_ge (additional_eleven_survivor_range htNew).1
  have hOldFilter : old.filter (fun t => t < 60701) = old :=
    Finset.Subset.antisymm (Finset.filter_subset _ _) fun t ht =>
      Finset.mem_filter.mpr ⟨ht, (augmented_eleven_upper ht).trans (by decide)⟩
  have hFarDisjoint : Disjoint old (additionalElevenSurvivors61390.filter (fun t => t < 60701)) :=
    Finset.disjoint_left.mpr fun _ htOld htNew =>
      Finset.disjoint_left.mp hDisjoint htOld (Finset.mem_filter.mp htNew).1
  constructor
  · change (old ∪ additionalElevenSurvivors61390).card = 2609
    rw [Finset.card_union_of_disjoint hDisjoint, augmented_eleven_card, additional_eleven_card]
  · change ((old ∪ additionalElevenSurvivors61390).filter (fun t => t < 60701)).card = 2586
    rw [Finset.filter_union, hOldFilter, Finset.card_union_of_disjoint hFarDisjoint,
      augmented_eleven_card, additional_far_eleven_card]

#print axioms eleven_survivor_counts_61390
#print axioms mem_additionalElevenSurvivors61390
#print axioms mem_elevenSurvivors61390
#print axioms mem_farElevenSurvivors60701

end OMA.Erdos1052Z11SixLargeElevenHalfIndexSieve
