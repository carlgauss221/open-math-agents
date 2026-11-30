import Erdos1052Z11LargeSupportIndexCatalogs
import Erdos1052Z11FiveLargeElevenWindowCounts

namespace OMA.Erdos1052Z11SupportIndexPairCounting

open scoped BigOperators
open OMA.Erdos1052Z11LargeSupportIndexCatalogs (restrictHalfIndexPairs)
open OMA.Erdos1052Z11FiveLargeElevenWindowCounts (filtered_list_card)

private def rowLower (binaryLowerIndex : ℕ → ℕ) (s : ℕ) : ℕ :=
  max ((15051 * (s - 1161) + 104139) / 104140)
    ((15051 * binaryLowerIndex s + 104139) / 104140)

private def rowUpper (offset elevenLimit s : ℕ) : ℕ :=
  min ((180618 * s + offset + 104138) / 104139) ((elevenLimit + 1) / 2)

/-- Sum the number of admissible eleven indices for each binary index. -/
def countPairRows (binary eleven : List ℕ) (offset elevenLimit : ℕ)
    (binaryLowerIndex : ℕ → ℕ) : ℕ :=
  (binary.map fun s =>
    let lo := rowLower binaryLowerIndex s
    let hi := rowUpper offset elevenLimit s
    (eleven.filter (fun t => decide (lo ≤ t ∧ t < hi))).length).sum

theorem count_pair_rows_append (xs ys eleven : List ℕ) (offset elevenLimit : ℕ)
    (binaryLowerIndex : ℕ → ℕ) :
    countPairRows (xs ++ ys) eleven offset elevenLimit binaryLowerIndex =
      countPairRows xs eleven offset elevenLimit binaryLowerIndex +
        countPairRows ys eleven offset elevenLimit binaryLowerIndex := by
  simp only [countPairRows, List.map_append, List.sum_append]

theorem count_pair_rows_take_drop (binary eleven : List ℕ) (offset elevenLimit : ℕ)
    (binaryLowerIndex : ℕ → ℕ) (takeCount : ℕ) :
    countPairRows binary eleven offset elevenLimit binaryLowerIndex =
      countPairRows (binary.take takeCount) eleven offset elevenLimit binaryLowerIndex +
        countPairRows (binary.drop takeCount) eleven offset elevenLimit binaryLowerIndex := by
  simpa only [List.take_append_drop] using
    count_pair_rows_append (binary.take takeCount) (binary.drop takeCount) eleven
      offset elevenLimit binaryLowerIndex

private theorem row_bounds_iff (offset elevenLimit s t : ℕ) (binaryLowerIndex : ℕ → ℕ) :
    rowLower binaryLowerIndex s ≤ t ∧ t < rowUpper offset elevenLimit s ↔
      (15051 * (s - 1161) ≤ 104140 * t ∧ 104139 * t < 180618 * s + offset) ∧
        (2 * t < elevenLimit ∧ 15051 * binaryLowerIndex s ≤ 104140 * t) := by
  unfold rowLower rowUpper
  rw [max_le_iff, lt_min_iff]
  omega

private theorem card_filtered_product (B E : Finset ℕ) (pred : ℕ × ℕ → Prop) [DecidablePred pred] :
    ((B ×ˢ E).filter pred).card = ∑ s ∈ B, (E.filter (fun t => pred (s,t))).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

/-- The pair counts can be computed on lists of the two certified catalogs. -/
theorem restricted_pair_card_eq_count {B E : Finset ℕ} {bs es : List ℕ}
    (hb : bs.toFinset = B) (he : es.toFinset = E) (hbNodup : bs.Nodup) (heNodup : es.Nodup)
    (offset elevenLimit : ℕ) (binaryLowerIndex : ℕ → ℕ) :
    (restrictHalfIndexPairs ((B ×ˢ E).filter fun st =>
      15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧ 104139 * st.2 < 180618 * st.1 + offset)
      elevenLimit binaryLowerIndex).card = countPairRows bs es offset elevenLimit binaryLowerIndex := by
  let pred (st : ℕ × ℕ) : Prop :=
    rowLower binaryLowerIndex st.1 ≤ st.2 ∧ st.2 < rowUpper offset elevenLimit st.1
  let : DecidablePred pred := fun st => inferInstanceAs
    (Decidable (rowLower binaryLowerIndex st.1 ≤ st.2 ∧ st.2 < rowUpper offset elevenLimit st.1))
  have hSet : restrictHalfIndexPairs ((B ×ˢ E).filter fun st =>
      15051 * (st.1 - 1161) ≤ 104140 * st.2 ∧ 104139 * st.2 < 180618 * st.1 + offset)
      elevenLimit binaryLowerIndex = (B ×ˢ E).filter pred := by
    ext st
    simp only [restrictHalfIndexPairs, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hMem,hOld⟩,hExtra⟩
      exact ⟨hMem, (row_bounds_iff offset elevenLimit st.1 st.2 binaryLowerIndex).mpr ⟨hOld,hExtra⟩⟩
    · rintro ⟨hMem,hPred⟩
      obtain ⟨hOld,hExtra⟩ := (row_bounds_iff offset elevenLimit st.1 st.2 binaryLowerIndex).mp hPred
      exact ⟨⟨hMem,hOld⟩,hExtra⟩
  calc
    _ = ((B ×ˢ E).filter pred).card := congrArg Finset.card hSet
    _ = ∑ s ∈ B, (E.filter fun t => pred (s,t)).card := card_filtered_product B E pred
    _ = _ := by
      rw [← hb, ← he, countPairRows, ← List.sum_toFinset _ hbNodup]
      apply Finset.sum_congr rfl
      intro s _
      exact filtered_list_card heNodup (fun t => pred (s,t))

#print axioms restricted_pair_card_eq_count

end OMA.Erdos1052Z11SupportIndexPairCounting
