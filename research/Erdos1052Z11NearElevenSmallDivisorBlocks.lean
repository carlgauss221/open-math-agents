import Erdos1052Z11NearElevenSmallDivisorCheck
import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NearElevenSmallDivisorBlocks

open OMA.Erdos1052Z11NearElevenSmallDivisorCheck (elevenSmallDivisorRowCheck)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- Check the arithmetic and its declared index interval. -/
private def rowInIntervalCheckWith (check : ℕ × ℕ → Bool) (lo hi : ℕ) (row : ℕ × ℕ) : Bool :=
  decide (lo ≤ row.1 ∧ row.1 < hi) && check row

def rowInIntervalCheck (lo hi : ℕ) (row : ℕ × ℕ) : Bool :=
  rowInIntervalCheckWith elevenSmallDivisorRowCheck lo hi row

/-- Compare adjacent indices, starting after the supplied lower value. -/
def rowIndicesIncreasingFrom : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | prev, row :: rows =>
    decide (prev < row.1) && rowIndicesIncreasingFrom row.1 rows

private theorem increasing_from_sound {prev : ℕ} {rows : List (ℕ × ℕ)}
    (h : rowIndicesIncreasingFrom prev rows = true) :
    (∀ row ∈ rows, prev < row.1) ∧ rows.Pairwise (fun a b => a.1 < b.1) := by
  induction rows generalizing prev with
  | nil => simp
  | cons row remain ih =>
    change (decide (prev < row.1) && rowIndicesIncreasingFrom row.1 remain) = true at h
    obtain ⟨hFirst,hRest⟩ := Bool.and_eq_true_iff.mp h
    have hPrev : prev < row.1 := of_decide_eq_true hFirst
    obtain ⟨hLater,hPair⟩ := ih hRest
    refine ⟨?_, List.pairwise_cons.mpr ⟨hLater,hPair⟩⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hPrev
    · exact hPrev.trans (hLater r hr)

/-- A certified table of distinct half-indices, with one small divisor in each row. -/
structure DivisorBlock (lo hi count : ℕ)
    (check : ℕ × ℕ → Bool := elevenSmallDivisorRowCheck) where
  rows : List (ℕ × ℕ)
  checked : ∀ row ∈ rows, lo ≤ row.1 ∧ row.1 < hi ∧ check row = true
  ordered : rows.Pairwise (fun a b => a.1 < b.1)
  length_eq : rows.length = count

/-- Turn exact Boolean checks into a certified divisor table. -/
def DivisorBlock.ofChecks {lo hi count : ℕ} {check : ℕ × ℕ → Bool} (rows : List (ℕ × ℕ))
    (hCheck : rows.all (rowInIntervalCheckWith check lo hi) = true)
    (hOrdered : rowIndicesIncreasingFrom 0 rows = true)
    (hLength : rows.length = count) : DivisorBlock lo hi count check where
  rows := rows
  checked := by
    intro row hRow
    obtain ⟨hRange,hArith⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hCheck row hRow)
    obtain ⟨hLo,hHi⟩ := of_decide_eq_true hRange
    exact ⟨hLo,hHi,hArith⟩
  ordered := (increasing_from_sound hOrdered).2
  length_eq := hLength

/-- Join adjacent intervals without evaluating the previously checked rows. -/
def DivisorBlock.append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (left : DivisorBlock lo mid m check) (right : DivisorBlock mid hi n check)
    (hLeft : lo ≤ mid) (hRight : mid ≤ hi) : DivisorBlock lo hi (m + n) check where
  rows := left.rows ++ right.rows
  checked := by
    intro row hRow
    rcases List.mem_append.mp hRow with hL | hR
    · obtain ⟨hLo,hMid,hTest⟩ := left.checked row hL
      exact ⟨hLo,hMid.trans_le hRight,hTest⟩
    · obtain ⟨hMid,hHi,hTest⟩ := right.checked row hR
      exact ⟨hLeft.trans hMid,hHi,hTest⟩
  ordered := List.pairwise_append.mpr ⟨left.ordered,right.ordered,
    fun a ha b hb => (left.checked a ha).2.1.trans_le (right.checked b hb).1⟩
  length_eq := by rw [List.length_append,left.length_eq,right.length_eq]

/-- The half-indices with checked witnesses in this block. -/
def DivisorBlock.indices {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) : List ℕ :=
  block.rows.map Prod.fst

theorem DivisorBlock.indices_length {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) :
    block.indices.length = count := by
  simpa only [DivisorBlock.indices, List.length_map] using block.length_eq

theorem DivisorBlock.indices_nodup {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) :
    block.indices.Nodup :=
  List.pairwise_map.mpr (block.ordered.imp ne_of_lt)

#print axioms DivisorBlock.ofChecks
#print axioms DivisorBlock.append
#print axioms DivisorBlock.indices_nodup

end OMA.Erdos1052Z11NearElevenSmallDivisorBlocks
