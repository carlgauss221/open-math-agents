import Erdos1052Z11NearExactTwelveSeventhSourceCacheData
import Erdos1052Z11NearExactTwelveSeventhSourceCacheSoloData
import Erdos1052Z11NearExactTwelveSeventhSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache

open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawGcdSourceWindow)
open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates
open private mixedSourceFactors passesSeventhSourceSieve from Erdos1052Z11NearExactTwelveSeventhSourceCandidates

private def soloCatalog (d : ℕ) : Finset ℕ :=
  ((rawGcdSourceWindow 34 10 seventhSourceCap d seventhSourceFloor (seventhSourceCap - 1)).filter
    fun x => decide (passesSeventhSourceSieve x)).toFinset

private def mixedRawCatalog (b c d : ℕ) : List ℕ :=
  (mixedSourceFactors b c).flatMap fun f =>
    rawGcdSourceWindow 4 2 seventhSourceCap (d * f) seventhSourceFloor (seventhSourceCap - 1)

def seventhSourceCacheSoloRowCheck (row : ℕ × List ℕ) : Bool :=
  decide (row.2.toFinset = soloCatalog row.1)

def seventhSourceCacheSoloGroupCheck (start count : ℕ) : Bool :=
  ((seventhSourceCacheSoloRows.drop start).take count).all seventhSourceCacheSoloRowCheck

/-- Reuse an established simple-source row when the mixed enumeration is empty. -/
def seventhSourceCacheRowCheck (b c : ℕ) (row : ℕ × List ℕ) : Bool :=
  (decide (row ∈ seventhSourceCacheSoloRows) && decide (mixedRawCatalog b c row.1 = [])) ||
    decide (row.2.toFinset = nearExactTwelveSeventhSourceCandidates b c row.1)

def seventhSourceCacheGroupCheck (b c start count : ℕ) : Bool :=
  (((seventhSourceCacheBlocks b c).drop start).take count).all fun block =>
    block.all (seventhSourceCacheRowCheck b c)

private theorem getElem_mem_group {α : Type*} {rows : List α} {start count i : ℕ}
    (hi : i < rows.length) (hLo : start ≤ i) (hHi : i < start + count) :
    rows[i] ∈ (rows.drop start).take count := by
  apply List.mem_iff_getElem.mpr
  have hIndex : i - start < ((rows.drop start).take count).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i - start, hIndex, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hLo]

theorem seventh_source_cache_solo_row_of_group {start count i : ℕ}
    (hCheck : seventhSourceCacheSoloGroupCheck start count = true)
    (hi : i < seventhSourceCacheSoloRows.length) (hLo : start ≤ i) (hHi : i < start + count) :
    seventhSourceCacheSoloRowCheck seventhSourceCacheSoloRows[i] = true :=
  List.all_eq_true.mp hCheck _ (getElem_mem_group hi hLo hHi)

theorem seventh_source_cache_block_of_group {b c start count i : ℕ}
    (hCheck : seventhSourceCacheGroupCheck b c start count = true)
    (hi : i < (seventhSourceCacheBlocks b c).length) (hLo : start ≤ i) (hHi : i < start + count) :
    ((seventhSourceCacheBlocks b c)[i]).all (seventhSourceCacheRowCheck b c) = true :=
  List.all_eq_true.mp hCheck _ (getElem_mem_group hi hLo hHi)

theorem seventh_source_cache_row_correct_of_check {b c : ℕ} {row : ℕ × List ℕ}
    (hSolo : ∀ r ∈ seventhSourceCacheSoloRows, seventhSourceCacheSoloRowCheck r = true)
    (hCheck : seventhSourceCacheRowCheck b c row = true) :
    row.2.toFinset = nearExactTwelveSeventhSourceCandidates b c row.1 := by
  simp only [seventhSourceCacheRowCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  rcases hCheck with ⟨hRow, hMixed⟩ | hDirect
  · have hEq : row.2.toFinset = soloCatalog row.1 := of_decide_eq_true (hSolo row hRow)
    rw [hEq]
    unfold nearExactTwelveSeventhSourceCandidates nearExactTwelveSeventhSourceWindow
      nearExactTwelveSeventhRawSourceWindow
    change soloCatalog row.1 = ((rawGcdSourceWindow 34 10 seventhSourceCap row.1
      seventhSourceFloor (seventhSourceCap - 1) ++ mixedRawCatalog b c row.1).filter _).toFinset
    rw [hMixed, List.append_nil]
    rfl
  · exact hDirect

end OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache
