import Erdos1052Z11NearExactTenSeedSlice
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedTraversal

open OMA.Erdos1052Z11NearExactTenSeventhSourceGap
  (seventhSeedSourceEmpty seventhSeedMixedEmpty)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private fourthWindow fourthGuard fifthCheck from Erdos1052Z11NearExactTenSeedTraversalSupport

def seedFourthList (b c : ℕ) (row : SeedHeadRow) : List ℕ :=
  fourthWindow b c row.p row.q row.r (max row.r row.floor)
    (min (6 * (row.floor + 2) + 1) (seedCutAt 4 row.floor) - 1)

def seedFourthTest (b c : ℕ) (row : SeedHeadRow) (s : ℕ) : Bool :=
  if fourthGuard b c row.p row.q row.r row.floor s then
    fifthCheck seventhSeedSourceEmpty seventhSeedMixedEmpty
      b c row.p row.q row.r s (extendProducts (nearPrefixProducts b c [row.p,row.q,row.r]) s)
  else true

theorem all_of_verified_fourth_slice {xs : List ℕ} {f : ℕ → Bool} {i n : ℕ}
    (hChunk : ((xs.drop i).take n).all f = true)
    (hRest : (xs.drop (i + n)).all f = true) :
    (xs.drop i).all f = true := by
  calc
    _ = (((xs.drop i).take n) ++ (xs.drop i).drop n).all f := by rw [List.take_append_drop]
    _ = true := by simp only [List.all_append,hChunk,List.drop_drop,hRest,Bool.and_self]

/-- Fourth-candidate slices give the same suffix check as traversing the head at once. -/
theorem full_head_of_fourth_checks {b c : ℕ} {row : SeedHeadRow}
    (hFloor : lowerThreshold (nearPrefixProducts b c [row.p,row.q,row.r]) = row.floor)
    (hAll : (seedFourthList b c row).all (seedFourthTest b c row) = true) :
    fullHeadCheck b c row = true := by
  change (decide (lowerThreshold (nearPrefixProducts b c [row.p,row.q,row.r]) = row.floor) &&
    (seedFourthList b c row).all (seedFourthTest b c row)) = true
  simpa only [Bool.and_eq_true] using And.intro (decide_eq_true hFloor) hAll

#print axioms full_head_of_fourth_checks

end OMA.Erdos1052Z11NearExactTenSeedTraversal
