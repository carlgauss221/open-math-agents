import Erdos1052Z11NearExactTenEarlySourceTrees
import Erdos1052Z11NearExactTenSeedCoreTreeRows
import Erdos1052Z11NearExactTenSeedFifthTable

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree coreFloor coreUpper)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (beforeSixthList)

def earlyMixedSourceCheck (tree : CoreTree) (d : ℕ) : Bool :=
  let x := 2 * d * 907039141 - 1
  if coreFloor < x ∧ x < coreUpper then tree.contains x else true

def earlySourceCheck (tree : CoreTree) (d : ℕ) : Bool :=
  (List.range 9).all (fun j => tree.rowOK coreFloor coreUpper 31 d j) &&
    earlyMixedSourceCheck tree d

def earlySourceParentAt (b c i : ℕ) : ℕ := (beforeSixthList b c)[i]?.getD 0

theorem early_source_parent_at_index (b c : ℕ) (i : Fin (beforeSixthList b c).length) :
    earlySourceParentAt b c i.val = (beforeSixthList b c).get i := by
  simp only [earlySourceParentAt, List.getElem?_eq_getElem i.isLt, Option.getD_some, List.get_eq_getElem]

def earlySourceBlockCheck (tree : CoreTree) (b c lo len : ℕ) : Bool :=
  (List.range len).all fun i => earlySourceCheck tree (earlySourceParentAt b c (lo + i))

theorem early_source_check_in_block {tree : CoreTree} {b c lo len i : ℕ}
    (hCheck : earlySourceBlockCheck tree b c lo len = true) (hLo : lo ≤ i) (hHi : i < lo + len) :
    earlySourceCheck tree (earlySourceParentAt b c i) = true := by
  have hIndex : lo + (i - lo) = i := by omega
  have h := List.all_eq_true.mp hCheck (i - lo) (List.mem_range.mpr (by omega))
  simpa only [hIndex] using h

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
