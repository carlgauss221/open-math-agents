import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11FarTenthShapeData
import Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoParentRowCheck

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeTree)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private checkCandidate from Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven

set_option Elab.async false

private def scale (j a : ℕ) : ℕ := 2 * 11 ^ j * a

private def successorCap : ℕ := 10 ^ 45 + 1

/-- The smaller factor is in the first-nine catalog and its square fits the successor bound. -/
def farTwoParentFirstCandidates (j : ℕ) : List ℕ :=
  farNinePrimeList.filter (fun a => decide (scale j a * a ≤ successorCap))

/-- Check a predicate throughout a closed interval of a sorted catalog. -/
def treeAllWithin (tree : CoreTree) (lo hi : ℕ) (test : ℕ → Bool) : Bool :=
  match tree with
  | .leaf xs => xs.all (fun x => if lo ≤ x ∧ x ≤ hi then test x else true)
  | .branch _ pivot left right =>
    if hi < pivot then treeAllWithin left lo hi test
    else if lo < pivot then treeAllWithin left lo hi test && treeAllWithin right lo hi test
    else treeAllWithin right lo hi test

theorem tree_all_within_iff {tree : CoreTree} {a b lo hi : ℕ} {test : ℕ → Bool}
    (hValid : tree.valid a b = true) : treeAllWithin tree lo hi test = true ↔
      ∀ x ∈ tree.toList, lo ≤ x → x ≤ hi → test x = true := by
  induction tree generalizing a b with
  | leaf xs =>
    simp only [treeAllWithin, CoreTree.toList, List.all_eq_true]
    constructor
    · intro h x hx hxLo hxHi
      simpa only [if_pos (And.intro hxLo hxHi)] using h x hx
    · intro h x hx
      split
      · rename_i hBounds
        exact h x hx hBounds.1 hBounds.2
      · rfl
  | branch count pivot left right ihLeft ihRight =>
    simp only [CoreTree.valid, Bool.and_eq_true] at hValid
    have hLeft := hValid.2.1
    have hRight := hValid.2.2
    simp only [treeAllWithin,CoreTree.toList]
    by_cases hUpper : hi < pivot
    · rw [if_pos hUpper,ihLeft hLeft]
      constructor
      · intro h x hx hxLo hxHi
        rcases List.mem_append.mp hx with hxL | hxR
        · exact h x hxL hxLo hxHi
        · have hLower := ((CoreTree.valid_spec hRight).2.2 x hxR).1
          omega
      · intro h x hx hxLo hxHi
        exact h x (List.mem_append_left _ hx) hxLo hxHi
    · rw [if_neg hUpper]
      by_cases hLower : lo < pivot
      · rw [if_pos hLower,Bool.and_eq_true,ihLeft hLeft,ihRight hRight]
        constructor
        · intro h x hx hxLo hxHi
          exact (List.mem_append.mp hx).elim (fun hxL => h.1 x hxL hxLo hxHi)
            (fun hxR => h.2 x hxR hxLo hxHi)
        · intro h
          exact ⟨fun x hx => h x (List.mem_append_left _ hx),
            fun x hx => h x (List.mem_append_right _ hx)⟩
      · rw [if_neg hLower,ihRight hRight]
        constructor
        · intro h x hx hxLo hxHi
          rcases List.mem_append.mp hx with hxL | hxR
          · have hBelow := ((CoreTree.valid_spec hLeft).2.2 x hxL).2
            omega
          · exact h x hxR hxLo hxHi
        · intro h x hx hxLo hxHi
          exact h x (List.mem_append_right _ hx) hxLo hxHi

def farTwoParentCheckRow (j a : ℕ) : Bool :=
  let factor := scale j a
  treeAllWithin farTenthShapeTree (a + 1) (successorCap / factor)
    (fun b => checkCandidate (factor * b - 1))

def farTwoParentCheckRows (j : ℕ) (rows : List ℕ) : Bool :=
  rows.all (farTwoParentCheckRow j)

/-- Independently checked initial and terminal slices cover their full list of rows. -/
theorem check_rows_of_take_drop {j k : ℕ} {rows : List ℕ}
    (hTake : farTwoParentCheckRows j (rows.take k) = true)
    (hDrop : farTwoParentCheckRows j (rows.drop k) = true) :
    farTwoParentCheckRows j rows = true := by
  calc
    _ = farTwoParentCheckRows j (rows.take k ++ rows.drop k) :=
      congrArg (farTwoParentCheckRows j) (List.take_append_drop k rows).symm
    _ = (farTwoParentCheckRows j (rows.take k) && farTwoParentCheckRows j (rows.drop k)) :=
      List.all_append
    _ = true := by rw [hTake, hDrop]; rfl

#print axioms tree_all_within_iff
#print axioms check_rows_of_take_drop

end OMA.Erdos1052Z11FarTwoParentRowCheck
