import Erdos1052Z11FarTenthPrimeCandidates
import Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarOneParentRowCheck

open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates)
open private coreProductsAtSize checkCandidate from Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven

set_option Elab.async false

private def scale (j m : ℕ) : ℕ := 2 * 11 ^ j * m
private def successorCap : ℕ := 10 ^ 45 + 1

def farOneParentCoreProducts (k : ℕ) : List ℕ :=
  (coreProductsAtSize 57541523965341613 k ++ coreProductsAtSize 57541523968855453 k).eraseDups

/-- Core products of size k that fit the successor bound with any eligible earlier prime. -/
def farOneParentMultiplierRows (k j : ℕ) : List ℕ :=
  (farOneParentCoreProducts k).filter (fun m =>
    decide (scale j m * 58922351164924629223 ≤ successorCap))

def farOneParentCheckRow (j m : ℕ) : Bool :=
  let factor := scale j m
  let cutoff := successorCap / factor
  farTenthPrimeCandidates.all fun a =>
    if a ≤ cutoff then checkCandidate (factor * a - 1) else true

def farOneParentCheckRows (j : ℕ) (rows : List ℕ) : Bool :=
  rows.all (farOneParentCheckRow j)

/-- Independently checked initial and terminal slices cover the entire row list. -/
theorem check_rows_of_take_drop {j k : ℕ} {rows : List ℕ}
    (hTake : farOneParentCheckRows j (rows.take k) = true)
    (hDrop : farOneParentCheckRows j (rows.drop k) = true) :
    farOneParentCheckRows j rows = true := by
  calc
    _ = farOneParentCheckRows j (rows.take k ++ rows.drop k) :=
      congrArg (farOneParentCheckRows j) (List.take_append_drop k rows).symm
    _ = (farOneParentCheckRows j (rows.take k) && farOneParentCheckRows j (rows.drop k)) :=
      List.all_append
    _ = true := by rw [hTake, hDrop]; rfl

#print axioms check_rows_of_take_drop

end OMA.Erdos1052Z11FarOneParentRowCheck
