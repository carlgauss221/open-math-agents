import Erdos1052Z11NearNinthFastShapeChecks

namespace OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows

open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeTree)
open OMA.Erdos1052Z11NearNinthFastShapeChecks (checkRankNineShapeCandidates)

/-- Check the ninth candidates supplied by the indexed earlier prime. -/
def rowCheck (i : ℕ) : Bool :=
  match nearEightPrimeTree.atIndex i with
  | none => true
  | some d => checkRankNineShapeCandidates 17 d

/-- Check a block of consecutive earlier candidates. -/
def blockCheck (start count : ℕ) : Bool :=
  (List.range' start count).all rowCheck

theorem row_check_of_block {start count i : ℕ} (hCheck : blockCheck start count = true)
    (hiLo : start ≤ i) (hiHi : i < start + count) : rowCheck i = true :=
  List.all_eq_true.mp hCheck i (List.mem_range'_1.mpr ⟨hiLo, hiHi⟩)

end OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows
