import Erdos1052Z11NearSevenCatalogData
import Erdos1052Z11NearPrimeShapeCatalogGenerator

namespace OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows

open OMA.Erdos1052Z11NearSixCatalogData (nearSixPrimeTree)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeTree)
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator (nearPrimeShapeCandidates)

/-- Check the seventh candidates supplied by the indexed earlier prime. -/
def rowCheck (i : ℕ) : Bool :=
  match nearSixPrimeTree.atIndex i with
  | none => true
  | some d => (nearPrimeShapeCandidates (1191 * 10 ^ 27) 9 d).all nearSevenPrimeTree.contains

/-- Check a block of consecutive earlier candidates. -/
def blockCheck (start count : ℕ) : Bool :=
  (List.range' start count).all rowCheck

theorem row_check_of_block {start count i : ℕ} (hCheck : blockCheck start count = true)
    (hiLo : start ≤ i) (hiHi : i < start + count) : rowCheck i = true :=
  List.all_eq_true.mp hCheck i (List.mem_range'_1.mpr ⟨hiLo, hiHi⟩)

end OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows
