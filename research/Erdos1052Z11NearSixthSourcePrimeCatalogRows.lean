import Erdos1052Z11NearSixCatalogData
import Erdos1052Z11FarLatePrimeCatalogGenerator

namespace OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows

open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeTree nearSixPrimeTree)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (farPrimeShapeCandidates)

/-- Check the sixth candidates supplied by the indexed earlier prime. -/
def rowCheck (i : ℕ) : Bool :=
  match nearFivePrimeTree.atIndex i with
  | none => true
  | some d => (farPrimeShapeCandidates (10 ^ 29) 8 d).all nearSixPrimeTree.contains

/-- Check a block of consecutive earlier candidates. -/
def blockCheck (start count : ℕ) : Bool :=
  (List.range' start count).all rowCheck

theorem row_check_of_block {start count i : ℕ} (hCheck : blockCheck start count = true)
    (hiLo : start ≤ i) (hiHi : i < start + count) : rowCheck i = true :=
  List.all_eq_true.mp hCheck i (List.mem_range'_1.mpr ⟨hiLo, hiHi⟩)

end OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows
