import Erdos1052Z11NearSixCatalogData
import Erdos1052Z11NearSixthNestedParentData
import Erdos1052Z11FarLatePrimeCatalogGenerator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearUpToFifthPrimeCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearSixCatalogData (nearFivePrimeTree)
open OMA.Erdos1052Z11NearSixthNestedParentData (nearNestedParentCatalog)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (farPrimeShapeCandidates)
open private nearNestedParentTree from Erdos1052Z11NearSixthNestedParentData

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

private theorem parent_tree_valid :
    nearNestedParentTree.valid 58922351164924629223 (22 * 10 ^ 26) = true := by
  decide +kernel

theorem near_five_source_parent_length : nearNestedParentCatalog.length = 256 :=
  (CoreTree.valid_spec parent_tree_valid).1.trans rfl

/-- Check the candidates generated from the indexed earlier exterior prime. -/
def nearFifthParentRowCheck (i : ℕ) : Bool :=
  match nearNestedParentTree.atIndex i with
  | none => true
  | some d => (farPrimeShapeCandidates (22 * 10 ^ 26) 7 d).all nearFivePrimeTree.contains

def nearFifthParentBlockCheck (start count : ℕ) : Bool :=
  (List.range' start count).all nearFifthParentRowCheck

theorem near_five_source_row_result {i x d : ℕ}
    (hCheck : nearFifthParentRowCheck i = true) (hAt : nearNestedParentCatalog[i]? = some d)
    (hx : x ∈ farPrimeShapeCandidates (22 * 10 ^ 26) 7 d) :
    nearFivePrimeTree.contains x = true := by
  have hKey : nearNestedParentTree.atIndex i = some d :=
    (CoreTree.at_index_eq_get parent_tree_valid i).trans hAt
  rw [nearFifthParentRowCheck, hKey] at hCheck
  exact List.all_eq_true.mp hCheck x hx

end OMA.Erdos1052Z11NearUpToFifthPrimeCatalog
