import Erdos1052Z11ExteriorCatalogAt4039Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4039

open OMA.Erdos1052Z11ExteriorCatalog (exterior_link_check_with_sieve_of_large)
open OMA.Erdos1052Z11ExteriorCatalogAt4039Data
  (exteriorFloor4039 exteriorCap4039 exteriorSieve4039 exteriorPrimeCatalog4039 exteriorLinkMultipliers4039)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem link_multipliers_ge_two : ∀ k ∈ exteriorLinkMultipliers4039, 2 ≤ k := by
  have hCheck : exteriorLinkMultipliers4039.all (fun k => decide (2 ≤ k)) = true := by decide +kernel
  exact fun k hk => of_decide_eq_true (List.all_eq_true.mp hCheck k hk)

private theorem suffix_above_half : (exteriorPrimeCatalog4039.drop 3351).all
    (fun d => decide ((exteriorCap4039 + 1) / 2 < d)) = true := by
  decide +kernel

theorem exterior_link_suffix_4039_checked :
    (exteriorPrimeCatalog4039.drop 3351).all exteriorLinkCheck4039 = true :=
  List.all_eq_true.mpr fun d hd =>
    exterior_link_check_with_sieve_of_large (sieve := exteriorSieve4039) (lo := exteriorFloor4039)
      (hi := exteriorCap4039) (tree := exteriorTree4039) link_multipliers_ge_two
      (of_decide_eq_true (List.all_eq_true.mp suffix_above_half d hd))

#print axioms exterior_link_suffix_4039_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4039
