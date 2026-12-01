import Erdos1052Z11ExteriorCatalogAt4037Kernel

namespace OMA.Erdos1052Z11ExteriorCatalogAt4037

open OMA.Erdos1052Z11ExteriorCatalog (exterior_link_check_with_sieve_of_large)
open OMA.Erdos1052Z11ExteriorCatalogAt4037Data
  (exteriorFloor4037 exteriorCap4037 exteriorSieve4037 exteriorPrimeCatalog4037 exteriorLinkMultipliers4037)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem link_multipliers_ge_two : ∀ k ∈ exteriorLinkMultipliers4037, 2 ≤ k := by
  have hCheck : exteriorLinkMultipliers4037.all (fun k => decide (2 ≤ k)) = true := by decide +kernel
  exact fun k hk => of_decide_eq_true (List.all_eq_true.mp hCheck k hk)

private theorem suffix_above_half : (exteriorPrimeCatalog4037.drop 4332).all
    (fun d => decide ((exteriorCap4037 + 1) / 2 < d)) = true := by
  decide +kernel

theorem exterior_link_suffix_4037_checked :
    (exteriorPrimeCatalog4037.drop 4332).all exteriorLinkCheck4037 = true :=
  List.all_eq_true.mpr fun d hd =>
    exterior_link_check_with_sieve_of_large (sieve := exteriorSieve4037) (lo := exteriorFloor4037)
      (hi := exteriorCap4037) (tree := exteriorTree4037) link_multipliers_ge_two
      (of_decide_eq_true (List.all_eq_true.mp suffix_above_half d hd))

#print axioms exterior_link_suffix_4037_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4037
