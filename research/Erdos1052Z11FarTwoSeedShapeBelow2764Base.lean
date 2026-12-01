import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic
import Erdos1052Z11SeedProductOrderBelow2764

namespace OMA.Erdos1052Z11FarTwoSeedShapeBelow2764

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorProducts)
open OMA.Erdos1052Z11SeedProductOrderBelow2764
  (seedProductListCheck seed_product_list_check_append)

theorem check_take_drop {lefts : List ℕ} {n : ℕ}
    (hFirst : seedProductListCheck (twoExteriorProducts (lefts.take n)) = true)
    (hRest : seedProductListCheck (twoExteriorProducts (lefts.drop n)) = true) :
    seedProductListCheck (twoExteriorProducts lefts) = true := by
  have hBoth := seed_product_list_check_append hFirst hRest
  unfold twoExteriorProducts at hBoth ⊢
  rwa [← List.flatMap_append, List.take_append_drop] at hBoth

end OMA.Erdos1052Z11FarTwoSeedShapeBelow2764
