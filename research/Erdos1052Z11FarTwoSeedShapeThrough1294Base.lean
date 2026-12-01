import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic
import Erdos1052Z11FarSeedProductOrderThrough1294

namespace OMA.Erdos1052Z11FarTwoSeedShapeThrough1294

open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorProducts)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294
  (farSeedProductListCheck far_seed_product_list_check_append)

theorem check_take_drop {lefts : List ℕ} {n : ℕ}
    (hFirst : farSeedProductListCheck (twoExteriorProducts (lefts.take n)) = true)
    (hRest : farSeedProductListCheck (twoExteriorProducts (lefts.drop n)) = true) :
    farSeedProductListCheck (twoExteriorProducts lefts) = true := by
  have hBoth := far_seed_product_list_check_append hFirst hRest
  unfold twoExteriorProducts at hBoth ⊢
  rwa [← List.flatMap_append, List.take_append_drop] at hBoth

end OMA.Erdos1052Z11FarTwoSeedShapeThrough1294
