import Erdos1052Z11SeedProductOrderAt2894
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11SeedShapesAt2894

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

def farOneSeedParentBlockCheckAt2894 (parents : List ℕ) : Bool :=
  parents.all fun d => seedProductListCheckAt2894 true (oneExteriorProducts d)

theorem far_one_seed_parent_take_drop_at_2894 {parents : List ℕ} {n : ℕ}
    (hTake : farOneSeedParentBlockCheckAt2894 (parents.take n) = true)
    (hDrop : farOneSeedParentBlockCheckAt2894 (parents.drop n) = true) :
    farOneSeedParentBlockCheckAt2894 parents = true := by
  unfold farOneSeedParentBlockCheckAt2894 at *
  rw [← List.take_append_drop n parents, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11SeedShapesAt2894
