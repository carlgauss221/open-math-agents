import Erdos1052Z11ElevenSeedProductOrderBelow3242
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3242

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

def farOneSeedParentBlockCheckBelow3242 (parents : List ℕ) : Bool :=
  parents.all fun d => elevenSeedProductListCheckBelow3242 (oneExteriorProducts d)

theorem far_one_seed_parent_take_drop_below_3242 {parents : List ℕ} {n : ℕ}
    (hTake : farOneSeedParentBlockCheckBelow3242 (parents.take n) = true)
    (hDrop : farOneSeedParentBlockCheckBelow3242 (parents.drop n) = true) :
    farOneSeedParentBlockCheckBelow3242 parents = true := by
  unfold farOneSeedParentBlockCheckBelow3242 at *
  rw [← List.take_append_drop n parents, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesBelow3242
