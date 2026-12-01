import Erdos1052Z11ElevenSeedProductOrderBelow3166
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3166

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

def farOneSeedParentBlockCheckBelow3166 (parents : List ℕ) : Bool :=
  parents.all fun d => elevenSeedProductListCheckBelow3166 (oneExteriorProducts d)

theorem far_one_seed_parent_take_drop_below_3166 {parents : List ℕ} {n : ℕ}
    (hTake : farOneSeedParentBlockCheckBelow3166 (parents.take n) = true)
    (hDrop : farOneSeedParentBlockCheckBelow3166 (parents.drop n) = true) :
    farOneSeedParentBlockCheckBelow3166 parents = true := by
  unfold farOneSeedParentBlockCheckBelow3166 at *
  rw [← List.take_append_drop n parents, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesBelow3166
