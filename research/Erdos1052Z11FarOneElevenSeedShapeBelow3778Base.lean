import Erdos1052Z11ElevenSeedProductOrderBelow3778
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11ElevenSeedShapesBelow3778

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

def farOneSeedParentBlockCheckBelow3778 (parents : List ℕ) : Bool :=
  parents.all fun d => elevenSeedProductListCheckBelow3778 (oneExteriorProducts d)

theorem far_one_seed_parent_take_drop_below_3778 {parents : List ℕ} {n : ℕ}
    (hTake : farOneSeedParentBlockCheckBelow3778 (parents.take n) = true)
    (hDrop : farOneSeedParentBlockCheckBelow3778 (parents.drop n) = true) :
    farOneSeedParentBlockCheckBelow3778 parents = true := by
  unfold farOneSeedParentBlockCheckBelow3778 at *
  rw [← List.take_append_drop n parents, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesBelow3778
