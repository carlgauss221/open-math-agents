import Erdos1052Z11ElevenSeedProductOrderAt2918
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11ElevenSeedShapesAt2918

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

def farOneSeedParentBlockCheckAt2918 (parents : List ℕ) : Bool :=
  parents.all fun d => elevenSeedProductListCheckAt2918 (oneExteriorProducts d)

theorem far_one_seed_parent_take_drop_at_2918 {parents : List ℕ} {n : ℕ}
    (hTake : farOneSeedParentBlockCheckAt2918 (parents.take n) = true)
    (hDrop : farOneSeedParentBlockCheckAt2918 (parents.drop n) = true) :
    farOneSeedParentBlockCheckAt2918 parents = true := by
  unfold farOneSeedParentBlockCheckAt2918 at *
  rw [← List.take_append_drop n parents, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11ElevenSeedShapesAt2918
