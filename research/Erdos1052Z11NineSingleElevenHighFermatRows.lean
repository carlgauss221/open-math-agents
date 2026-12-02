import Erdos1052Z11NineSingleElevenFermatIndices
import Erdos1052Z11NineSingleElevenHighFermatRows3931
import Erdos1052Z11NineSingleElevenHighFermatRows4003
import Erdos1052Z11NineSingleElevenHighFermatRows4159
import Erdos1052Z11NineSingleElevenHighFermatRows4201
import Erdos1052Z11NineSingleElevenHighFermatRows4357
import Erdos1052Z11NineSingleElevenHighFermatRows4441
import Erdos1052Z11NineSingleElevenHighFermatRows4451
import Erdos1052Z11NineSingleElevenHighFermatRows4481

namespace OMA.Erdos1052Z11NineSingleElevenHighFermatRows

open OMA.Erdos1052Z11NineSingleElevenFermatIndices (singleElevenFermatIndicesHigh)

set_option Elab.async false

/-- The eight upper half-indices have composite normalized eleven seeds. -/
theorem single_eleven_high_fermat_composite {t : ℕ} (ht : t ∈ singleElevenFermatIndicesHigh) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  simp only [singleElevenFermatIndicesHigh, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact high_fermat_3931_composite
  · exact high_fermat_4003_composite
  · exact high_fermat_4159_composite
  · exact high_fermat_4201_composite
  · exact high_fermat_4357_composite
  · exact high_fermat_4441_composite
  · exact high_fermat_4451_composite
  · exact high_fermat_4481_composite

#print axioms single_eleven_high_fermat_composite

end OMA.Erdos1052Z11NineSingleElevenHighFermatRows
