import Erdos1052Z11FarShortElevenPrimeNestedKernel
import Erdos1052Z11FarShortElevenSlices

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_slice_append)

theorem nested_core_slice_append {b offset n m : ℕ}
    (hFirst : nestedCoreCheck b (((farSmallBinaryCoreMultiplierList b).drop offset).take n) = true)
    (hSecond :
      nestedCoreCheck b (((farSmallBinaryCoreMultiplierList b).drop (offset + n)).take m) = true) :
    nestedCoreCheck b (((farSmallBinaryCoreMultiplierList b).drop offset).take (n + m)) = true :=
  @all_slice_append ℕ (farSmallBinaryCoreMultiplierList b) (nestedBaseCheck b) offset n m hFirst hSecond

end OMA.Erdos1052Z11FarShortElevenPrimeNested
