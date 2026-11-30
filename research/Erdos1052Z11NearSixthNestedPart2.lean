import Erdos1052Z11NearSixthNestedArithmetic
import Erdos1052Z11NearSixthNestedParentData

namespace OMA.Erdos1052Z11NearSixthNestedArithmetic

open OMA.Erdos1052Z11NearSixthNestedParentData (nearNestedParentCatalog)

set_option maxRecDepth 18000
set_option maxHeartbeats 0
set_option exponentiation.threshold 7000

theorem near_nested_chunk_2_check : nestedListCheck ((nearNestedParentCatalog.drop 27).take 43) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSixthNestedArithmetic
