import Erdos1052Z11NearExactTwelveEighthBroadCatalogCoreCert00
import Erdos1052Z11NearExactTwelveEighthBroadCatalogCoreCert01
import Erdos1052Z11NearExactTwelveEighthBroadCatalogCoreCert02
import Erdos1052Z11NearExactTwelveEighthBroadCatalogPriorCert00
import Erdos1052Z11NearExactTwelveEighthBroadCatalogPriorCert01
import Erdos1052Z11NearExactTwelveEighthBroadCatalogPriorCert02
import Erdos1052Z11NearExactTwelveEighthBroadCatalogPriorCert03
import Erdos1052Z11NearExactTwelveEighthBroadCatalogPriorCert04
import Erdos1052Z11NearExactTwelveEighthBroadCatalogPriorCert05
import Erdos1052Z11NearExactTwelveEighthBroadCatalogMixedCert00

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem w_core_checked : sharedWCoreRows.all (wSharedRowCheck 103 30) = true := by
  change (sharedWCoreRows.drop 0).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice0 ?_
  change (sharedWCoreRows.drop 4).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice1 ?_
  change (sharedWCoreRows.drop 9).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice2 ?_
  change (sharedWCoreRows.drop 16).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice3 ?_
  change (sharedWCoreRows.drop 26).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice4 ?_
  change (sharedWCoreRows.drop 38).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice5 ?_
  change (sharedWCoreRows.drop 53).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice6 ?_
  change (sharedWCoreRows.drop 77).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice7 ?_
  change (sharedWCoreRows.drop 127).all (wSharedRowCheck 103 30) = true
  refine w_shared_all_of_slice wCoreSlice8 ?_
  change (sharedWCoreRows.drop 204).all (wSharedRowCheck 103 30) = true
  decide +kernel

theorem w_prior_checked : sharedWPriorRows.all (wSharedRowCheck 38 11) = true := by
  change (sharedWPriorRows.drop 0).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice0 ?_
  change (sharedWPriorRows.drop 14).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice1 ?_
  change (sharedWPriorRows.drop 31).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice2 ?_
  change (sharedWPriorRows.drop 50).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice3 ?_
  change (sharedWPriorRows.drop 72).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice4 ?_
  change (sharedWPriorRows.drop 98).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice5 ?_
  change (sharedWPriorRows.drop 127).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice6 ?_
  change (sharedWPriorRows.drop 160).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice7 ?_
  change (sharedWPriorRows.drop 198).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice8 ?_
  change (sharedWPriorRows.drop 243).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice9 ?_
  change (sharedWPriorRows.drop 296).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice10 ?_
  change (sharedWPriorRows.drop 360).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice11 ?_
  change (sharedWPriorRows.drop 438).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice12 ?_
  change (sharedWPriorRows.drop 533).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice13 ?_
  change (sharedWPriorRows.drop 651).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice14 ?_
  change (sharedWPriorRows.drop 804).all (wSharedRowCheck 38 11) = true
  refine w_shared_all_of_slice wPriorSlice15 ?_
  change (sharedWPriorRows.drop 936).all (wSharedRowCheck 38 11) = true
  decide +kernel

theorem w_mixed_checked : sharedWMixedRows.all (wSharedRowCheck 9 3) = true := by
  change (sharedWMixedRows.drop 0).all (wSharedRowCheck 9 3) = true
  refine w_shared_all_of_slice wMixedSlice0 ?_
  change (sharedWMixedRows.drop 230).all (wSharedRowCheck 9 3) = true
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
