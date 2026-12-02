import Erdos1052Z11NineSophieLowWindowFlankCatalog
import Erdos1052Z11NineSophieLowWindowBlockData

namespace OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (ChainRow)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)
open private lastPage08 lastPage09 lastPage10 from Erdos1052Z11NineSophieLowWindowBlockData

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

theorem lastPage08_indices :
    (nearBinaryPrimeIndexRange 19259 324).filter avoidsCatalogs =
      lastPage08.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 19259 324) =
      [19267, 19273, 19289, 19301, 19309, 19319, 19333, 19379, 19387, 19417, 19427, 19429, 19433,
       19441, 19447, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19531, 19541, 19543, 19553,
       19559, 19421, 19577] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage09_indices :
    (nearBinaryPrimeIndexRange 19583 378).filter avoidsCatalogs =
      lastPage09.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 19583 378) =
      [19597, 19603, 19609, 19661, 19681, 19697, 19699, 19717, 19727, 19739, 19751, 19759, 19777,
       19801, 19813, 19841, 19843, 19853, 19867, 19889, 19913, 19937, 19949, 19687, 19927] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage10_indices :
    (nearBinaryPrimeIndexRange 19961 39).filter avoidsCatalogs =
      lastPage10.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 19961 39) =
      [19963, 19973, 19979, 19991, 19993, 19997] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

end OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction
