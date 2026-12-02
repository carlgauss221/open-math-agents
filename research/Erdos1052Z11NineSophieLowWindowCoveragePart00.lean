import Erdos1052Z11NineSophieLowWindowFlankCatalog
import Erdos1052Z11NineSophieLowWindowBlockData

namespace OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (ChainRow)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)
open private firstPage00 firstPage01 firstPage02 firstPage03 from Erdos1052Z11NineSophieLowWindowBlockData

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

theorem firstPage00_indices :
    (nearBinaryPrimeIndexRange 9823 328).filter avoidsCatalogs =
      firstPage00.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 9823 328) =
      [9829, 9839, 9857, 9871, 9883, 9929, 9931, 9941, 9949, 9967, 10007, 10009, 10061, 10067,
       10069, 10079, 10091, 10093, 10099, 10111, 10133, 10139, 10141, 9833, 10039] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem firstPage01_indices :
    (nearBinaryPrimeIndexRange 10151 500).filter avoidsCatalogs =
      firstPage01.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 10151 500) =
      [10159, 10163, 10169, 10177, 10181, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271,
       10273, 10289, 10303, 10313, 10321, 10333, 10337, 10343, 10357, 10391, 10399, 10427, 10429,
       10433, 10453, 10457, 10459, 10463, 10501, 10567, 10589, 10601, 10613, 10627, 10631, 10639,
       10331, 10369, 10499, 10531, 10607] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem firstPage02_indices :
    (nearBinaryPrimeIndexRange 10651 298).filter avoidsCatalogs =
      firstPage02.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 10651 298) =
      [10657, 10663, 10687, 10709, 10711, 10733, 10739, 10753, 10771, 10781, 10799, 10837, 10847,
       10853, 10859, 10867, 10883, 10903, 10937, 10939, 10789, 10831] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem firstPage03_indices :
    (nearBinaryPrimeIndexRange 10949 494).filter avoidsCatalogs =
      firstPage03.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 10949 494) =
      [10957, 10973, 10987, 10993, 11003, 11047, 11059, 11069, 11071, 11083, 11087, 11093, 11113,
       11117, 11131, 11159, 11161, 11173, 11177, 11197, 11213, 11243, 11251, 11261, 11273, 11279,
       11287, 11299, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11437, 11057, 11171,
       11311, 11317] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

end OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction
