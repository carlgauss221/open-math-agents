import Erdos1052Z11NineSophieLowWindowFlankCatalog
import Erdos1052Z11NineSophieLowWindowBlockData

namespace OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (ChainRow)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)
open private lastPage00 lastPage01 lastPage02 lastPage03 lastPage04 from Erdos1052Z11NineSophieLowWindowBlockData

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

theorem lastPage00_indices :
    (nearBinaryPrimeIndexRange 15460 337).filter avoidsCatalogs =
      lastPage00.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 15460 337) =
      [15461, 15467, 15473, 15493, 15511, 15527, 15541, 15559, 15569, 15581, 15619, 15629, 15643,
       15647, 15649, 15667, 15683, 15727, 15731, 15733, 15737, 15749, 15787, 15551, 15601, 15671,
       15761, 15767] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage01_indices :
    (nearBinaryPrimeIndexRange 15797 396).filter avoidsCatalogs =
      lastPage01.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 15797 396) =
      [15809, 15817, 15823, 15877, 15881, 15887, 15889, 15907, 15919, 15973, 15991, 16001, 16007,
       16057, 16061, 16063, 16073, 16097, 16103, 16111, 16139, 16141, 16183, 16187, 16189, 15803,
       15913, 15923, 15971, 16069, 16091] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage02_indices :
    (nearBinaryPrimeIndexRange 16193 426).filter avoidsCatalogs =
      lastPage02.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 16193 426) =
      [16217, 16223, 16229, 16249, 16301, 16333, 16339, 16349, 16361, 16381, 16411, 16421, 16427,
       16433, 16447, 16453, 16477, 16481, 16487, 16519, 16529, 16553, 16561, 16573, 16603, 16607,
       16267, 16273, 16547, 16567] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage03_indices :
    (nearBinaryPrimeIndexRange 16619 392).filter avoidsCatalogs =
      lastPage03.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 16619 392) =
      [16633, 16651, 16657, 16661, 16673, 16691, 16699, 16703, 16729, 16741, 16763, 16811, 16823,
       16831, 16843, 16879, 16883, 16889, 16901, 16927, 16931, 16937, 16943, 16963, 16993, 16759,
       16903, 16921, 16979, 16981] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage04_indices :
    (nearBinaryPrimeIndexRange 17011 478).filter avoidsCatalogs =
      lastPage04.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 17011 478) =
      [17021, 17027, 17033, 17047, 17053, 17077, 17099, 17117, 17123, 17137, 17167, 17183, 17191,
       17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333,
       17351, 17359, 17383, 17387, 17389, 17393, 17401, 17419, 17431, 17443, 17449, 17467, 17471,
       17477, 17041, 17377] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

end OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction
