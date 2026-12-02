import Erdos1052Z11NineSophieLowWindowFlankCatalog
import Erdos1052Z11NineSophieLowWindowBlockData

namespace OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (ChainRow)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)
open private lastPage05 lastPage06 lastPage07 from Erdos1052Z11NineSophieLowWindowBlockData

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

theorem lastPage05_indices :
    (nearBinaryPrimeIndexRange 17489 422).filter avoidsCatalogs =
      lastPage05.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 17489 422) =
      [17491, 17497, 17509, 17539, 17569, 17573, 17579, 17581, 17599, 17627, 17657, 17669, 17713,
       17729, 17737, 17749, 17783, 17789, 17791, 17807, 17837, 17839, 17851, 17863, 17881, 17891,
       17609, 17659, 17681, 17707, 17747, 17903] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage06_indices :
    (nearBinaryPrimeIndexRange 17911 522).filter avoidsCatalogs =
      lastPage06.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 17911 522) =
      [17923, 17929, 17957, 17959, 17971, 17977, 17987, 18013, 18041, 18043, 18059, 18077, 18089,
       18121, 18127, 18131, 18133, 18149, 18181, 18191, 18199, 18217, 18223, 18229, 18233, 18251,
       18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18329, 18341, 18353, 18379, 18397,
       18401, 18413, 18427, 17921, 17939, 18047, 18049, 18097, 18313, 18367] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem lastPage07_indices :
    (nearBinaryPrimeIndexRange 18433 826).filter avoidsCatalogs =
      lastPage07.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 18433 826) =
      [18439, 18443, 18461, 18481, 18493, 18503, 18517, 18523, 18541, 18553, 18583, 18587, 18593,
       18617, 18637, 18671, 18679, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18787, 18803,
       18859, 18911, 18913, 18917, 18919, 18947, 18973, 18979, 19001, 19013, 19031, 19037, 19051,
       19079, 19081, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249,
       18451, 18539, 18793, 18797, 18839, 18869, 18899, 18959, 19073, 19087, 19121, 19139] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

end OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction
