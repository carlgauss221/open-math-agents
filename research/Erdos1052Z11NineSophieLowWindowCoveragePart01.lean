import Erdos1052Z11NineSophieLowWindowFlankCatalog
import Erdos1052Z11NineSophieLowWindowBlockData

namespace OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction

open OMA.Erdos1052Z11NineSophieSingletonChainComposites (ChainRow)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (nearBinaryPrimeIndexRange)
open private firstPage04 firstPage05 firstPage06 firstPage07 from Erdos1052Z11NineSophieLowWindowBlockData

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000

theorem firstPage04_indices :
    (nearBinaryPrimeIndexRange 11443 496).filter avoidsCatalogs =
      firstPage04.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 11443 496) =
      [11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11579, 11587, 11593, 11621,
       11657, 11677, 11681, 11689, 11699, 11719, 11731, 11777, 11779, 11783, 11801, 11807, 11813,
       11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11923, 11927, 11933, 11527,
       11617, 11633, 11909] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem firstPage05_indices :
    (nearBinaryPrimeIndexRange 11939 362).filter avoidsCatalogs =
      firstPage05.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 11939 362) =
      [11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041, 12049, 12071, 12097, 12101, 12107,
       12109, 12113, 12119, 12143, 12163, 12197, 12211, 12227, 12241, 12251, 12263, 12269, 12277,
       12281, 12289, 12073, 12157, 12239] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem firstPage06_indices :
    (nearBinaryPrimeIndexRange 12301 346).filter avoidsCatalogs =
      firstPage06.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 12301 346) =
      [12323, 12329, 12343, 12347, 12377, 12379, 12391, 12401, 12413, 12433, 12451, 12473, 12487,
       12491, 12503, 12517, 12527, 12577, 12583, 12589, 12601, 12613, 12619, 12637, 12641, 12421,
       12479, 12497, 12541, 12547, 12611] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

theorem firstPage07_indices :
    (nearBinaryPrimeIndexRange 12647 73).filter avoidsCatalogs =
      firstPage07.map ChainRow.index := by
  have hSlice : allExcluded.filter (inPrimeInterval 12647 73) =
      [12653, 12659, 12671, 12689, 12697, 12703] := by decide +kernel
  exact (filter_with_local_catalog hSlice).trans (by decide +kernel)

end OMA.Erdos1052Z11NineSophieLowWindowBlockObstruction
