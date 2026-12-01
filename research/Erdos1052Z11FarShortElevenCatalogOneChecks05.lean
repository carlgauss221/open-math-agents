import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_20 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[20]! = true := by
  decide +kernel

theorem short_catalog_one_block_21 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[21]! = true := by
  decide +kernel

theorem short_catalog_one_block_22 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[22]! = true := by
  decide +kernel

theorem short_catalog_one_block_23 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[23]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
