import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_28 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[28]! = true := by
  decide +kernel

theorem short_catalog_one_block_29 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[29]! = true := by
  decide +kernel

theorem short_catalog_one_block_30 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[30]! = true := by
  decide +kernel

theorem short_catalog_one_block_31 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[31]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
