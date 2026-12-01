import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_12 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[12]! = true := by
  decide +kernel

theorem short_catalog_one_block_13 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[13]! = true := by
  decide +kernel

theorem short_catalog_one_block_14 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[14]! = true := by
  decide +kernel

theorem short_catalog_one_block_15 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[15]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
