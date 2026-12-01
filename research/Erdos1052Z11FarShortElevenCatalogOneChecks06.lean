import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_24 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[24]! = true := by
  decide +kernel

theorem short_catalog_one_block_25 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[25]! = true := by
  decide +kernel

theorem short_catalog_one_block_26 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[26]! = true := by
  decide +kernel

theorem short_catalog_one_block_27 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[27]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
