import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_16 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[16]! = true := by
  decide +kernel

theorem short_catalog_one_block_17 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[17]! = true := by
  decide +kernel

theorem short_catalog_one_block_18 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[18]! = true := by
  decide +kernel

theorem short_catalog_one_block_19 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[19]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
