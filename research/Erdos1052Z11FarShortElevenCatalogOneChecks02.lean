import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_08 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[8]! = true := by
  decide +kernel

theorem short_catalog_one_block_09 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[9]! = true := by
  decide +kernel

theorem short_catalog_one_block_10 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[10]! = true := by
  decide +kernel

theorem short_catalog_one_block_11 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[11]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
