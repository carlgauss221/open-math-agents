import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_04 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[4]! = true := by
  decide +kernel

theorem short_catalog_one_block_05 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[5]! = true := by
  decide +kernel

theorem short_catalog_one_block_06 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[6]! = true := by
  decide +kernel

theorem short_catalog_one_block_07 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[7]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
