import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

set_option exponentiation.threshold 1500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem short_catalog_one_block_00 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[0]! = true := by
  decide +kernel

theorem short_catalog_one_block_01 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[1]! = true := by
  decide +kernel

theorem short_catalog_one_block_02 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[2]! = true := by
  decide +kernel

theorem short_catalog_one_block_03 :
    shortCatalogOneParentCheck oneExteriorParentBlocks[3]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
