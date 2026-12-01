import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_16 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[16]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_17 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[17]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_18 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[18]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_19 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[19]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
