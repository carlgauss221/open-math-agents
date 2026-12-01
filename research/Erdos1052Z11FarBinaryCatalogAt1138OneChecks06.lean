import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_24 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[24]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_25 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[25]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_26 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[26]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_27 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[27]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
