import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_04 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[4]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_05 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[5]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_06 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[6]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_07 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[7]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
