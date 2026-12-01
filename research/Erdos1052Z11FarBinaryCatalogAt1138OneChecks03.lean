import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_12 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[12]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_13 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[13]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_14 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[14]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_15 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[15]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
