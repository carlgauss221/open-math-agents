import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_20 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[20]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_21 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[21]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_22 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[22]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_23 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[23]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
