import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_28 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[28]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_29 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[29]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_30 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[30]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_31 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[31]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
