import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_08 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[8]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_09 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[9]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_10 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[10]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_11 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[11]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
