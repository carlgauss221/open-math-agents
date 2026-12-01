import Erdos1052Z11FarBinaryCatalogAt1138Support

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

set_option exponentiation.threshold 7500
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorParentBlocks)

theorem binary_catalog_at_1138_one_block_00 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[0]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_01 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[1]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_02 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[2]! = true := by
  decide +kernel

theorem binary_catalog_at_1138_one_block_03 :
    binaryCatalogAt1138OneParentCheck oneExteriorParentBlocks[3]! = true := by
  decide +kernel


end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
