import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_10_valid :
    farTenthShapeDataBlock10.valid 83020440615525505820354167 151832057239396423378470783 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_11_valid :
    farTenthShapeDataBlock11.valid 151832057239396423378470783 259393692121570468394172411 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_12_valid :
    farTenthShapeDataBlock12.valid 259393692121570468394172411 425541888306191085892268031 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_13_valid :
    farTenthShapeDataBlock13.valid 425541888306191085892268031 679632149606511790625128447 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_14_valid :
    farTenthShapeDataBlock14.valid 679632149606511790625128447 1106239516795141371816853261 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
