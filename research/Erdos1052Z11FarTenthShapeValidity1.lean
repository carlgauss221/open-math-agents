import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_0_valid :
    farTenthShapeDataBlock0.valid 58922351164924629223 1979011154100525515871 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_1_valid :
    farTenthShapeDataBlock1.valid 1979011154100525515871 20740667882181818667007 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_2_valid :
    farTenthShapeDataBlock2.valid 20740667882181818667007 120672976769057854062463 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_3_valid :
    farTenthShapeDataBlock3.valid 120672976769057854062463 482691907076231416249855 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_4_valid :
    farTenthShapeDataBlock4.valid 482691907076231416249855 1571367446346392433373183 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
