import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_5_valid :
    farTenthShapeDataBlock5.valid 1571367446346392433373183 4206870398127152111363743 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_6_valid :
    farTenthShapeDataBlock6.valid 4206870398127152111363743 10038511847735077893029887 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_7_valid :
    farTenthShapeDataBlock7.valid 10038511847735077893029887 21238504683785680611966975 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_8_valid :
    farTenthShapeDataBlock8.valid 21238504683785680611966975 42477009370165269879501631 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_9_valid :
    farTenthShapeDataBlock9.valid 42477009370165269879501631 83020440615525505820354167 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
