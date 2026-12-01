import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_35_valid :
    farTenthShapeDataBlock35.valid 359723109243826866510104625151 427560302254873008847930877385 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_36_valid :
    farTenthShapeDataBlock36.valid 427560302254873008847930877385 520000000000000000000000000000 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
