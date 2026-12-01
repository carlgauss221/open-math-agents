import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_30_valid :
    farTenthShapeDataBlock30.valid 119615258326386590714218184703 151937783881488616339782029311 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_31_valid :
    farTenthShapeDataBlock31.valid 151937783881488616339782029311 191037301732797726003027771135 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_32_valid :
    farTenthShapeDataBlock32.valid 191037301732797726003027771135 237361440507524610678808444443 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_33_valid :
    farTenthShapeDataBlock33.valid 237361440507524610678808444443 293947674452757248923288813567 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_34_valid :
    farTenthShapeDataBlock34.valid 293947674452757248923288813567 359723109243826866510104625151 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
