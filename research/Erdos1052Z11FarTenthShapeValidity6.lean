import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_25_valid :
    farTenthShapeDataBlock25.valid 33943494730081706097825349401 43496457595049236356609173487 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_26_valid :
    farTenthShapeDataBlock26.valid 43496457595049236356609173487 56536899471689974209729881727 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_27_valid :
    farTenthShapeDataBlock27.valid 56536899471689974209729881727 73486926950056295841629077495 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_28_valid :
    farTenthShapeDataBlock28.valid 73486926950056295841629077495 95518652116171992843677335551 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_29_valid :
    farTenthShapeDataBlock29.valid 95518652116171992843677335551 119615258326386590714218184703 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
