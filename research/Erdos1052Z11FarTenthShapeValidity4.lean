import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_15_valid :
    farTenthShapeDataBlock15.valid 1106239516795141371816853261 1670157263019339853666381855 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_16_valid :
    farTenthShapeDataBlock16.valid 1670157263019339853666381855 2429319899175414822992432335 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_17_valid :
    farTenthShapeDataBlock17.valid 2429319899175414822992432335 3533556216982421560716230655 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_18_valid :
    farTenthShapeDataBlock18.valid 3533556216982421560716230655 5139718131399245416602533887 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_19_valid :
    farTenthShapeDataBlock19.valid 5139718131399245416602533887 7417523790639563283937779711 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
