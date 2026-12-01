import Erdos1052Z11FarTenthShapeData

namespace OMA.Erdos1052Z11FarTenthShapeCatalog

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

theorem far_tenth_shape_data_block_20_valid :
    farTenthShapeDataBlock20.valid 7417523790639563283937779711 10279435235653217369654246911 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_21_valid :
    farTenthShapeDataBlock21.valid 10279435235653217369654246911 14134223449023173883274656823 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_22_valid :
    farTenthShapeDataBlock22.valid 14134223449023173883274656823 19282719561527219899870261503 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_23_valid :
    farTenthShapeDataBlock23.valid 19282719561527219899870261503 25261131139081852573573709791 = true := by
  decide +kernel

theorem far_tenth_shape_data_block_24_valid :
    farTenthShapeDataBlock24.valid 25261131139081852573573709791 33943494730081706097825349401 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarTenthShapeCatalog
