import Erdos1052Z11PackedProductTerminalPages

namespace OMA.Erdos1052Z11ProductTerminalRows5594

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11PackedProductTerminalPages

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

def packedK1J0W4067 : PackedProductTerminalPage :=
  ⟨4067, 36, 3, 0xc950b7304fb00030c9500f70c950b7204fa00030c9500f70c960b7204fa00030c9600f70c960b7304f900030c9600f60c970b7304f900030c9700f60c970b7304f900030c9700f60c980b7304f900030c9800f50c990b7204f800030c9900f50c9a0b7204f800030c9a00f50c9a0b7204f600030c9a00f50c9a0b7304f700030c9a00f40c9b0b7304f700030c9b00f40c9c0b7204f700030c9c00f40c9c0b7304f800030c9c00f30c9d0b7304f700030c9d00f30c9e0b7304f600030c9e00f30c9e0b7104f400030c9e00f30c9e0b7304f500030c9e00f20c9f0b7304f500030c9f00f20c9f0b7304f500030c9f00f20ca00b7304f500030ca000f10ca10b7304f500030ca100f10ca10b7204f400030ca100f10ca30b7204f300030ca300f10ca30b7304f400030ca300f00ca30b7304f300030ca300f00ca40b7204f300030ca400f00ca40b7304f300030ca400ef0ca50b7304f300030ca500ef0ca50b7304f200030ca500ef0ca70b7204f100030ca700ef0ca70b7304f100030ca700ee0ca70b7304f100030ca700ee0ca80b7204f100030ca800ee0ca80b7404f200030ca800ed0ca90b7304f100030ca900ed⟩

theorem packedK1J0W4067_checked : checkPackedProductPage 5594 1 0 packedK1J0W4067 = true := by
  decide +kernel

private theorem packedK1J0W4067_covered {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4103) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4067_checked hwLo hwHi

def packedK1J0W4103 : PackedProductTerminalPage :=
  ⟨4103, 36, 3, 0xc800b72050400030c8001020c810b73050400030c8101010c810b73050400030c8101010c810b72050300030c8101010c820b73050400030c8201000c830b73050300030c8301000c830b73050300030c8301000c840b72050300030c8401000c850b73050300030c8500ff0c850b73050300030c8500ff0c860b72050100030c8600ff0c870b73050200030c8700fe0c870b73050200030c8700fe0c870b73050100030c8700fe0c880b72050000030c8800fe0c890b73050100030c8900fd0c890b73050100030c8900fd0c890b73050000030c8900fd0c8a0b74050100030c8a00fc0c8b0b73050000030c8b00fc0c8c0b7204fe00030c8c00fc0c8d0b7204fe00030c8d00fc0c8d0b7304ff00030c8d00fb0c8d0b7304fe00030c8d00fb0c8d0b7204fe00030c8d00fb0c8e0b7404ff00030c8e00fa0c8f0b7304fe00030c8f00fa0c900b7304fd00030c9000fa0c900b7204fc00030c9000fa0c910b7304fc00030c9100f90c910b7304fc00030c9100f90c920b7204fc00030c9200f90c930b7304fb00030c9300f80c930b7304fb00030c9300f80c940b7204fb00030c9400f80c940b7304fb00030c9400f7⟩

theorem packedK1J0W4103_checked : checkPackedProductPage 5594 1 0 packedK1J0W4103 = true := by
  decide +kernel

private theorem packedK1J0W4103_covered {w : ℕ} (hwLo : 4103 ≤ w) (hwHi : w < 4139) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4103_checked hwLo hwHi

def packedK1J0W4139 : PackedProductTerminalPage :=
  ⟨4139, 36, 3, 0xc6b0b73050f00030c6b010c0c6c0b72050e00030c6c010c0c6c0b73050f00030c6c010b0c6c0b73050f00030c6c010b0c6d0b73050e00030c6d010b0c6e0b73050e00030c6e010b0c6e0b73050e00030c6e010a0c6f0b72050b00030c6f010a0c6f0b71050b00030c6f010a0c700b73050c00030c7001090c710b73050c00030c7101090c710b73050c00030c7101090c730b72050a00030c7301090c730b73050b00030c7301080c730b73050b00030c7301080c730b73050b00030c7301080c740b73050b00030c7401070c750b73050b00030c7501070c760b73050a00030c7601070c760b72050a00030c7601070c760b73050a00030c7601060c770b73050a00030c7701060c780b72050800030c7801060c780b73050900030c7801050c790b73050900030c7901050c790b72050800030c7901050c7a0b71050500030c7a01050c7a0b72050600030c7a01040c7b0b72050600030c7b01040c7c0b72050600030c7c01040c7f0b72050500030c7f01030c7f0b72050500030c7f01030c7f0b72050500030c7f01030c800b73050500030c8001020c800b72050500030c8001020c800b72050500030c800102⟩

theorem packedK1J0W4139_checked : checkPackedProductPage 5594 1 0 packedK1J0W4139 = true := by
  decide +kernel

private theorem packedK1J0W4139_covered {w : ℕ} (hwLo : 4139 ≤ w) (hwHi : w < 4175) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4139_checked hwLo hwHi

def packedK1J0W4175 : PackedProductTerminalPage :=
  ⟨4175, 21, 3, 0xc5f0b72051500030c5f01120c600b72051500030c6001120c600b72051500030c6001120c600b73051500030c6001110c610b72051400030c6101110c620b72051400030c6201110c620b73051400030c6201100c630b73051400030c6301100c630b72051300030c6301100c640b74051400030c64010f0c640b73051300030c64010f0c650b73051200030c65010f0c660b73051200030c66010f0c660b73051200030c66010e0c670b73051100030c67010e0c670b72051100030c67010e0c690b73051100030c69010d0c690b73051100030c69010d0c690b72051000030c69010d0c6a0b72051000030c6a010d0c6a0b73051000030c6a010c⟩

theorem packedK1J0W4175_checked : checkPackedProductPage 5594 1 0 packedK1J0W4175 = true := by
  decide +kernel

private theorem packedK1J0W4175_covered {w : ℕ} (hwLo : 4175 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4175_checked hwLo hwHi

theorem product_rows_k1_j0_covered5594 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 1 0 row = true := by
  by_cases hBefore4103 : w < 4103
  · exact packedK1J0W4067_covered hwLo hBefore4103
  by_cases hBefore4139 : w < 4139
  · exact packedK1J0W4103_covered (Nat.le_of_not_gt hBefore4103) hBefore4139
  by_cases hBefore4175 : w < 4175
  · exact packedK1J0W4139_covered (Nat.le_of_not_gt hBefore4139) hBefore4175
  exact packedK1J0W4175_covered (Nat.le_of_not_gt hBefore4175) hwHi

def packedK2J0W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xc4a0aef04c800030c4a011c0c4b0aef04c800030c4b011c0c4b0aef04c800030c4b011c0c4c0aef04c700030c4c011c0c4c0aef04c700030c4c011b0c4d0aef04c700030c4d011b0c4d0aef04c600030c4d011b0c4f0aef04c600030c4f011a0c4f0aef04c600030c4f011a0c4f0aee04c500030c4f011a0c500aee04c500030c50011a0c510aee04c400030c5101190c510aee04c400030c5101190c520aee04c400030c5201190c520af004c500030c5201180c530aef04c400030c5301180c530aef04c300030c5301180c540aef04c300030c5401180c540aef04c300030c5401170c560aef04c200030c5601170c560aee04c200030c5601170c560aef04c200030c5601160c570aef04c200030c5701160c570aee04c000030c5701160c580aee04c000030c5801160c580aef04c000030c5801150c590aee04c000030c5901150c590aee04c000030c5901150c5a0aef04c000030c5a01140c5c0aef04bf00030c5c01140c5c0aef04bf00030c5c01140c5c0aee04be00030c5c01140c5d0aef04bf00030c5d01130c5d0aef04be00030c5d01130c5d0aee04be00030c5d01130c5e0aef04be00030c5e0112⟩

theorem packedK2J0W4196_checked : checkPackedProductPage 5594 2 0 packedK2J0W4196 = true := by
  decide +kernel

private theorem packedK2J0W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4196_checked hwLo hwHi

def packedK2J0W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xc350aef04d200030c3501270c360aee04d200030c3601270c360aef04d200030c3601260c370aef04d100030c3701260c380aee04d100030c3801260c380aef04d100030c3801250c390aef04d100030c3901250c3a0aee04cf00030c3a01250c3a0aee04cf00030c3a01250c3a0aef04d000030c3a01240c3b0aef04d000030c3b01240c3c0aed04ce00030c3c01240c3d0aef04cf00030c3d01230c3d0aef04cf00030c3d01230c3d0aee04ce00030c3d01230c3e0aee04ce00030c3e01230c3e0aef04ce00030c3e01220c400aee04cd00030c4001220c400aee04cc00030c4001220c400aef04cd00030c4001210c410aef04cd00030c4101210c410aef04cc00030c4101210c420aee04cc00030c4201210c420aef04cc00030c4201200c430aef04cb00030c4301200c440aee04cb00030c4401200c440af004cc00030c44011f0c450aef04ca00030c45011f0c450aee04ca00030c45011f0c460aee04c900030c46011f0c470aef04c900030c47011e0c470aef04c900030c47011e0c470aee04c900030c47011e0c480aef04c900030c48011d0c490aef04c900030c49011d0c490aef04c800030c49011d⟩

theorem packedK2J0W4232_checked : checkPackedProductPage 5594 2 0 packedK2J0W4232 = true := by
  decide +kernel

private theorem packedK2J0W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4232_checked hwLo hwHi

def packedK2J0W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xc200aef04dd00030c2001310c210aee04dc00030c2101310c210aee04dc00030c2101310c220aef04dc00030c2201300c230aef04dc00030c2301300c230aef04db00030c2301300c240aee04da00030c2401300c240aef04db00030c24012f0c250aef04da00030c25012f0c260aee04d900030c26012f0c270aef04da00030c27012e0c270aef04d900030c27012e0c270aef04d900030c27012e0c280aee04d900030c28012e0c290aef04d800030c29012d0c2a0aee04d800030c2a012d0c2a0aee04d800030c2a012d0c2a0aef04d800030c2a012c0c2b0aef04d800030c2b012c0c2b0aef04d700030c2b012c0c2c0aee04d700030c2c012c0c2d0aef04d700030c2d012b0c2d0aef04d700030c2d012b0c2e0aee04d600030c2e012b0c2f0aef04d600030c2f012a0c2f0aef04d600030c2f012a0c2f0aee04d500030c2f012a0c300aee04d500030c30012a0c310aef04d400030c3101290c310aef04d400030c3101290c310aee04d400030c3101290c320aef04d400030c3201280c330aef04d400030c3301280c330aee04d300030c3301280c340aef04d300030c3401270c340aef04d200030c340127⟩

theorem packedK2J0W4268_checked : checkPackedProductPage 5594 2 0 packedK2J0W4268 = true := by
  decide +kernel

private theorem packedK2J0W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4268_checked hwLo hwHi

def packedK2J0W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xc160aef04e200030c1601360c170aee04e100030c1701360c180aee04e100030c1801360c180aef04e100030c1801350c190aef04e000030c1901350c190aef04e000030c1901350c1b0aef04df00030c1b01340c1b0aef04df00030c1b01340c1b0aef04df00030c1b01340c1c0aee04de00030c1c01340c1c0aef04df00030c1c01330c1d0aef04df00030c1d01330c1d0aef04de00030c1d01330c1e0aef04de00030c1e01320c1f0aef04de00030c1f01320c1f0aee04dd00030c1f01320c200aee04dd00030c200132⟩

theorem packedK2J0W4304_checked : checkPackedProductPage 5594 2 0 packedK2J0W4304 = true := by
  decide +kernel

private theorem packedK2J0W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4304_checked hwLo hwHi

theorem product_rows_k2_j0_covered5594 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 0 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J0W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J0W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J0W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J0W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK2J1W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xc4a0b3304f500030c4a011c0c4b0b3304f500030c4b011c0c4b0b3304f500030c4b011c0c4c0b3204f400030c4c011c0c4c0b3304f400030c4c011b0c4d0b3304f400030c4d011b0c4d0b3204f300030c4d011b0c4f0b3304f300030c4f011a0c4f0b3304f300030c4f011a0c4f0b3204f200030c4f011a0c500b3204f200030c50011a0c510b3204f100030c5101190c510b3204f100030c5101190c520b3204f100030c5201190c520b3304f200030c5201180c530b3304f100030c5301180c530b3204f000030c5301180c540b3204f000030c5401180c540b3304f000030c5401170c560b3204ef00030c5601170c560b3204ef00030c5601170c560b3304ef00030c5601160c570b3204ef00030c5701160c570b3204ed00030c5701160c580b3204ed00030c5801160c580b3204ed00030c5801150c590b3204ed00030c5901150c590b3204ed00030c5901150c5a0b3304ed00030c5a01140c5c0b3204ec00030c5c01140c5c0b3204ec00030c5c01140c5c0b3104eb00030c5c01140c5d0b3304ec00030c5d01130c5d0b3204eb00030c5d01130c5d0b3204eb00030c5d01130c5e0b3304eb00030c5e0112⟩

theorem packedK2J1W4196_checked : checkPackedProductPage 5594 2 1 packedK2J1W4196 = true := by
  decide +kernel

private theorem packedK2J1W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4196_checked hwLo hwHi

def packedK2J1W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xc350b3204ff00030c3501270c360b3204ff00030c3601270c360b3304ff00030c3601260c370b3104fe00030c3701260c380b3104fe00030c3801260c380b3204fe00030c3801250c390b3204fe00030c3901250c3a0b3204fc00030c3a01250c3a0b3104fc00030c3a01250c3a0b3304fd00030c3a01240c3b0b3204fd00030c3b01240c3c0b3204fb00030c3c01240c3d0b3204fc00030c3d01230c3d0b3204fc00030c3d01230c3d0b3204fb00030c3d01230c3e0b3204fb00030c3e01230c3e0b3304fb00030c3e01220c400b3204fa00030c4001220c400b3104f900030c4001220c400b3304fa00030c4001210c410b3304fa00030c4101210c410b3204f900030c4101210c420b3204f900030c4201210c420b3304f900030c4201200c430b3204f800030c4301200c440b3204f800030c4401200c440b3304f900030c44011f0c450b3204f700030c45011f0c450b3204f700030c45011f0c460b3104f600030c46011f0c470b3204f600030c47011e0c470b3204f600030c47011e0c470b3204f600030c47011e0c480b3304f600030c48011d0c490b3304f600030c49011d0c490b3204f500030c49011d⟩

theorem packedK2J1W4232_checked : checkPackedProductPage 5594 2 1 packedK2J1W4232 = true := by
  decide +kernel

private theorem packedK2J1W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4232_checked hwLo hwHi

def packedK2J1W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xc200b33050a00030c2001310c210b32050900030c2101310c210b32050900030c2101310c220b33050900030c2201300c230b33050900030c2301300c230b32050800030c2301300c240b32050700030c2401300c240b32050800030c24012f0c250b32050700030c25012f0c260b31050600030c26012f0c270b33050700030c27012e0c270b32050600030c27012e0c270b32050600030c27012e0c280b32050600030c28012e0c290b32050500030c29012d0c2a0b32050500030c2a012d0c2a0b32050500030c2a012d0c2a0b33050500030c2a012c0c2b0b33050500030c2b012c0c2b0b32050400030c2b012c0c2c0b31050400030c2c012c0c2d0b32050400030c2d012b0c2d0b32050400030c2d012b0c2e0b32050300030c2e012b0c2f0b32050300030c2f012a0c2f0b32050300030c2f012a0c2f0b32050200030c2f012a0c300b32050200030c30012a0c310b32050100030c3101290c310b32050100030c3101290c310b32050100030c3101290c320b33050100030c3201280c330b33050100030c3301280c330b32050000030c3301280c340b33050000030c3401270c340b3204ff00030c340127⟩

theorem packedK2J1W4268_checked : checkPackedProductPage 5594 2 1 packedK2J1W4268 = true := by
  decide +kernel

private theorem packedK2J1W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4268_checked hwLo hwHi

def packedK2J1W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xc160b32050f00030c1601360c170b32050e00030c1701360c180b32050e00030c1801360c180b33050e00030c1801350c190b32050d00030c1901350c190b32050d00030c1901350c1b0b32050c00030c1b01340c1b0b32050c00030c1b01340c1b0b32050c00030c1b01340c1c0b31050b00030c1c01340c1c0b33050c00030c1c01330c1d0b33050c00030c1d01330c1d0b32050b00030c1d01330c1e0b33050b00030c1e01320c1f0b33050b00030c1f01320c1f0b32050a00030c1f01320c200b32050a00030c200132⟩

theorem packedK2J1W4304_checked : checkPackedProductPage 5594 2 1 packedK2J1W4304 = true := by
  decide +kernel

private theorem packedK2J1W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4304_checked hwLo hwHi

theorem product_rows_k2_j1_covered5594 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 2 1 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J1W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J1W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J1W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J1W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK3J0W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xc020aae04c000030c0201410c020ab004c100030c0201400c030ab004c100030c0301400c030ab004c100030c0301400c040ab004c100030c04013f0c050ab004c000030c05013f0c070aaf04bf00030c07013f0c070aaf04bf00030c07013f0c070ab004c000030c07013e0c070ab004bf00030c07013e0c080aaf04bf00030c08013e0c080ab004bf00030c08013d0c090ab004bf00030c09013d0c090aaf04be00030c09013d0c0a0aaf04bd00030c0a013d0c0a0ab004be00030c0a013c0c0b0ab004be00030c0b013c0c0c0aaf04bc00030c0c013c0c0d0ab004bd00030c0d013b0c0d0aaf04bc00030c0d013b0c0d0aaf04bc00030c0d013b0c0e0aaf04bc00030c0e013b0c0e0ab004bc00030c0e013a0c0f0ab004bb00030c0f013a0c0f0aaf04bb00030c0f013a0c100ab004bb00030c1001390c110ab004bb00030c1101390c110ab004ba00030c1101390c120ab004ba00030c1201390c120ab004ba00030c1201380c130ab004ba00030c1301380c130ab004b900030c1301380c140ab104ba00030c1401370c150ab004b900030c1501370c150ab004b800030c1501370c160aaf04b700030c160137⟩

theorem packedK3J0W4321_checked : checkPackedProductPage 5594 3 0 packedK3J0W4321 = true := by
  decide +kernel

private theorem packedK3J0W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4321_checked hwLo hwHi

def packedK3J0W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xbed0ab004cc00030bed014b0bed0ab004cc00030bed014b0bee0ab004cc00030bee014a0bee0aaf04cb00030bee014a0bef0aaf04cb00030bef014a0bf00aaf04cb00030bf0014a0bf00ab004cb00030bf001490bf10ab004cb00030bf101490bf10aaf04ca00030bf101490bf20ab004ca00030bf201480bf20ab004ca00030bf201480bf30aaf04c900030bf301480bf40aaf04c800030bf401480bf40ab004c900030bf401470bf50ab004c900030bf501470bf60ab004c800030bf601470bf60ab004c800030bf601460bf70ab004c700030bf701460bf80aae04c500030bf801460bf90aae04c500030bf901460bf90ab004c600030bf901450bf90ab004c600030bf901450bfa0ab004c600030bfa01450bfb0ab004c600030bfb01440bfb0ab004c600030bfb01440bfb0aaf04c500030bfb01440bfc0aaf04c500030bfc01440bfc0aaf04c200030bfc01430bfe0aaf04c200030bfe01430bfe0aaf04c200030bfe01430bfe0ab004c300030bfe01420bff0ab004c300030bff01420bff0ab004c300030bff01420c000ab104c400030c0001410c000ab004c300030c0001410c010ab004c300030c010141⟩

theorem packedK3J0W4357_checked : checkPackedProductPage 5594 3 0 packedK3J0W4357 = true := by
  decide +kernel

private theorem packedK3J0W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4357_checked hwLo hwHi

def packedK3J0W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xbd80ab004d700030bd801550bd90ab004d700030bd901550bd90ab004d600030bd901550bda0ab004d600030bda01550bdb0ab004d500030bdb01540bdb0aaf04d500030bdb01540bdb0aaf04d500030bdb01540bdc0ab004d500030bdc01530bdd0ab004d500030bdd01530bdd0ab004d400030bdd01530bde0ab004d400030bde01530bde0ab004d400030bde01520bdf0ab004d300030bdf01520be00aaf04d200030be001520be10ab004d300030be101510be10ab004d200030be101510be10ab004d200030be101510be20aaf04d100030be201510be20ab004d200030be201500be30ab004d200030be301500be30ab004d100030be301500be40ab104d200030be4014f0be50ab004d100030be5014f0be50aae04d000030be5014f0be60aae04d000030be6014f0be60aaf04cf00030be6014e0be70aaf04cf00030be7014e0be80aaf04cf00030be8014e0be80ab004d000030be8014d0be90ab004cf00030be9014d0be90aaf04cd00030be9014d0bea0ab004ce00030bea014c0bea0ab004cd00030bea014c0beb0aaf04cd00030beb014c0bec0aaf04cd00030bec014c0bec0ab004cd00030bec014b⟩

theorem packedK3J0W4393_checked : checkPackedProductPage 5594 3 0 packedK3J0W4393 = true := by
  decide +kernel

private theorem packedK3J0W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4393_checked hwLo hwHi

def packedK3J0W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xbcc0aaf04dd00030bcc015c0bcc0ab004dd00030bcc015b0bcd0aaf04dc00030bcd015b0bce0aaf04dc00030bce015b0bcf0ab004dc00030bcf015a0bcf0ab004dc00030bcf015a0bcf0ab004db00030bcf015a0bd00ab104db00030bd001590bd10ab004db00030bd101590bd10ab004da00030bd101590bd20ab004da00030bd201590bd30ab004d900030bd301580bd30ab004d900030bd301580bd40ab004d900030bd401580bd40ab104da00030bd401570bd50ab004d900030bd501570bd50ab004d800030bd501570bd60aaf04d800030bd601570bd60ab004d800030bd601560bd70ab004d800030bd701560bd80aaf04d700030bd80156⟩

theorem packedK3J0W4429_checked : checkPackedProductPage 5594 3 0 packedK3J0W4429 = true := by
  decide +kernel

private theorem packedK3J0W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4429_checked hwLo hwHi

theorem product_rows_k3_j0_covered5594 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 0 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J0W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J0W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J0W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J0W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J1W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xc020aad04bf00030c0201410c020aae04c000030c0201400c030aae04c000030c0301400c030aae04c000030c0301400c040aaf04c000030c04013f0c050aae04bf00030c05013f0c070aad04be00030c07013f0c070aad04be00030c07013f0c070aaf04bf00030c07013e0c070aae04be00030c07013e0c080aae04be00030c08013e0c080aaf04be00030c08013d0c090aae04be00030c09013d0c090aae04bd00030c09013d0c0a0aae04bc00030c0a013d0c0a0aaf04bd00030c0a013c0c0b0aaf04bd00030c0b013c0c0c0aae04bb00030c0c013c0c0d0aaf04bc00030c0d013b0c0d0aae04bb00030c0d013b0c0d0aae04bb00030c0d013b0c0e0aae04bb00030c0e013b0c0e0aaf04bb00030c0e013a0c0f0aae04ba00030c0f013a0c0f0aae04ba00030c0f013a0c100aaf04ba00030c1001390c110aaf04ba00030c1101390c110aae04b900030c1101390c120aae04b900030c1201390c120aaf04b900030c1201380c130aaf04b900030c1301380c130aae04b800030c1301380c140aaf04b900030c1401370c150aaf04b800030c1501370c150aae04b700030c1501370c160aad04b600030c160137⟩

theorem packedK3J1W4321_checked : checkPackedProductPage 5594 3 1 packedK3J1W4321 = true := by
  decide +kernel

private theorem packedK3J1W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4321_checked hwLo hwHi

def packedK3J1W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xbed0aae04cb00030bed014b0bed0aae04cb00030bed014b0bee0aaf04cb00030bee014a0bee0aae04ca00030bee014a0bef0aae04ca00030bef014a0bf00aae04ca00030bf0014a0bf00aaf04ca00030bf001490bf10aaf04ca00030bf101490bf10aae04c900030bf101490bf20aaf04c900030bf201480bf20aaf04c900030bf201480bf30aae04c800030bf301480bf40aae04c700030bf401480bf40aaf04c800030bf401470bf50aaf04c800030bf501470bf60aae04c700030bf601470bf60aaf04c700030bf601460bf70aae04c600030bf701460bf80aad04c400030bf801460bf90aad04c400030bf901460bf90aae04c500030bf901450bf90aae04c500030bf901450bfa0aae04c500030bfa01450bfb0aaf04c500030bfb01440bfb0aae04c500030bfb01440bfb0aae04c400030bfb01440bfc0aae04c400030bfc01440bfc0aad04c100030bfc01430bfe0aad04c100030bfe01430bfe0aad04c100030bfe01430bfe0aae04c200030bfe01420bff0aae04c200030bff01420bff0aae04c200030bff01420c000aaf04c300030c0001410c000aaf04c200030c0001410c010aaf04c200030c010141⟩

theorem packedK3J1W4357_checked : checkPackedProductPage 5594 3 1 packedK3J1W4357 = true := by
  decide +kernel

private theorem packedK3J1W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4357_checked hwLo hwHi

def packedK3J1W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xbd80aaf04d600030bd801550bd90aaf04d600030bd901550bd90aae04d500030bd901550bda0aae04d500030bda01550bdb0aae04d400030bdb01540bdb0aae04d400030bdb01540bdb0aae04d400030bdb01540bdc0aaf04d400030bdc01530bdd0aaf04d400030bdd01530bdd0aae04d300030bdd01530bde0aae04d300030bde01530bde0aaf04d300030bde01520bdf0aae04d200030bdf01520be00aae04d100030be001520be10aaf04d200030be101510be10aae04d100030be101510be10aae04d100030be101510be20aad04d000030be201510be20aaf04d100030be201500be30aaf04d100030be301500be30aae04d000030be301500be40aaf04d100030be4014f0be50aaf04d000030be5014f0be50aad04cf00030be5014f0be60aad04cf00030be6014f0be60aae04ce00030be6014e0be70aae04ce00030be7014e0be80aae04ce00030be8014e0be80aaf04cf00030be8014d0be90aaf04ce00030be9014d0be90aad04cc00030be9014d0bea0aaf04cd00030bea014c0bea0aae04cc00030bea014c0beb0aae04cc00030beb014c0bec0aae04cc00030bec014c0bec0aaf04cc00030bec014b⟩

theorem packedK3J1W4393_checked : checkPackedProductPage 5594 3 1 packedK3J1W4393 = true := by
  decide +kernel

private theorem packedK3J1W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4393_checked hwLo hwHi

def packedK3J1W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xbcc0aad04dc00030bcc015c0bcc0aae04dc00030bcc015b0bcd0aae04db00030bcd015b0bce0aae04db00030bce015b0bcf0aaf04db00030bcf015a0bcf0aaf04db00030bcf015a0bcf0aae04da00030bcf015a0bd00aaf04da00030bd001590bd10aaf04da00030bd101590bd10aae04d900030bd101590bd20aae04d900030bd201590bd30aae04d800030bd301580bd30aae04d800030bd301580bd40aae04d800030bd401580bd40aaf04d900030bd401570bd50aaf04d800030bd501570bd50aae04d700030bd501570bd60aae04d700030bd601570bd60aaf04d700030bd601560bd70aae04d700030bd701560bd80aae04d600030bd80156⟩

theorem packedK3J1W4429_checked : checkPackedProductPage 5594 3 1 packedK3J1W4429 = true := by
  decide +kernel

private theorem packedK3J1W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4429_checked hwLo hwHi

theorem product_rows_k3_j1_covered5594 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 1 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J1W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J1W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J1W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J1W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J2W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xc020af004ec00030c0201410c020af104ed00030c0201400c030af104ed00030c0301400c030af104ed00030c0301400c040af204ed00030c04013f0c050af104ec00030c05013f0c070af104eb00030c07013f0c070af104eb00030c07013f0c070af204ec00030c07013e0c070af204eb00030c07013e0c080af204eb00030c08013e0c080af204eb00030c08013d0c090af204eb00030c09013d0c090af204ea00030c09013d0c0a0af104e900030c0a013d0c0a0af204ea00030c0a013c0c0b0af204ea00030c0b013c0c0c0af104e800030c0c013c0c0d0af204e900030c0d013b0c0d0af204e800030c0d013b0c0d0af204e800030c0d013b0c0e0af104e800030c0e013b0c0e0af204e800030c0e013a0c0f0af204e700030c0f013a0c0f0af204e700030c0f013a0c100af204e700030c1001390c110af204e700030c1101390c110af104e600030c1101390c120af104e600030c1201390c120af204e600030c1201380c130af204e600030c1301380c130af204e500030c1301380c140af304e600030c1401370c150af204e500030c1501370c150af104e400030c1501370c160af104e300030c160137⟩

theorem packedK3J2W4321_checked : checkPackedProductPage 5594 3 2 packedK3J2W4321 = true := by
  decide +kernel

private theorem packedK3J2W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4321_checked hwLo hwHi

def packedK3J2W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xbed0af204f800030bed014b0bed0af204f800030bed014b0bee0af204f800030bee014a0bee0af204f700030bee014a0bef0af204f700030bef014a0bf00af204f700030bf0014a0bf00af204f700030bf001490bf10af204f700030bf101490bf10af204f600030bf101490bf20af204f600030bf201480bf20af204f600030bf201480bf30af204f500030bf301480bf40af104f400030bf401480bf40af204f500030bf401470bf50af204f500030bf501470bf60af204f400030bf601470bf60af204f400030bf601460bf70af204f300030bf701460bf80af104f100030bf801460bf90af104f100030bf901460bf90af204f200030bf901450bf90af204f200030bf901450bfa0af204f200030bfa01450bfb0af204f200030bfb01440bfb0af204f200030bfb01440bfb0af104f100030bfb01440bfc0af104f100030bfc01440bfc0af104ee00030bfc01430bfe0af104ee00030bfe01430bfe0af104ee00030bfe01430bfe0af204ef00030bfe01420bff0af204ef00030bff01420bff0af204ef00030bff01420c000af304f000030c0001410c000af204ef00030c0001410c010af204ef00030c010141⟩

theorem packedK3J2W4357_checked : checkPackedProductPage 5594 3 2 packedK3J2W4357 = true := by
  decide +kernel

private theorem packedK3J2W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4357_checked hwLo hwHi

def packedK3J2W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xbd80af2050300030bd801550bd90af2050300030bd901550bd90af2050200030bd901550bda0af2050200030bda01550bdb0af2050100030bdb01540bdb0af2050100030bdb01540bdb0af2050100030bdb01540bdc0af2050100030bdc01530bdd0af2050100030bdd01530bdd0af1050000030bdd01530bde0af1050000030bde01530bde0af2050000030bde01520bdf0af104ff00030bdf01520be00af104fe00030be001520be10af204ff00030be101510be10af204fe00030be101510be10af204fe00030be101510be20af104fd00030be201510be20af204fe00030be201500be30af204fe00030be301500be30af104fd00030be301500be40af304fe00030be4014f0be50af204fd00030be5014f0be50af204fc00030be5014f0be60af104fc00030be6014f0be60af204fb00030be6014e0be70af204fb00030be7014e0be80af104fb00030be8014e0be80af304fc00030be8014d0be90af204fb00030be9014d0be90af104f900030be9014d0bea0af204fa00030bea014c0bea0af204f900030bea014c0beb0af204f900030beb014c0bec0af204f900030bec014c0bec0af204f900030bec014b⟩

theorem packedK3J2W4393_checked : checkPackedProductPage 5594 3 2 packedK3J2W4393 = true := by
  decide +kernel

private theorem packedK3J2W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4393_checked hwLo hwHi

def packedK3J2W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xbcc0af1050900030bcc015c0bcc0af2050900030bcc015b0bcd0af2050800030bcd015b0bce0af2050800030bce015b0bcf0af2050800030bcf015a0bcf0af1050800030bcf015a0bcf0af1050700030bcf015a0bd00af2050700030bd001590bd10af2050700030bd101590bd10af2050600030bd101590bd20af2050600030bd201590bd30af2050500030bd301580bd30af2050500030bd301580bd40af2050500030bd401580bd40af3050600030bd401570bd50af2050500030bd501570bd50af2050400030bd501570bd60af1050400030bd601570bd60af2050400030bd601560bd70af2050400030bd701560bd80af2050300030bd80156⟩

theorem packedK3J2W4429_checked : checkPackedProductPage 5594 3 2 packedK3J2W4429 = true := by
  decide +kernel

private theorem packedK3J2W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4429_checked hwLo hwHi

theorem product_rows_k3_j2_covered5594 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 3 2 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J2W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J2W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J2W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J2W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK4J0W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xbb70a6f04bc00030bb701660bb70a6e04bb00030bb701660bb80a7004bc00030bb801650bb90a7004bc00030bb901650bb90a6f04bb00030bb901650bba0a7004bc00030bba01640bba0a6f04ba00030bba01640bbb0a6f04ba00030bbb01640bbc0a6f04ba00030bbc01640bbc0a7004ba00030bbc01630bbd0a6f04b900030bbd01630bbe0a6e04b800030bbe01630bbe0a7004b900030bbe01620bbe0a7004b900030bbe01620bbf0a6e04b700030bbf01620bc10a6e04b700030bc101620bc10a7004b800030bc101610bc10a6f04b700030bc101610bc10a6f04b700030bc101610bc20a7004b700030bc201600bc40a6f04b500030bc401600bc40a6f04b500030bc401600bc40a6e04b500030bc401600bc50a7004b600030bc5015f0bc50a7004b600030bc5015f0bc50a6f04b500030bc5015f0bc60a7004b500030bc6015e0bc60a7004b500030bc6015e0bc70a6f04b400030bc7015e0bc80a6e04b300030bc8015e0bc80a7004b400030bc8015d0bc90a6f04b200030bc9015d0bca0a6f04b200030bca015d0bcb0a6f04b200030bcb015c0bcb0a6f04b200030bcb015c0bcb0a6f04b200030bcb015c⟩

theorem packedK4J0W4450_checked : checkPackedProductPage 5594 4 0 packedK4J0W4450 = true := by
  decide +kernel

private theorem packedK4J0W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4450_checked hwLo hwHi

def packedK4J0W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xba40a6f04c600030ba401700ba40a6f04c600030ba401700ba40a6f04c600030ba401700ba40a7004c600030ba4016f0ba50a6f04c500030ba5016f0ba50a6f04c500030ba5016f0ba60a6f04c500030ba6016f0ba60a7004c500030ba6016e0ba70a6f04c500030ba7016e0ba80a6f04c400030ba8016e0ba80a7004c400030ba8016d0ba80a7004c400030ba8016d0ba90a6f04c300030ba9016d0baa0a6f04c200030baa016d0bab0a7004c300030bab016c0bab0a6f04c200030bab016c0bac0a6f04c200030bac016c0bac0a7004c200030bac016b0bad0a6f04c100030bad016b0bae0a6e04c000030bae016b0baf0a6e04c000030baf016b0baf0a6f04c000030baf016a0baf0a6f04c000030baf016a0baf0a6f04c000030baf016a0bb00a7004c100030bb001690bb10a6f04bf00030bb101690bb10a6f04bf00030bb101690bb20a6f04bf00030bb201690bb20a6f04be00030bb201680bb30a6f04be00030bb301680bb40a6f04be00030bb401680bb50a6f04bd00030bb501670bb60a6f04bd00030bb601670bb60a6f04bd00030bb601670bb60a7004be00030bb601660bb60a7004bd00030bb60166⟩

theorem packedK4J0W4486_checked : checkPackedProductPage 5594 4 0 packedK4J0W4486 = true := by
  decide +kernel

private theorem packedK4J0W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4486_checked hwLo hwHi

def packedK4J0W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xb8e0a6f04d100030b8e017b0b8e0a7004d100030b8e017a0b8f0a7004d100030b8f017a0b8f0a6f04d000030b8f017a0b900a6e04cf00030b90017a0b900a7004d000030b9001790b910a6f04cf00030b9101790b910a6f04cf00030b9101790b920a7004d000030b9201780b930a7004cf00030b9301780b930a6f04ce00030b9301780b940a6f04ce00030b9401780b950a7004ce00030b9501770b950a7004ce00030b9501770b960a6f04cd00030b9601770b970a7004cd00030b9701760b970a7004cd00030b9701760b970a6f04cc00030b9701760b980a6f04cc00030b9801760b990a6e04cb00030b9901750b990a6e04cb00030b9901750b9a0a6e04cb00030b9a01750b9b0a6f04cb00030b9b01740b9b0a6f04ca00030b9b01740b9c0a6f04ca00030b9c01740b9c0a6f04ca00030b9c01740b9d0a6f04ca00030b9d01730b9e0a6e04c800030b9e01730b9e0a6e04c800030b9e01730b9f0a7004c900030b9f01720b9f0a7004c900030b9f01720b9f0a6f04c700030b9f01720ba00a7004c800030ba001710ba00a7004c800030ba001710ba10a6f04c700030ba101710ba30a6d04c500030ba30171⟩

theorem packedK4J0W4522_checked : checkPackedProductPage 5594 4 0 packedK4J0W4522 = true := by
  decide +kernel

private theorem packedK4J0W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4522_checked hwLo hwHi

def packedK4J0W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xb7a0a6e04d900030b7a01850b7a0a6e04d900030b7a01850b7a0a6e04d900030b7a01850b7b0a6f04da00030b7b01840b7b0a6f04da00030b7b01840b7b0a6f04da00030b7b01840b7c0a6f04d800030b7c01830b7e0a6f04d800030b7e01830b7e0a6e04d800030b7e01830b7e0a6e04d800030b7e01830b7f0a7004d900030b7f01820b7f0a6f04d900030b7f01820b800a6e04d700030b8001820b810a7004d800030b8101810b810a7004d800030b8101810b810a6f04d700030b8101810b830a6f04d600030b8301810b830a7004d700030b8301800b830a6f04d500030b8301800b840a6f04d500030b8401800b840a7004d600030b84017f0b850a6f04d500030b85017f0b850a6f04d500030b85017f0b860a7004d600030b86017e0b860a7004d500030b86017e0b870a6f04d400030b87017e0b890a6e04d300030b89017e0b890a7004d400030b89017d0b890a6f04d300030b89017d0b8a0a6f04d300030b8a017d0b8a0a7004d300030b8a017c0b8b0a6f04d300030b8b017c0b8d0a6f04d100030b8d017c0b8d0a6f04d100030b8d017c0b8d0a6f04d200030b8d017b0b8d0a6f04d100030b8d017b⟩

theorem packedK4J0W4558_checked : checkPackedProductPage 5594 4 0 packedK4J0W4558 = true := by
  decide +kernel

private theorem packedK4J0W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4558_checked hwLo hwHi

def packedK4J0W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xb760a7004dd00030b7601860b770a6f04dc00030b7701860b770a6f04dc00030b7701860b780a7004dc00030b780185⟩

theorem packedK4J0W4594_checked : checkPackedProductPage 5594 4 0 packedK4J0W4594 = true := by
  decide +kernel

private theorem packedK4J0W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4594_checked hwLo hwHi

theorem product_rows_k4_j0_covered5594 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 0 row = true := by
  by_cases hBefore4486 : w < 4486
  · exact packedK4J0W4450_covered hwLo hBefore4486
  by_cases hBefore4522 : w < 4522
  · exact packedK4J0W4486_covered (Nat.le_of_not_gt hBefore4486) hBefore4522
  by_cases hBefore4558 : w < 4558
  · exact packedK4J0W4522_covered (Nat.le_of_not_gt hBefore4522) hBefore4558
  by_cases hBefore4594 : w < 4594
  · exact packedK4J0W4558_covered (Nat.le_of_not_gt hBefore4558) hBefore4594
  exact packedK4J0W4594_covered (Nat.le_of_not_gt hBefore4594) hwHi

def packedK4J1W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xbb70a6f04bc00030bb701660bb70a6e04bb00030bb701660bb80a7004bc00030bb801650bb90a7004bc00030bb901650bb90a6f04bb00030bb901650bba0a7004bc00030bba01640bba0a6f04ba00030bba01640bbb0a6f04ba00030bbb01640bbc0a6f04ba00030bbc01640bbc0a7004ba00030bbc01630bbd0a6f04b900030bbd01630bbe0a6e04b800030bbe01630bbe0a7004b900030bbe01620bbe0a7004b900030bbe01620bbf0a6e04b700030bbf01620bc10a6e04b700030bc101620bc10a7004b800030bc101610bc10a6f04b700030bc101610bc10a6f04b700030bc101610bc20a7004b700030bc201600bc40a6f04b500030bc401600bc40a6f04b500030bc401600bc40a6e04b500030bc401600bc50a7004b600030bc5015f0bc50a7004b600030bc5015f0bc50a6f04b500030bc5015f0bc60a7004b500030bc6015e0bc60a7004b500030bc6015e0bc70a6f04b400030bc7015e0bc80a6e04b300030bc8015e0bc80a7004b400030bc8015d0bc90a6f04b200030bc9015d0bca0a6f04b200030bca015d0bcb0a6f04b200030bcb015c0bcb0a6f04b200030bcb015c0bcb0a6f04b200030bcb015c⟩

theorem packedK4J1W4450_checked : checkPackedProductPage 5594 4 1 packedK4J1W4450 = true := by
  decide +kernel

private theorem packedK4J1W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4450_checked hwLo hwHi

def packedK4J1W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xba40a6f04c600030ba401700ba40a6f04c600030ba401700ba40a6f04c600030ba401700ba40a7004c600030ba4016f0ba50a6f04c500030ba5016f0ba50a6f04c500030ba5016f0ba60a6f04c500030ba6016f0ba60a7004c500030ba6016e0ba70a6f04c500030ba7016e0ba80a6f04c400030ba8016e0ba80a7004c400030ba8016d0ba80a7004c400030ba8016d0ba90a6f04c300030ba9016d0baa0a6f04c200030baa016d0bab0a7004c300030bab016c0bab0a6f04c200030bab016c0bac0a6f04c200030bac016c0bac0a7004c200030bac016b0bad0a6f04c100030bad016b0bae0a6e04c000030bae016b0baf0a6e04c000030baf016b0baf0a6f04c000030baf016a0baf0a6f04c000030baf016a0baf0a6f04c000030baf016a0bb00a7004c100030bb001690bb10a6f04bf00030bb101690bb10a6f04bf00030bb101690bb20a6f04bf00030bb201690bb20a6f04be00030bb201680bb30a6f04be00030bb301680bb40a6f04be00030bb401680bb50a6f04bd00030bb501670bb60a6f04bd00030bb601670bb60a6f04bd00030bb601670bb60a7004be00030bb601660bb60a7004bd00030bb60166⟩

theorem packedK4J1W4486_checked : checkPackedProductPage 5594 4 1 packedK4J1W4486 = true := by
  decide +kernel

private theorem packedK4J1W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4486_checked hwLo hwHi

def packedK4J1W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xb8e0a6f04d100030b8e017b0b8e0a7004d100030b8e017a0b8f0a7004d100030b8f017a0b8f0a6f04d000030b8f017a0b900a6e04cf00030b90017a0b900a7004d000030b9001790b910a6f04cf00030b9101790b910a6f04cf00030b9101790b920a7004d000030b9201780b930a7004cf00030b9301780b930a6f04ce00030b9301780b940a6f04ce00030b9401780b950a7004ce00030b9501770b950a7004ce00030b9501770b960a6f04cd00030b9601770b970a7004cd00030b9701760b970a7004cd00030b9701760b970a6f04cc00030b9701760b980a6f04cc00030b9801760b990a6e04cb00030b9901750b990a6e04cb00030b9901750b9a0a6e04cb00030b9a01750b9b0a6f04cb00030b9b01740b9b0a6f04ca00030b9b01740b9c0a6f04ca00030b9c01740b9c0a6f04ca00030b9c01740b9d0a6f04ca00030b9d01730b9e0a6e04c800030b9e01730b9e0a6e04c800030b9e01730b9f0a7004c900030b9f01720b9f0a7004c900030b9f01720b9f0a6f04c700030b9f01720ba00a7004c800030ba001710ba00a7004c800030ba001710ba10a6f04c700030ba101710ba30a6d04c500030ba30171⟩

theorem packedK4J1W4522_checked : checkPackedProductPage 5594 4 1 packedK4J1W4522 = true := by
  decide +kernel

private theorem packedK4J1W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4522_checked hwLo hwHi

def packedK4J1W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xb7a0a6e04d900030b7a01850b7a0a6e04d900030b7a01850b7a0a6e04d900030b7a01850b7b0a6f04da00030b7b01840b7b0a6f04da00030b7b01840b7b0a6f04da00030b7b01840b7c0a6f04d800030b7c01830b7e0a6f04d800030b7e01830b7e0a6e04d800030b7e01830b7e0a6e04d800030b7e01830b7f0a7004d900030b7f01820b7f0a6f04d900030b7f01820b800a6e04d700030b8001820b810a7004d800030b8101810b810a7004d800030b8101810b810a6f04d700030b8101810b830a6f04d600030b8301810b830a7004d700030b8301800b830a6f04d500030b8301800b840a6f04d500030b8401800b840a7004d600030b84017f0b850a6f04d500030b85017f0b850a6f04d500030b85017f0b860a7004d600030b86017e0b860a7004d500030b86017e0b870a6f04d400030b87017e0b890a6e04d300030b89017e0b890a7004d400030b89017d0b890a6f04d300030b89017d0b8a0a6f04d300030b8a017d0b8a0a7004d300030b8a017c0b8b0a6f04d300030b8b017c0b8d0a6f04d100030b8d017c0b8d0a6f04d100030b8d017c0b8d0a6f04d200030b8d017b0b8d0a6f04d100030b8d017b⟩

theorem packedK4J1W4558_checked : checkPackedProductPage 5594 4 1 packedK4J1W4558 = true := by
  decide +kernel

private theorem packedK4J1W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4558_checked hwLo hwHi

def packedK4J1W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xb760a7004dd00030b7601860b770a6f04dc00030b7701860b770a6f04dc00030b7701860b780a7004dc00030b780185⟩

theorem packedK4J1W4594_checked : checkPackedProductPage 5594 4 1 packedK4J1W4594 = true := by
  decide +kernel

private theorem packedK4J1W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4594_checked hwLo hwHi

theorem product_rows_k4_j1_covered5594 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 1 row = true := by
  by_cases hBefore4486 : w < 4486
  · exact packedK4J1W4450_covered hwLo hBefore4486
  by_cases hBefore4522 : w < 4522
  · exact packedK4J1W4486_covered (Nat.le_of_not_gt hBefore4486) hBefore4522
  by_cases hBefore4558 : w < 4558
  · exact packedK4J1W4522_covered (Nat.le_of_not_gt hBefore4522) hBefore4558
  by_cases hBefore4594 : w < 4594
  · exact packedK4J1W4558_covered (Nat.le_of_not_gt hBefore4558) hBefore4594
  exact packedK4J1W4594_covered (Nat.le_of_not_gt hBefore4594) hwHi

def packedK4J2W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xbb70a6e04bb00030bb701660bb70a6d04ba00030bb701660bb80a6e04bb00030bb801650bb90a6e04bb00030bb901650bb90a6d04ba00030bb901650bba0a6f04bb00030bba01640bba0a6e04b900030bba01640bbb0a6e04b900030bbb01640bbc0a6e04b900030bbc01640bbc0a6e04b900030bbc01630bbd0a6e04b800030bbd01630bbe0a6d04b700030bbe01630bbe0a6e04b800030bbe01620bbe0a6e04b800030bbe01620bbf0a6d04b600030bbf01620bc10a6d04b600030bc101620bc10a6e04b700030bc101610bc10a6e04b600030bc101610bc10a6e04b600030bc101610bc20a6e04b600030bc201600bc40a6d04b400030bc401600bc40a6d04b400030bc401600bc40a6d04b400030bc401600bc50a6e04b500030bc5015f0bc50a6e04b500030bc5015f0bc50a6e04b400030bc5015f0bc60a6e04b400030bc6015e0bc60a6e04b400030bc6015e0bc70a6e04b300030bc7015e0bc80a6d04b200030bc8015e0bc80a6e04b300030bc8015d0bc90a6d04b100030bc9015d0bca0a6d04b100030bca015d0bcb0a6e04b100030bcb015c0bcb0a6d04b100030bcb015c0bcb0a6d04b100030bcb015c⟩

theorem packedK4J2W4450_checked : checkPackedProductPage 5594 4 2 packedK4J2W4450 = true := by
  decide +kernel

private theorem packedK4J2W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4450_checked hwLo hwHi

def packedK4J2W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xba40a6d04c500030ba401700ba40a6d04c500030ba401700ba40a6d04c500030ba401700ba40a6e04c500030ba4016f0ba50a6e04c400030ba5016f0ba50a6e04c400030ba5016f0ba60a6e04c400030ba6016f0ba60a6e04c400030ba6016e0ba70a6e04c400030ba7016e0ba80a6e04c300030ba8016e0ba80a6e04c300030ba8016d0ba80a6e04c300030ba8016d0ba90a6e04c200030ba9016d0baa0a6d04c100030baa016d0bab0a6e04c200030bab016c0bab0a6e04c100030bab016c0bac0a6e04c100030bac016c0bac0a6e04c100030bac016b0bad0a6e04c000030bad016b0bae0a6d04bf00030bae016b0baf0a6d04bf00030baf016b0baf0a6d04bf00030baf016a0baf0a6d04bf00030baf016a0baf0a6d04bf00030baf016a0bb00a6f04c000030bb001690bb10a6e04be00030bb101690bb10a6d04be00030bb101690bb20a6d04be00030bb201690bb20a6e04bd00030bb201680bb30a6e04bd00030bb301680bb40a6d04bd00030bb401680bb50a6e04bc00030bb501670bb60a6d04bc00030bb601670bb60a6d04bc00030bb601670bb60a6f04bd00030bb601660bb60a6e04bc00030bb60166⟩

theorem packedK4J2W4486_checked : checkPackedProductPage 5594 4 2 packedK4J2W4486 = true := by
  decide +kernel

private theorem packedK4J2W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4486_checked hwLo hwHi

def packedK4J2W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xb8e0a6e04d000030b8e017b0b8e0a6e04d000030b8e017a0b8f0a6e04d000030b8f017a0b8f0a6d04cf00030b8f017a0b900a6d04ce00030b90017a0b900a6e04cf00030b9001790b910a6e04ce00030b9101790b910a6d04ce00030b9101790b920a6f04cf00030b9201780b930a6e04ce00030b9301780b930a6e04cd00030b9301780b940a6d04cd00030b9401780b950a6e04cd00030b9501770b950a6e04cd00030b9501770b960a6e04cc00030b9601770b970a6e04cc00030b9701760b970a6e04cc00030b9701760b970a6e04cb00030b9701760b980a6d04cb00030b9801760b990a6d04ca00030b9901750b990a6d04ca00030b9901750b9a0a6d04ca00030b9a01750b9b0a6e04ca00030b9b01740b9b0a6e04c900030b9b01740b9c0a6e04c900030b9c01740b9c0a6d04c900030b9c01740b9d0a6e04c900030b9d01730b9e0a6d04c700030b9e01730b9e0a6d04c700030b9e01730b9f0a6e04c800030b9f01720b9f0a6e04c800030b9f01720b9f0a6d04c600030b9f01720ba00a6e04c700030ba001710ba00a6e04c700030ba001710ba10a6e04c600030ba101710ba30a6c04c400030ba30171⟩

theorem packedK4J2W4522_checked : checkPackedProductPage 5594 4 2 packedK4J2W4522 = true := by
  decide +kernel

private theorem packedK4J2W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4522_checked hwLo hwHi

def packedK4J2W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xb7a0a6c04d800030b7a01850b7a0a6c04d800030b7a01850b7a0a6c04d800030b7a01850b7b0a6d04d900030b7b01840b7b0a6d04d900030b7b01840b7b0a6d04d900030b7b01840b7c0a6d04d700030b7c01830b7e0a6d04d700030b7e01830b7e0a6d04d700030b7e01830b7e0a6d04d700030b7e01830b7f0a6e04d800030b7f01820b7f0a6e04d800030b7f01820b800a6d04d600030b8001820b810a6e04d700030b8101810b810a6e04d700030b8101810b810a6e04d600030b8101810b830a6d04d500030b8301810b830a6e04d600030b8301800b830a6d04d400030b8301800b840a6d04d400030b8401800b840a6e04d500030b84017f0b850a6e04d400030b85017f0b850a6e04d400030b85017f0b860a6f04d500030b86017e0b860a6e04d400030b86017e0b870a6e04d300030b87017e0b890a6d04d200030b89017e0b890a6e04d300030b89017d0b890a6e04d200030b89017d0b8a0a6d04d200030b8a017d0b8a0a6e04d200030b8a017c0b8b0a6e04d200030b8b017c0b8d0a6d04d000030b8d017c0b8d0a6d04d000030b8d017c0b8d0a6e04d100030b8d017b0b8d0a6e04d000030b8d017b⟩

theorem packedK4J2W4558_checked : checkPackedProductPage 5594 4 2 packedK4J2W4558 = true := by
  decide +kernel

private theorem packedK4J2W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4558_checked hwLo hwHi

def packedK4J2W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xb760a6e04dc00030b7601860b770a6e04db00030b7701860b770a6e04db00030b7701860b780a6e04db00030b780185⟩

theorem packedK4J2W4594_checked : checkPackedProductPage 5594 4 2 packedK4J2W4594 = true := by
  decide +kernel

private theorem packedK4J2W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4594_checked hwLo hwHi

theorem product_rows_k4_j2_covered5594 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 2 row = true := by
  by_cases hBefore4486 : w < 4486
  · exact packedK4J2W4450_covered hwLo hBefore4486
  by_cases hBefore4522 : w < 4522
  · exact packedK4J2W4486_covered (Nat.le_of_not_gt hBefore4486) hBefore4522
  by_cases hBefore4558 : w < 4558
  · exact packedK4J2W4522_covered (Nat.le_of_not_gt hBefore4522) hBefore4558
  by_cases hBefore4594 : w < 4594
  · exact packedK4J2W4558_covered (Nat.le_of_not_gt hBefore4558) hBefore4594
  exact packedK4J2W4594_covered (Nat.le_of_not_gt hBefore4594) hwHi

def packedK4J3W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xbb70ab104e800030bb701660bb70ab004e700030bb701660bb80ab204e800030bb801650bb90ab204e800030bb901650bb90ab104e700030bb901650bba0ab204e800030bba01640bba0ab104e600030bba01640bbb0ab104e600030bbb01640bbc0ab104e600030bbc01640bbc0ab204e600030bbc01630bbd0ab104e500030bbd01630bbe0ab004e400030bbe01630bbe0ab204e500030bbe01620bbe0ab204e500030bbe01620bbf0ab104e300030bbf01620bc10ab104e300030bc101620bc10ab204e400030bc101610bc10ab104e300030bc101610bc10ab104e300030bc101610bc20ab204e300030bc201600bc40ab004e100030bc401600bc40ab004e100030bc401600bc40ab004e100030bc401600bc50ab204e200030bc5015f0bc50ab204e200030bc5015f0bc50ab104e100030bc5015f0bc60ab204e100030bc6015e0bc60ab204e100030bc6015e0bc70ab104e000030bc7015e0bc80ab004df00030bc8015e0bc80ab204e000030bc8015d0bc90ab104de00030bc9015d0bca0ab004de00030bca015d0bcb0ab104de00030bcb015c0bcb0ab104de00030bcb015c0bcb0ab104de00030bcb015c⟩

theorem packedK4J3W4450_checked : checkPackedProductPage 5594 4 3 packedK4J3W4450 = true := by
  decide +kernel

private theorem packedK4J3W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4450_checked hwLo hwHi

def packedK4J3W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xba40ab104f200030ba401700ba40ab104f200030ba401700ba40ab104f200030ba401700ba40ab104f200030ba4016f0ba50ab104f100030ba5016f0ba50ab104f100030ba5016f0ba60ab104f100030ba6016f0ba60ab204f100030ba6016e0ba70ab204f100030ba7016e0ba80ab104f000030ba8016e0ba80ab204f000030ba8016d0ba80ab204f000030ba8016d0ba90ab104ef00030ba9016d0baa0ab104ee00030baa016d0bab0ab204ef00030bab016c0bab0ab104ee00030bab016c0bac0ab104ee00030bac016c0bac0ab204ee00030bac016b0bad0ab104ed00030bad016b0bae0ab104ec00030bae016b0baf0ab104ec00030baf016b0baf0ab104ec00030baf016a0baf0ab104ec00030baf016a0baf0ab104ec00030baf016a0bb00ab204ed00030bb001690bb10ab104eb00030bb101690bb10ab104eb00030bb101690bb20ab104eb00030bb201690bb20ab104ea00030bb201680bb30ab104ea00030bb301680bb40ab104ea00030bb401680bb50ab104e900030bb501670bb60ab104e900030bb601670bb60ab104e900030bb601670bb60ab204ea00030bb601660bb60ab204e900030bb60166⟩

theorem packedK4J3W4486_checked : checkPackedProductPage 5594 4 3 packedK4J3W4486 = true := by
  decide +kernel

private theorem packedK4J3W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4486_checked hwLo hwHi

def packedK4J3W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xb8e0ab104fd00030b8e017b0b8e0ab204fd00030b8e017a0b8f0ab204fd00030b8f017a0b8f0ab104fc00030b8f017a0b900ab104fb00030b90017a0b900ab204fc00030b9001790b910ab104fb00030b9101790b910ab104fb00030b9101790b920ab204fc00030b9201780b930ab204fb00030b9301780b930ab104fa00030b9301780b940ab104fa00030b9401780b950ab204fa00030b9501770b950ab204fa00030b9501770b960ab104f900030b9601770b970ab204f900030b9701760b970ab204f900030b9701760b970ab104f800030b9701760b980ab104f800030b9801760b990ab104f700030b9901750b990ab104f700030b9901750b9a0ab104f700030b9a01750b9b0ab204f700030b9b01740b9b0ab104f600030b9b01740b9c0ab104f600030b9c01740b9c0ab104f600030b9c01740b9d0ab204f600030b9d01730b9e0ab104f400030b9e01730b9e0ab004f400030b9e01730b9f0ab204f500030b9f01720b9f0ab204f500030b9f01720b9f0ab104f300030b9f01720ba00ab204f400030ba001710ba00ab204f400030ba001710ba10ab104f300030ba101710ba30ab004f100030ba30171⟩

theorem packedK4J3W4522_checked : checkPackedProductPage 5594 4 3 packedK4J3W4522 = true := by
  decide +kernel

private theorem packedK4J3W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4522_checked hwLo hwHi

def packedK4J3W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xb7a0ab0050500030b7a01850b7a0ab0050500030b7a01850b7a0ab0050500030b7a01850b7b0ab1050600030b7b01840b7b0ab1050600030b7b01840b7b0ab1050600030b7b01840b7c0ab1050400030b7c01830b7e0ab1050400030b7e01830b7e0ab1050400030b7e01830b7e0ab0050400030b7e01830b7f0ab2050500030b7f01820b7f0ab2050500030b7f01820b800ab1050300030b8001820b810ab2050400030b8101810b810ab2050400030b8101810b810ab0050300030b8101810b830ab0050200030b8301810b830ab1050300030b8301800b830ab1050100030b8301800b840ab1050100030b8401800b840ab2050200030b84017f0b850ab1050100030b85017f0b850ab1050100030b85017f0b860ab2050200030b86017e0b860ab2050100030b86017e0b870ab1050000030b87017e0b890ab004ff00030b89017e0b890ab2050000030b89017d0b890ab104ff00030b89017d0b8a0ab104ff00030b8a017d0b8a0ab204ff00030b8a017c0b8b0ab204ff00030b8b017c0b8d0ab104fd00030b8d017c0b8d0ab004fd00030b8d017c0b8d0ab204fe00030b8d017b0b8d0ab104fd00030b8d017b⟩

theorem packedK4J3W4558_checked : checkPackedProductPage 5594 4 3 packedK4J3W4558 = true := by
  decide +kernel

private theorem packedK4J3W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4558_checked hwLo hwHi

def packedK4J3W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xb760ab2050900030b7601860b770ab1050800030b7701860b770ab1050800030b7701860b780ab2050800030b780185⟩

theorem packedK4J3W4594_checked : checkPackedProductPage 5594 4 3 packedK4J3W4594 = true := by
  decide +kernel

private theorem packedK4J3W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4594_checked hwLo hwHi

theorem product_rows_k4_j3_covered5594 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 4 3 row = true := by
  by_cases hBefore4486 : w < 4486
  · exact packedK4J3W4450_covered hwLo hBefore4486
  by_cases hBefore4522 : w < 4522
  · exact packedK4J3W4486_covered (Nat.le_of_not_gt hBefore4486) hBefore4522
  by_cases hBefore4558 : w < 4558
  · exact packedK4J3W4522_covered (Nat.le_of_not_gt hBefore4522) hBefore4558
  by_cases hBefore4594 : w < 4594
  · exact packedK4J3W4558_covered (Nat.le_of_not_gt hBefore4558) hBefore4594
  exact packedK4J3W4594_covered (Nat.le_of_not_gt hBefore4594) hwHi

def packedK5J0W4598 : PackedProductTerminalPage :=
  ⟨4598, 36, 3, 0xb610a2d04ba00030b6101910b620a2e04bb00030b6201900b630a2d04ba00030b6301900b640a2d04b900030b6401900b640a2c04b900030b6401900b660a2c04b800030b66018f0b670a2c04b800030b67018f0b670a2c04b800030b67018f0b670a2e04b900030b67018e0b670a2d04b800030b67018e0b680a2d04b800030b68018e0b680a2d04b800030b68018e0b680a2e04b800030b68018d0b690a2e04b800030b69018d0b690a2d04b700030b69018d0b6a0a2d04b700030b6a018c0b6b0a2d04b700030b6b018c0b6b0a2c04b500030b6b018c0b6c0a2e04b600030b6c018b0b6c0a2e04b600030b6c018b0b6d0a2d04b500030b6d018b0b6d0a2d04b500030b6d018b0b6e0a2e04b500030b6e018a0b6f0a2e04b500030b6f018a0b6f0a2d04b300030b6f018a0b700a2e04b400030b7001890b710a2e04b400030b7101890b720a2d04b200030b7201890b720a2d04b200030b7201890b720a2e04b300030b7201880b730a2d04b200030b7301880b750a2d04b100030b7501880b750a2e04b200030b7501870b750a2d04b100030b7501870b760a2c04b000030b7601870b760a2c04b000030b760187⟩

theorem packedK5J0W4598_checked : checkPackedProductPage 5594 5 0 packedK5J0W4598 = true := by
  decide +kernel

private theorem packedK5J0W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4598_checked hwLo hwHi

def packedK5J0W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xb4d0a2e04c600030b4d019b0b4d0a2d04c500030b4d019b0b4e0a2d04c500030b4e019b0b4e0a2d04c500030b4e019a0b4f0a2d04c400030b4f019a0b500a2d04c300030b50019a0b500a2e04c400030b5001990b510a2d04c400030b5101990b510a2d04c300030b5101990b520a2d04c300030b5201990b520a2e04c300030b5201980b530a2e04c300030b5301980b540a2d04c200030b5401980b540a2e04c200030b5401970b550a2d04c100030b5501970b560a2d04c100030b5601970b560a2e04c100030b5601960b580a2d04c000030b5801960b580a2d04c000030b5801960b590a2c04bf00030b5901960b590a2e04c000030b5901950b590a2d04bf00030b5901950b590a2d04bf00030b5901950b5b0a2e04bf00030b5b01940b5b0a2e04bf00030b5b01940b5b0a2d04bd00030b5b01940b5c0a2c04bd00030b5c01940b5c0a2e04be00030b5c01930b5d0a2d04bd00030b5d01930b5d0a2c04bc00030b5d01930b5e0a2d04bc00030b5e01920b5f0a2d04bc00030b5f01920b5f0a2d04bc00030b5f01920b600a2d04bb00030b6001920b600a2e04bc00030b6001910b610a2d04bc00030b610191⟩

theorem packedK5J0W4634_checked : checkPackedProductPage 5594 5 0 packedK5J0W4634 = true := by
  decide +kernel

private theorem packedK5J0W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4634_checked hwLo hwHi

def packedK5J0W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xb380a2c04cf00030b3801a60b390a2e04d000030b3901a50b390a2d04cf00030b3901a50b390a2d04cf00030b3901a50b3a0a2e04cf00030b3a01a40b3b0a2c04ce00030b3b01a40b3b0a2c04ce00030b3b01a40b3c0a2d04ce00030b3c01a30b3c0a2d04ce00030b3c01a30b3d0a2d04cd00030b3d01a30b3e0a2d04cc00030b3e01a30b3f0a2e04cd00030b3f01a20b3f0a2e04cd00030b3f01a20b400a2c04cb00030b4001a20b400a2e04cc00030b4001a10b400a2e04cc00030b4001a10b410a2d04cb00030b4101a10b420a2d04cb00030b4201a10b430a2e04cb00030b4301a00b430a2e04cb00030b4301a00b440a2d04ca00030b4401a00b440a2e04ca00030b44019f0b450a2d04c900030b45019f0b450a2d04c900030b45019f0b460a2d04c900030b46019f0b460a2e04c900030b46019e0b470a2d04c800030b47019e0b470a2d04c800030b47019e0b480a2e04c800030b48019d0b490a2d04c800030b49019d0b490a2d04c700030b49019d0b4a0a2c04c500030b4a019d0b4b0a2d04c600030b4b019c0b4b0a2d04c600030b4b019c0b4b0a2d04c600030b4b019c0b4c0a2e04c600030b4c019b⟩

theorem packedK5J0W4670_checked : checkPackedProductPage 5594 5 0 packedK5J0W4670 = true := by
  decide +kernel

private theorem packedK5J0W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4670_checked hwLo hwHi

def packedK5J0W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb230a2d04da00030b2301b00b240a2d04da00030b2401b00b240a2e04da00030b2401af0b250a2d04d900030b2501af0b260a2d04d900030b2601af0b260a2e04da00030b2601ae0b260a2d04d800030b2601ae0b270a2d04d800030b2701ae0b280a2d04d800030b2801ae0b280a2e04d800030b2801ad0b290a2e04d800030b2901ad0b2a0a2c04d600030b2a01ad0b2a0a2e04d700030b2a01ac0b2b0a2e04d700030b2b01ac0b2d0a2c04d500030b2d01ac0b2d0a2b04d400030b2d01ac0b2e0a2d04d500030b2e01ab0b2e0a2d04d500030b2e01ab0b2e0a2c04d300030b2e01ab0b2f0a2d04d400030b2f01aa0b2f0a2d04d400030b2f01aa0b2f0a2d04d400030b2f01aa0b300a2d04d400030b3001aa0b320a2d04d300030b3201a90b320a2d04d300030b3201a90b320a2c04d200030b3201a90b330a2e04d300030b3301a80b330a2e04d300030b3301a80b330a2d04d200030b3301a80b340a2c04d100030b3401a80b340a2e04d200030b3401a70b350a2e04d200030b3501a70b360a2d04d100030b3601a70b360a2e04d100030b3601a60b370a2e04d100030b3701a60b370a2d04d000030b3701a6⟩

theorem packedK5J0W4706_checked : checkPackedProductPage 5594 5 0 packedK5J0W4706 = true := by
  decide +kernel

private theorem packedK5J0W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4706_checked hwLo hwHi

def packedK5J0W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb0f0a2e04e500030b0f01ba0b0f0a2d04e400030b0f01ba0b100a2d04e400030b1001ba0b100a2d04e300030b1001b90b110a2d04e300030b1101b90b110a2d04e300030b1101b90b120a2c04e200030b1201b90b120a2e04e300030b1201b80b130a2d04e200030b1301b80b140a2d04e200030b1401b80b140a2e04e200030b1401b70b150a2d04e100030b1501b70b150a2d04e100030b1501b70b170a2c04df00030b1701b70b180a2d04e000030b1801b60b180a2d04e000030b1801b60b180a2c04df00030b1801b60b180a2d04e000030b1801b50b190a2d04e000030b1901b50b1a0a2d04de00030b1a01b50b1b0a2c04de00030b1b01b50b1b0a2e04df00030b1b01b40b1b0a2d04de00030b1b01b40b1c0a2d04de00030b1c01b40b1c0a2e04de00030b1c01b30b1d0a2e04de00030b1d01b30b1d0a2d04dc00030b1d01b30b1e0a2c04dc00030b1e01b30b1e0a2e04dd00030b1e01b20b1f0a2e04dd00030b1f01b20b200a2d04dc00030b2001b20b200a2e04dc00030b2001b10b210a2e04dc00030b2101b10b210a2d04db00030b2101b10b230a2e04db00030b2301b00b230a2e04db00030b2301b0⟩

theorem packedK5J0W4742_checked : checkPackedProductPage 5594 5 0 packedK5J0W4742 = true := by
  decide +kernel

private theorem packedK5J0W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4742_checked hwLo hwHi

def packedK5J0W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xafa0a2d04ef00030afa01c50afa0a2e04ef00030afa01c40afb0a2e04ef00030afb01c40afc0a2c04ed00030afc01c40afc0a2c04ed00030afc01c40afd0a2e04ee00030afd01c30afd0a2d04ed00030afd01c30aff0a2d04ec00030aff01c30aff0a2e04ed00030aff01c20aff0a2d04eb00030aff01c20b000a2c04eb00030b0001c20b000a2c04eb00030b0001c20b000a2e04ec00030b0001c10b010a2e04ec00030b0101c10b020a2d04eb00030b0201c10b020a2e04eb00030b0201c00b030a2d04eb00030b0301c00b040a2d04ea00030b0401c00b050a2c04e900030b0501c00b050a2e04ea00030b0501bf0b050a2d04e900030b0501bf0b050a2d04e900030b0501bf0b060a2e04ea00030b0601be0b070a2e04e900030b0701be0b070a2d04e800030b0701be0b080a2c04e700030b0801be0b080a2e04e800030b0801bd0b090a2e04e800030b0901bd0b0a0a2d04e700030b0a01bd0b0c0a2d04e600030b0c01bc0b0c0a2d04e600030b0c01bc0b0c0a2d04e600030b0c01bc0b0c0a2e04e600030b0c01bb0b0d0a2e04e600030b0d01bb0b0d0a2e04e600030b0d01bb0b0e0a2c04e400030b0e01bb⟩

theorem packedK5J0W4778_checked : checkPackedProductPage 5594 5 0 packedK5J0W4778 = true := by
  decide +kernel

private theorem packedK5J0W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4778_checked hwLo hwHi

def packedK5J0W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xae50a2e04fa00030ae501cf0ae50a2d04f900030ae501cf0ae60a2c04f800030ae601cf0ae60a2e04f900030ae601ce0ae70a2d04f900030ae701ce0ae80a2d04f800030ae801ce0ae80a2e04f800030ae801cd0ae90a2e04f800030ae901cd0ae90a2d04f700030ae901cd0aea0a2c04f600030aea01cd0aeb0a2e04f700030aeb01cc0aeb0a2e04f700030aeb01cc0aeb0a2d04f600030aeb01cc0aec0a2d04f500030aec01cb0aed0a2d04f500030aed01cb0aee0a2d04f500030aee01cb0aee0a2c04f500030aee01cb0aee0a2d04f500030aee01ca0aef0a2d04f400030aef01ca0af00a2d04f400030af001ca0af10a2e04f400030af101c90af10a2e04f400030af101c90af20a2d04f300030af201c90af20a2e04f300030af201c80af20a2e04f300030af201c80af30a2d04f200030af301c80af40a2d04f100030af401c80af40a2e04f200030af401c70af60a2d04f100030af601c70af60a2d04f100030af601c70af60a2e04f100030af601c60af70a2e04f100030af701c60af70a2d04f000030af701c60af80a2d04f000030af801c60af80a2e04f000030af801c50af90a2d04f000030af901c5⟩

theorem packedK5J0W4814_checked : checkPackedProductPage 5594 5 0 packedK5J0W4814 = true := by
  decide +kernel

private theorem packedK5J0W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4814_checked hwLo hwHi

def packedK5J0W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xad00a2d050400030ad001da0ad10a2d050300030ad101d90ad20a2d050300030ad201d90ad20a2d050300030ad201d90ad20a2d050200030ad201d80ad30a2d050200030ad301d80ad30a2d050200030ad301d80ad40a2b04ff00030ad401d80ad50a2c050000030ad501d70ad50a2c050000030ad501d70ad60a2c050000030ad601d70ad60a2e050100030ad601d60ad70a2e050100030ad701d60ad70a2d050000030ad701d60ad90a2e050000030ad901d50ad90a2e050000030ad901d50ad90a2d04ff00030ad901d50ad90a2d04ff00030ad901d50ada0a2e04ff00030ada01d40adb0a2d04ff00030adb01d40adc0a2d04fe00030adc01d40adc0a2e04fe00030adc01d30add0a2e04fe00030add01d30ade0a2d04fd00030ade01d30ade0a2c04fd00030ade01d30ade0a2d04fd00030ade01d20adf0a2d04fd00030adf01d20adf0a2d04fc00030adf01d20ae00a2e04fc00030ae001d10ae10a2e04fc00030ae101d10ae10a2d04fb00030ae101d10ae20a2c04fa00030ae201d10ae20a2e04fb00030ae201d00ae30a2d04fa00030ae301d00ae40a2d04fa00030ae401d00ae40a2e04fa00030ae401cf⟩

theorem packedK5J0W4850_checked : checkPackedProductPage 5594 5 0 packedK5J0W4850 = true := by
  decide +kernel

private theorem packedK5J0W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4850_checked hwLo hwHi

def packedK5J0W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xabc0a2d050e00030abc01e40abc0a2d050e00030abc01e40abc0a2e050e00030abc01e30abd0a2e050e00030abd01e30abd0a2c050b00030abd01e30abe0a2c050b00030abe01e30ac00a2d050c00030ac001e20ac00a2c050b00030ac001e20ac00a2c050b00030ac001e20ac10a2e050c00030ac101e10ac10a2e050c00030ac101e10ac10a2d050b00030ac101e10ac20a2e050c00030ac201e00ac20a2e050b00030ac201e00ac30a2d050a00030ac301e00ac40a2d050900030ac401e00ac40a2e050a00030ac401df0ac50a2d050900030ac501df0ac60a2d050900030ac601df0ac60a2d050800030ac601de0ac70a2d050800030ac701de0ac80a2d050800030ac801de0ac80a2d050800030ac801de0ac80a2d050800030ac801dd0ac90a2d050700030ac901dd0aca0a2d050700030aca01dd0aca0a2d050800030aca01dc0acb0a2d050700030acb01dc0acb0a2d050600030acb01dc0acc0a2d050600030acc01dc0acc0a2e050600030acc01db0acd0a2d050500030acd01db0acd0a2d050500030acd01db0ace0a2e050500030ace01da0acf0a2d050400030acf01da0ad00a2d050400030ad001da⟩

theorem packedK5J0W4886_checked : checkPackedProductPage 5594 5 0 packedK5J0W4886 = true := by
  decide +kernel

private theorem packedK5J0W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4886_checked hwLo hwHi

def packedK5J0W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xab40a2e051300030ab401e70ab40a2e051300030ab401e70ab50a2e051200030ab501e70ab50a2d051100030ab501e70ab60a2d051100030ab601e70ab70a2e051100030ab701e60ab70a2e051100030ab701e60ab80a2d051000030ab801e60ab80a2e051100030ab801e50ab90a2e051000030ab901e50ab90a2d050f00030ab901e50aba0a2d050f00030aba01e50abb0a2d050e00030abb01e4⟩

theorem packedK5J0W4922_checked : checkPackedProductPage 5594 5 0 packedK5J0W4922 = true := by
  decide +kernel

private theorem packedK5J0W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4922_checked hwLo hwHi

theorem product_rows_k5_j0_covered5594 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 0 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact packedK5J0W4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact packedK5J0W4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact packedK5J0W4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact packedK5J0W4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact packedK5J0W4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact packedK5J0W4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact packedK5J0W4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact packedK5J0W4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact packedK5J0W4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact packedK5J0W4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

def packedK5J1W4598 : PackedProductTerminalPage :=
  ⟨4598, 36, 3, 0xb610a2e04bb00030b6101910b620a2f04bc00030b6201900b630a2f04bb00030b6301900b640a2e04ba00030b6401900b640a2e04ba00030b6401900b660a2e04b900030b66018f0b670a2e04b900030b67018f0b670a2e04b900030b67018f0b670a2f04ba00030b67018e0b670a2f04b900030b67018e0b680a2f04b900030b68018e0b680a2e04b900030b68018e0b680a2f04b900030b68018d0b690a2f04b900030b69018d0b690a2e04b800030b69018d0b6a0a2f04b800030b6a018c0b6b0a2f04b800030b6b018c0b6b0a2e04b600030b6b018c0b6c0a2f04b700030b6c018b0b6c0a2f04b700030b6c018b0b6d0a2e04b600030b6d018b0b6d0a2e04b600030b6d018b0b6e0a2f04b600030b6e018a0b6f0a2f04b600030b6f018a0b6f0a2e04b400030b6f018a0b700a2f04b500030b7001890b710a2f04b500030b7101890b720a2e04b300030b7201890b720a2e04b300030b7201890b720a2f04b400030b7201880b730a2e04b300030b7301880b750a2e04b200030b7501880b750a2f04b300030b7501870b750a2f04b200030b7501870b760a2e04b100030b7601870b760a2e04b100030b760187⟩

theorem packedK5J1W4598_checked : checkPackedProductPage 5594 5 1 packedK5J1W4598 = true := by
  decide +kernel

private theorem packedK5J1W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4598_checked hwLo hwHi

def packedK5J1W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xb4d0a2f04c700030b4d019b0b4d0a2f04c600030b4d019b0b4e0a2e04c600030b4e019b0b4e0a2f04c600030b4e019a0b4f0a2e04c500030b4f019a0b500a2e04c400030b50019a0b500a2f04c500030b5001990b510a2f04c500030b5101990b510a2e04c400030b5101990b520a2e04c400030b5201990b520a2f04c400030b5201980b530a2f04c400030b5301980b540a2f04c300030b5401980b540a2f04c300030b5401970b550a2f04c200030b5501970b560a2e04c200030b5601970b560a2f04c200030b5601960b580a2f04c100030b5801960b580a2f04c100030b5801960b590a2e04c000030b5901960b590a2f04c100030b5901950b590a2f04c000030b5901950b590a2f04c000030b5901950b5b0a2f04c000030b5b01940b5b0a2f04c000030b5b01940b5b0a2e04be00030b5b01940b5c0a2e04be00030b5c01940b5c0a2f04bf00030b5c01930b5d0a2f04be00030b5d01930b5d0a2e04bd00030b5d01930b5e0a2f04bd00030b5e01920b5f0a2f04bd00030b5f01920b5f0a2f04bd00030b5f01920b600a2e04bc00030b6001920b600a2f04bd00030b6001910b610a2f04bd00030b610191⟩

theorem packedK5J1W4634_checked : checkPackedProductPage 5594 5 1 packedK5J1W4634 = true := by
  decide +kernel

private theorem packedK5J1W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4634_checked hwLo hwHi

def packedK5J1W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xb380a2e04d000030b3801a60b390a2f04d100030b3901a50b390a2f04d000030b3901a50b390a2f04d000030b3901a50b3a0a2f04d000030b3a01a40b3b0a2e04cf00030b3b01a40b3b0a2e04cf00030b3b01a40b3c0a2f04cf00030b3c01a30b3c0a2f04cf00030b3c01a30b3d0a2e04ce00030b3d01a30b3e0a2e04cd00030b3e01a30b3f0a2f04ce00030b3f01a20b3f0a2f04ce00030b3f01a20b400a2e04cc00030b4001a20b400a2f04cd00030b4001a10b400a2f04cd00030b4001a10b410a2f04cc00030b4101a10b420a2f04cc00030b4201a10b430a2f04cc00030b4301a00b430a2f04cc00030b4301a00b440a2f04cb00030b4401a00b440a2f04cb00030b44019f0b450a2f04ca00030b45019f0b450a2f04ca00030b45019f0b460a2f04ca00030b46019f0b460a2f04ca00030b46019e0b470a2f04c900030b47019e0b470a2e04c900030b47019e0b480a2f04c900030b48019d0b490a2f04c900030b49019d0b490a2e04c800030b49019d0b4a0a2d04c600030b4a019d0b4b0a2f04c700030b4b019c0b4b0a2f04c700030b4b019c0b4b0a2e04c700030b4b019c0b4c0a2f04c700030b4c019b⟩

theorem packedK5J1W4670_checked : checkPackedProductPage 5594 5 1 packedK5J1W4670 = true := by
  decide +kernel

private theorem packedK5J1W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4670_checked hwLo hwHi

def packedK5J1W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb230a2f04db00030b2301b00b240a2f04db00030b2401b00b240a2f04db00030b2401af0b250a2e04da00030b2501af0b260a2e04da00030b2601af0b260a3004db00030b2601ae0b260a2f04d900030b2601ae0b270a2f04d900030b2701ae0b280a2f04d900030b2801ae0b280a2f04d900030b2801ad0b290a2f04d900030b2901ad0b2a0a2e04d700030b2a01ad0b2a0a2f04d800030b2a01ac0b2b0a2f04d800030b2b01ac0b2d0a2e04d600030b2d01ac0b2d0a2d04d500030b2d01ac0b2e0a2f04d600030b2e01ab0b2e0a2f04d600030b2e01ab0b2e0a2d04d400030b2e01ab0b2f0a2f04d500030b2f01aa0b2f0a2f04d500030b2f01aa0b2f0a2f04d500030b2f01aa0b300a2f04d500030b3001aa0b320a2f04d400030b3201a90b320a2f04d400030b3201a90b320a2e04d300030b3201a90b330a2f04d400030b3301a80b330a2f04d400030b3301a80b330a2f04d300030b3301a80b340a2e04d200030b3401a80b340a2f04d300030b3401a70b350a2f04d300030b3501a70b360a2f04d200030b3601a70b360a2f04d200030b3601a60b370a2f04d200030b3701a60b370a2f04d100030b3701a6⟩

theorem packedK5J1W4706_checked : checkPackedProductPage 5594 5 1 packedK5J1W4706 = true := by
  decide +kernel

private theorem packedK5J1W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4706_checked hwLo hwHi

def packedK5J1W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb0f0a2f04e600030b0f01ba0b0f0a2f04e500030b0f01ba0b100a2f04e500030b1001ba0b100a2f04e400030b1001b90b110a2f04e400030b1101b90b110a2f04e400030b1101b90b120a2e04e300030b1201b90b120a2f04e400030b1201b80b130a2f04e300030b1301b80b140a2f04e300030b1401b80b140a2f04e300030b1401b70b150a2f04e200030b1501b70b150a2f04e200030b1501b70b170a2d04e000030b1701b70b180a2f04e100030b1801b60b180a2f04e100030b1801b60b180a2d04e000030b1801b60b180a2f04e100030b1801b50b190a2f04e100030b1901b50b1a0a2e04df00030b1a01b50b1b0a2e04df00030b1b01b50b1b0a2f04e000030b1b01b40b1b0a2f04df00030b1b01b40b1c0a2f04df00030b1c01b40b1c0a2f04df00030b1c01b30b1d0a2f04df00030b1d01b30b1d0a2e04dd00030b1d01b30b1e0a2e04dd00030b1e01b30b1e0a2f04de00030b1e01b20b1f0a2f04de00030b1f01b20b200a2e04dd00030b2001b20b200a2f04dd00030b2001b10b210a2f04dd00030b2101b10b210a2f04dc00030b2101b10b230a2f04dc00030b2301b00b230a2f04dc00030b2301b0⟩

theorem packedK5J1W4742_checked : checkPackedProductPage 5594 5 1 packedK5J1W4742 = true := by
  decide +kernel

private theorem packedK5J1W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4742_checked hwLo hwHi

def packedK5J1W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xafa0a2e04f000030afa01c50afa0a2f04f000030afa01c40afb0a2f04f000030afb01c40afc0a2e04ee00030afc01c40afc0a2e04ee00030afc01c40afd0a2f04ef00030afd01c30afd0a2f04ee00030afd01c30aff0a2e04ed00030aff01c30aff0a2f04ee00030aff01c20aff0a2e04ec00030aff01c20b000a2e04ec00030b0001c20b000a2e04ec00030b0001c20b000a2f04ed00030b0001c10b010a2f04ed00030b0101c10b020a2e04ec00030b0201c10b020a2f04ec00030b0201c00b030a2f04ec00030b0301c00b040a2e04eb00030b0401c00b050a2e04ea00030b0501c00b050a2f04eb00030b0501bf0b050a2f04ea00030b0501bf0b050a2f04ea00030b0501bf0b060a3004eb00030b0601be0b070a2f04ea00030b0701be0b070a2f04e900030b0701be0b080a2e04e800030b0801be0b080a2f04e900030b0801bd0b090a2f04e900030b0901bd0b0a0a2e04e800030b0a01bd0b0c0a2f04e700030b0c01bc0b0c0a2f04e700030b0c01bc0b0c0a2f04e700030b0c01bc0b0c0a2f04e700030b0c01bb0b0d0a2f04e700030b0d01bb0b0d0a2f04e700030b0d01bb0b0e0a2e04e500030b0e01bb⟩

theorem packedK5J1W4778_checked : checkPackedProductPage 5594 5 1 packedK5J1W4778 = true := by
  decide +kernel

private theorem packedK5J1W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4778_checked hwLo hwHi

def packedK5J1W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xae50a2f04fb00030ae501cf0ae50a2f04fa00030ae501cf0ae60a2e04f900030ae601cf0ae60a2f04fa00030ae601ce0ae70a2f04fa00030ae701ce0ae80a2e04f900030ae801ce0ae80a2f04f900030ae801cd0ae90a2f04f900030ae901cd0ae90a2f04f800030ae901cd0aea0a2e04f700030aea01cd0aeb0a2f04f800030aeb01cc0aeb0a2f04f800030aeb01cc0aeb0a2f04f700030aeb01cc0aec0a2f04f600030aec01cb0aed0a2f04f600030aed01cb0aee0a2f04f600030aee01cb0aee0a2e04f600030aee01cb0aee0a2f04f600030aee01ca0aef0a2e04f500030aef01ca0af00a2e04f500030af001ca0af10a2f04f500030af101c90af10a2f04f500030af101c90af20a2f04f400030af201c90af20a2f04f400030af201c80af20a2f04f400030af201c80af30a2f04f300030af301c80af40a2e04f200030af401c80af40a2f04f300030af401c70af60a2f04f200030af601c70af60a2f04f200030af601c70af60a2f04f200030af601c60af70a2f04f200030af701c60af70a2f04f100030af701c60af80a2f04f100030af801c60af80a2f04f100030af801c50af90a2f04f100030af901c5⟩

theorem packedK5J1W4814_checked : checkPackedProductPage 5594 5 1 packedK5J1W4814 = true := by
  decide +kernel

private theorem packedK5J1W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4814_checked hwLo hwHi

def packedK5J1W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xad00a2e050500030ad001da0ad10a2f050400030ad101d90ad20a2f050400030ad201d90ad20a2f050400030ad201d90ad20a2f050300030ad201d80ad30a2f050300030ad301d80ad30a2f050300030ad301d80ad40a2d050000030ad401d80ad50a2e050100030ad501d70ad50a2e050100030ad501d70ad60a2e050100030ad601d70ad60a2f050200030ad601d60ad70a2f050200030ad701d60ad70a2f050100030ad701d60ad90a2f050100030ad901d50ad90a2f050100030ad901d50ad90a2f050000030ad901d50ad90a2f050000030ad901d50ada0a2f050000030ada01d40adb0a2f050000030adb01d40adc0a2e04ff00030adc01d40adc0a2f04ff00030adc01d30add0a2f04ff00030add01d30ade0a2f04fe00030ade01d30ade0a2e04fe00030ade01d30ade0a2f04fe00030ade01d20adf0a2f04fe00030adf01d20adf0a2e04fd00030adf01d20ae00a2f04fd00030ae001d10ae10a2f04fd00030ae101d10ae10a2f04fc00030ae101d10ae20a2e04fb00030ae201d10ae20a2f04fc00030ae201d00ae30a2f04fb00030ae301d00ae40a2f04fb00030ae401d00ae40a2f04fb00030ae401cf⟩

theorem packedK5J1W4850_checked : checkPackedProductPage 5594 5 1 packedK5J1W4850 = true := by
  decide +kernel

private theorem packedK5J1W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4850_checked hwLo hwHi

def packedK5J1W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xabc0a2f050f00030abc01e40abc0a2e050f00030abc01e40abc0a2f050f00030abc01e30abd0a2f050f00030abd01e30abd0a2e050c00030abd01e30abe0a2d050c00030abe01e30ac00a2f050d00030ac001e20ac00a2e050c00030ac001e20ac00a2e050c00030ac001e20ac10a2f050d00030ac101e10ac10a2f050d00030ac101e10ac10a2e050c00030ac101e10ac20a30050d00030ac201e00ac20a2f050c00030ac201e00ac30a2f050b00030ac301e00ac40a2e050a00030ac401e00ac40a2f050b00030ac401df0ac50a2f050a00030ac501df0ac60a2e050a00030ac601df0ac60a2f050900030ac601de0ac70a2f050900030ac701de0ac80a2f050900030ac801de0ac80a2e050900030ac801de0ac80a2f050900030ac801dd0ac90a2e050800030ac901dd0aca0a2e050800030aca01dd0aca0a2f050900030aca01dc0acb0a2e050800030acb01dc0acb0a2e050700030acb01dc0acc0a2e050700030acc01dc0acc0a2f050700030acc01db0acd0a2f050600030acd01db0acd0a2f050600030acd01db0ace0a2f050600030ace01da0acf0a2e050500030acf01da0ad00a2e050500030ad001da⟩

theorem packedK5J1W4886_checked : checkPackedProductPage 5594 5 1 packedK5J1W4886 = true := by
  decide +kernel

private theorem packedK5J1W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4886_checked hwLo hwHi

def packedK5J1W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xab40a30051400030ab401e70ab40a30051400030ab401e70ab50a2f051300030ab501e70ab50a2e051200030ab501e70ab60a2e051200030ab601e70ab70a2f051200030ab701e60ab70a2f051200030ab701e60ab80a2f051100030ab801e60ab80a30051200030ab801e50ab90a2f051100030ab901e50ab90a2e051000030ab901e50aba0a2e051000030aba01e50abb0a2f050f00030abb01e4⟩

theorem packedK5J1W4922_checked : checkPackedProductPage 5594 5 1 packedK5J1W4922 = true := by
  decide +kernel

private theorem packedK5J1W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4922_checked hwLo hwHi

theorem product_rows_k5_j1_covered5594 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 1 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact packedK5J1W4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact packedK5J1W4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact packedK5J1W4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact packedK5J1W4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact packedK5J1W4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact packedK5J1W4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact packedK5J1W4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact packedK5J1W4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact packedK5J1W4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact packedK5J1W4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

def packedK5J2W4598 : PackedProductTerminalPage :=
  ⟨4598, 36, 3, 0xb610a2e04bb00030b6101910b620a2f04bc00030b6201900b630a2f04bb00030b6301900b640a2e04ba00030b6401900b640a2e04ba00030b6401900b660a2e04b900030b66018f0b670a2e04b900030b67018f0b670a2e04b900030b67018f0b670a2f04ba00030b67018e0b670a2f04b900030b67018e0b680a2f04b900030b68018e0b680a2e04b900030b68018e0b680a2f04b900030b68018d0b690a2f04b900030b69018d0b690a2e04b800030b69018d0b6a0a2f04b800030b6a018c0b6b0a2f04b800030b6b018c0b6b0a2e04b600030b6b018c0b6c0a2f04b700030b6c018b0b6c0a2f04b700030b6c018b0b6d0a2e04b600030b6d018b0b6d0a2e04b600030b6d018b0b6e0a2f04b600030b6e018a0b6f0a2f04b600030b6f018a0b6f0a2e04b400030b6f018a0b700a2f04b500030b7001890b710a2f04b500030b7101890b720a2e04b300030b7201890b720a2e04b300030b7201890b720a2f04b400030b7201880b730a2e04b300030b7301880b750a2e04b200030b7501880b750a2f04b300030b7501870b750a2f04b200030b7501870b760a2e04b100030b7601870b760a2e04b100030b760187⟩

theorem packedK5J2W4598_checked : checkPackedProductPage 5594 5 2 packedK5J2W4598 = true := by
  decide +kernel

private theorem packedK5J2W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4598_checked hwLo hwHi

def packedK5J2W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xb4d0a2f04c700030b4d019b0b4d0a2f04c600030b4d019b0b4e0a2e04c600030b4e019b0b4e0a2f04c600030b4e019a0b4f0a2e04c500030b4f019a0b500a2e04c400030b50019a0b500a2f04c500030b5001990b510a2f04c500030b5101990b510a2e04c400030b5101990b520a2e04c400030b5201990b520a2f04c400030b5201980b530a2f04c400030b5301980b540a2f04c300030b5401980b540a2f04c300030b5401970b550a2f04c200030b5501970b560a2e04c200030b5601970b560a2f04c200030b5601960b580a2f04c100030b5801960b580a2f04c100030b5801960b590a2e04c000030b5901960b590a2f04c100030b5901950b590a2f04c000030b5901950b590a2f04c000030b5901950b5b0a2f04c000030b5b01940b5b0a2f04c000030b5b01940b5b0a2e04be00030b5b01940b5c0a2e04be00030b5c01940b5c0a2f04bf00030b5c01930b5d0a2f04be00030b5d01930b5d0a2e04bd00030b5d01930b5e0a2f04bd00030b5e01920b5f0a2f04bd00030b5f01920b5f0a2f04bd00030b5f01920b600a2e04bc00030b6001920b600a2f04bd00030b6001910b610a2f04bd00030b610191⟩

theorem packedK5J2W4634_checked : checkPackedProductPage 5594 5 2 packedK5J2W4634 = true := by
  decide +kernel

private theorem packedK5J2W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4634_checked hwLo hwHi

def packedK5J2W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xb380a2e04d000030b3801a60b390a2f04d100030b3901a50b390a2f04d000030b3901a50b390a2f04d000030b3901a50b3a0a2f04d000030b3a01a40b3b0a2e04cf00030b3b01a40b3b0a2e04cf00030b3b01a40b3c0a2f04cf00030b3c01a30b3c0a2f04cf00030b3c01a30b3d0a2e04ce00030b3d01a30b3e0a2e04cd00030b3e01a30b3f0a2f04ce00030b3f01a20b3f0a2f04ce00030b3f01a20b400a2e04cc00030b4001a20b400a2f04cd00030b4001a10b400a2f04cd00030b4001a10b410a2f04cc00030b4101a10b420a2f04cc00030b4201a10b430a2f04cc00030b4301a00b430a2f04cc00030b4301a00b440a2f04cb00030b4401a00b440a2f04cb00030b44019f0b450a2f04ca00030b45019f0b450a2f04ca00030b45019f0b460a2f04ca00030b46019f0b460a2f04ca00030b46019e0b470a2f04c900030b47019e0b470a2e04c900030b47019e0b480a2f04c900030b48019d0b490a2f04c900030b49019d0b490a2e04c800030b49019d0b4a0a2d04c600030b4a019d0b4b0a2f04c700030b4b019c0b4b0a2f04c700030b4b019c0b4b0a2e04c700030b4b019c0b4c0a2f04c700030b4c019b⟩

theorem packedK5J2W4670_checked : checkPackedProductPage 5594 5 2 packedK5J2W4670 = true := by
  decide +kernel

private theorem packedK5J2W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4670_checked hwLo hwHi

def packedK5J2W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb230a2f04db00030b2301b00b240a2f04db00030b2401b00b240a2f04db00030b2401af0b250a2e04da00030b2501af0b260a2e04da00030b2601af0b260a3004db00030b2601ae0b260a2f04d900030b2601ae0b270a2f04d900030b2701ae0b280a2f04d900030b2801ae0b280a2f04d900030b2801ad0b290a2f04d900030b2901ad0b2a0a2e04d700030b2a01ad0b2a0a2f04d800030b2a01ac0b2b0a2f04d800030b2b01ac0b2d0a2e04d600030b2d01ac0b2d0a2d04d500030b2d01ac0b2e0a2f04d600030b2e01ab0b2e0a2f04d600030b2e01ab0b2e0a2d04d400030b2e01ab0b2f0a2f04d500030b2f01aa0b2f0a2f04d500030b2f01aa0b2f0a2f04d500030b2f01aa0b300a2f04d500030b3001aa0b320a2f04d400030b3201a90b320a2f04d400030b3201a90b320a2e04d300030b3201a90b330a2f04d400030b3301a80b330a2f04d400030b3301a80b330a2f04d300030b3301a80b340a2e04d200030b3401a80b340a2f04d300030b3401a70b350a2f04d300030b3501a70b360a2f04d200030b3601a70b360a2f04d200030b3601a60b370a2f04d200030b3701a60b370a2f04d100030b3701a6⟩

theorem packedK5J2W4706_checked : checkPackedProductPage 5594 5 2 packedK5J2W4706 = true := by
  decide +kernel

private theorem packedK5J2W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4706_checked hwLo hwHi

def packedK5J2W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb0f0a2f04e600030b0f01ba0b0f0a2f04e500030b0f01ba0b100a2f04e500030b1001ba0b100a2f04e400030b1001b90b110a2f04e400030b1101b90b110a2f04e400030b1101b90b120a2e04e300030b1201b90b120a2f04e400030b1201b80b130a2f04e300030b1301b80b140a2f04e300030b1401b80b140a2f04e300030b1401b70b150a2f04e200030b1501b70b150a2f04e200030b1501b70b170a2d04e000030b1701b70b180a2f04e100030b1801b60b180a2f04e100030b1801b60b180a2d04e000030b1801b60b180a2f04e100030b1801b50b190a2f04e100030b1901b50b1a0a2e04df00030b1a01b50b1b0a2e04df00030b1b01b50b1b0a2f04e000030b1b01b40b1b0a2f04df00030b1b01b40b1c0a2f04df00030b1c01b40b1c0a2f04df00030b1c01b30b1d0a2f04df00030b1d01b30b1d0a2e04dd00030b1d01b30b1e0a2e04dd00030b1e01b30b1e0a2f04de00030b1e01b20b1f0a2f04de00030b1f01b20b200a2e04dd00030b2001b20b200a2f04dd00030b2001b10b210a2f04dd00030b2101b10b210a2f04dc00030b2101b10b230a2f04dc00030b2301b00b230a2f04dc00030b2301b0⟩

theorem packedK5J2W4742_checked : checkPackedProductPage 5594 5 2 packedK5J2W4742 = true := by
  decide +kernel

private theorem packedK5J2W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4742_checked hwLo hwHi

def packedK5J2W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xafa0a2e04f000030afa01c50afa0a2f04f000030afa01c40afb0a2f04f000030afb01c40afc0a2e04ee00030afc01c40afc0a2e04ee00030afc01c40afd0a2f04ef00030afd01c30afd0a2f04ee00030afd01c30aff0a2e04ed00030aff01c30aff0a2f04ee00030aff01c20aff0a2e04ec00030aff01c20b000a2e04ec00030b0001c20b000a2e04ec00030b0001c20b000a2f04ed00030b0001c10b010a2f04ed00030b0101c10b020a2e04ec00030b0201c10b020a2f04ec00030b0201c00b030a2f04ec00030b0301c00b040a2e04eb00030b0401c00b050a2e04ea00030b0501c00b050a2f04eb00030b0501bf0b050a2f04ea00030b0501bf0b050a2f04ea00030b0501bf0b060a3004eb00030b0601be0b070a2f04ea00030b0701be0b070a2f04e900030b0701be0b080a2e04e800030b0801be0b080a2f04e900030b0801bd0b090a2f04e900030b0901bd0b0a0a2e04e800030b0a01bd0b0c0a2f04e700030b0c01bc0b0c0a2f04e700030b0c01bc0b0c0a2f04e700030b0c01bc0b0c0a2f04e700030b0c01bb0b0d0a2f04e700030b0d01bb0b0d0a2f04e700030b0d01bb0b0e0a2e04e500030b0e01bb⟩

theorem packedK5J2W4778_checked : checkPackedProductPage 5594 5 2 packedK5J2W4778 = true := by
  decide +kernel

private theorem packedK5J2W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4778_checked hwLo hwHi

def packedK5J2W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xae50a2f04fb00030ae501cf0ae50a2f04fa00030ae501cf0ae60a2e04f900030ae601cf0ae60a2f04fa00030ae601ce0ae70a2f04fa00030ae701ce0ae80a2e04f900030ae801ce0ae80a2f04f900030ae801cd0ae90a2f04f900030ae901cd0ae90a2f04f800030ae901cd0aea0a2e04f700030aea01cd0aeb0a2f04f800030aeb01cc0aeb0a2f04f800030aeb01cc0aeb0a2f04f700030aeb01cc0aec0a2f04f600030aec01cb0aed0a2f04f600030aed01cb0aee0a2f04f600030aee01cb0aee0a2e04f600030aee01cb0aee0a2f04f600030aee01ca0aef0a2e04f500030aef01ca0af00a2e04f500030af001ca0af10a2f04f500030af101c90af10a2f04f500030af101c90af20a2f04f400030af201c90af20a2f04f400030af201c80af20a2f04f400030af201c80af30a2f04f300030af301c80af40a2e04f200030af401c80af40a2f04f300030af401c70af60a2f04f200030af601c70af60a2f04f200030af601c70af60a2f04f200030af601c60af70a2f04f200030af701c60af70a2f04f100030af701c60af80a2f04f100030af801c60af80a2f04f100030af801c50af90a2f04f100030af901c5⟩

theorem packedK5J2W4814_checked : checkPackedProductPage 5594 5 2 packedK5J2W4814 = true := by
  decide +kernel

private theorem packedK5J2W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4814_checked hwLo hwHi

def packedK5J2W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xad00a2e050500030ad001da0ad10a2f050400030ad101d90ad20a2f050400030ad201d90ad20a2f050400030ad201d90ad20a2f050300030ad201d80ad30a2f050300030ad301d80ad30a2f050300030ad301d80ad40a2d050000030ad401d80ad50a2e050100030ad501d70ad50a2e050100030ad501d70ad60a2e050100030ad601d70ad60a2f050200030ad601d60ad70a2f050200030ad701d60ad70a2f050100030ad701d60ad90a2f050100030ad901d50ad90a2f050100030ad901d50ad90a2f050000030ad901d50ad90a2f050000030ad901d50ada0a2f050000030ada01d40adb0a2f050000030adb01d40adc0a2e04ff00030adc01d40adc0a2f04ff00030adc01d30add0a2f04ff00030add01d30ade0a2f04fe00030ade01d30ade0a2e04fe00030ade01d30ade0a2f04fe00030ade01d20adf0a2f04fe00030adf01d20adf0a2e04fd00030adf01d20ae00a2f04fd00030ae001d10ae10a2f04fd00030ae101d10ae10a2f04fc00030ae101d10ae20a2e04fb00030ae201d10ae20a2f04fc00030ae201d00ae30a2f04fb00030ae301d00ae40a2f04fb00030ae401d00ae40a2f04fb00030ae401cf⟩

theorem packedK5J2W4850_checked : checkPackedProductPage 5594 5 2 packedK5J2W4850 = true := by
  decide +kernel

private theorem packedK5J2W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4850_checked hwLo hwHi

def packedK5J2W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xabc0a2f050f00030abc01e40abc0a2e050f00030abc01e40abc0a2f050f00030abc01e30abd0a2f050f00030abd01e30abd0a2e050c00030abd01e30abe0a2d050c00030abe01e30ac00a2f050d00030ac001e20ac00a2e050c00030ac001e20ac00a2e050c00030ac001e20ac10a2f050d00030ac101e10ac10a2f050d00030ac101e10ac10a2e050c00030ac101e10ac20a30050d00030ac201e00ac20a2f050c00030ac201e00ac30a2f050b00030ac301e00ac40a2e050a00030ac401e00ac40a2f050b00030ac401df0ac50a2f050a00030ac501df0ac60a2e050a00030ac601df0ac60a2f050900030ac601de0ac70a2f050900030ac701de0ac80a2f050900030ac801de0ac80a2e050900030ac801de0ac80a2f050900030ac801dd0ac90a2e050800030ac901dd0aca0a2e050800030aca01dd0aca0a2f050900030aca01dc0acb0a2e050800030acb01dc0acb0a2e050700030acb01dc0acc0a2e050700030acc01dc0acc0a2f050700030acc01db0acd0a2f050600030acd01db0acd0a2f050600030acd01db0ace0a2f050600030ace01da0acf0a2e050500030acf01da0ad00a2e050500030ad001da⟩

theorem packedK5J2W4886_checked : checkPackedProductPage 5594 5 2 packedK5J2W4886 = true := by
  decide +kernel

private theorem packedK5J2W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4886_checked hwLo hwHi

def packedK5J2W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xab40a30051400030ab401e70ab40a30051400030ab401e70ab50a2f051300030ab501e70ab50a2e051200030ab501e70ab60a2e051200030ab601e70ab70a2f051200030ab701e60ab70a2f051200030ab701e60ab80a2f051100030ab801e60ab80a30051200030ab801e50ab90a2f051100030ab901e50ab90a2e051000030ab901e50aba0a2e051000030aba01e50abb0a2f050f00030abb01e4⟩

theorem packedK5J2W4922_checked : checkPackedProductPage 5594 5 2 packedK5J2W4922 = true := by
  decide +kernel

private theorem packedK5J2W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4922_checked hwLo hwHi

theorem product_rows_k5_j2_covered5594 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 2 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact packedK5J2W4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact packedK5J2W4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact packedK5J2W4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact packedK5J2W4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact packedK5J2W4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact packedK5J2W4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact packedK5J2W4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact packedK5J2W4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact packedK5J2W4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact packedK5J2W4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

def packedK5J3W4598 : PackedProductTerminalPage :=
  ⟨4598, 36, 3, 0xb610a2d04ba00030b6101910b620a2e04bb00030b6201900b630a2d04ba00030b6301900b640a2d04b900030b6401900b640a2c04b900030b6401900b660a2c04b800030b66018f0b670a2c04b800030b67018f0b670a2c04b800030b67018f0b670a2e04b900030b67018e0b670a2d04b800030b67018e0b680a2d04b800030b68018e0b680a2d04b800030b68018e0b680a2e04b800030b68018d0b690a2e04b800030b69018d0b690a2d04b700030b69018d0b6a0a2d04b700030b6a018c0b6b0a2d04b700030b6b018c0b6b0a2c04b500030b6b018c0b6c0a2e04b600030b6c018b0b6c0a2e04b600030b6c018b0b6d0a2d04b500030b6d018b0b6d0a2d04b500030b6d018b0b6e0a2e04b500030b6e018a0b6f0a2e04b500030b6f018a0b6f0a2d04b300030b6f018a0b700a2e04b400030b7001890b710a2e04b400030b7101890b720a2d04b200030b7201890b720a2d04b200030b7201890b720a2e04b300030b7201880b730a2d04b200030b7301880b750a2d04b100030b7501880b750a2e04b200030b7501870b750a2d04b100030b7501870b760a2c04b000030b7601870b760a2c04b000030b760187⟩

theorem packedK5J3W4598_checked : checkPackedProductPage 5594 5 3 packedK5J3W4598 = true := by
  decide +kernel

private theorem packedK5J3W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4598_checked hwLo hwHi

def packedK5J3W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xb4d0a2e04c600030b4d019b0b4d0a2d04c500030b4d019b0b4e0a2d04c500030b4e019b0b4e0a2d04c500030b4e019a0b4f0a2d04c400030b4f019a0b500a2d04c300030b50019a0b500a2e04c400030b5001990b510a2d04c400030b5101990b510a2d04c300030b5101990b520a2d04c300030b5201990b520a2e04c300030b5201980b530a2e04c300030b5301980b540a2d04c200030b5401980b540a2e04c200030b5401970b550a2d04c100030b5501970b560a2d04c100030b5601970b560a2e04c100030b5601960b580a2d04c000030b5801960b580a2d04c000030b5801960b590a2c04bf00030b5901960b590a2e04c000030b5901950b590a2d04bf00030b5901950b590a2d04bf00030b5901950b5b0a2e04bf00030b5b01940b5b0a2e04bf00030b5b01940b5b0a2d04bd00030b5b01940b5c0a2c04bd00030b5c01940b5c0a2e04be00030b5c01930b5d0a2d04bd00030b5d01930b5d0a2c04bc00030b5d01930b5e0a2d04bc00030b5e01920b5f0a2d04bc00030b5f01920b5f0a2d04bc00030b5f01920b600a2d04bb00030b6001920b600a2e04bc00030b6001910b610a2d04bc00030b610191⟩

theorem packedK5J3W4634_checked : checkPackedProductPage 5594 5 3 packedK5J3W4634 = true := by
  decide +kernel

private theorem packedK5J3W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4634_checked hwLo hwHi

def packedK5J3W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xb380a2c04cf00030b3801a60b390a2e04d000030b3901a50b390a2d04cf00030b3901a50b390a2d04cf00030b3901a50b3a0a2e04cf00030b3a01a40b3b0a2c04ce00030b3b01a40b3b0a2c04ce00030b3b01a40b3c0a2d04ce00030b3c01a30b3c0a2d04ce00030b3c01a30b3d0a2d04cd00030b3d01a30b3e0a2d04cc00030b3e01a30b3f0a2e04cd00030b3f01a20b3f0a2e04cd00030b3f01a20b400a2c04cb00030b4001a20b400a2e04cc00030b4001a10b400a2e04cc00030b4001a10b410a2d04cb00030b4101a10b420a2d04cb00030b4201a10b430a2e04cb00030b4301a00b430a2e04cb00030b4301a00b440a2d04ca00030b4401a00b440a2e04ca00030b44019f0b450a2d04c900030b45019f0b450a2d04c900030b45019f0b460a2d04c900030b46019f0b460a2e04c900030b46019e0b470a2d04c800030b47019e0b470a2d04c800030b47019e0b480a2e04c800030b48019d0b490a2d04c800030b49019d0b490a2d04c700030b49019d0b4a0a2c04c500030b4a019d0b4b0a2d04c600030b4b019c0b4b0a2d04c600030b4b019c0b4b0a2d04c600030b4b019c0b4c0a2e04c600030b4c019b⟩

theorem packedK5J3W4670_checked : checkPackedProductPage 5594 5 3 packedK5J3W4670 = true := by
  decide +kernel

private theorem packedK5J3W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4670_checked hwLo hwHi

def packedK5J3W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb230a2d04da00030b2301b00b240a2d04da00030b2401b00b240a2e04da00030b2401af0b250a2d04d900030b2501af0b260a2d04d900030b2601af0b260a2e04da00030b2601ae0b260a2d04d800030b2601ae0b270a2d04d800030b2701ae0b280a2d04d800030b2801ae0b280a2e04d800030b2801ad0b290a2e04d800030b2901ad0b2a0a2c04d600030b2a01ad0b2a0a2e04d700030b2a01ac0b2b0a2e04d700030b2b01ac0b2d0a2c04d500030b2d01ac0b2d0a2b04d400030b2d01ac0b2e0a2d04d500030b2e01ab0b2e0a2d04d500030b2e01ab0b2e0a2c04d300030b2e01ab0b2f0a2d04d400030b2f01aa0b2f0a2d04d400030b2f01aa0b2f0a2d04d400030b2f01aa0b300a2d04d400030b3001aa0b320a2d04d300030b3201a90b320a2d04d300030b3201a90b320a2c04d200030b3201a90b330a2e04d300030b3301a80b330a2e04d300030b3301a80b330a2d04d200030b3301a80b340a2c04d100030b3401a80b340a2e04d200030b3401a70b350a2e04d200030b3501a70b360a2d04d100030b3601a70b360a2e04d100030b3601a60b370a2e04d100030b3701a60b370a2d04d000030b3701a6⟩

theorem packedK5J3W4706_checked : checkPackedProductPage 5594 5 3 packedK5J3W4706 = true := by
  decide +kernel

private theorem packedK5J3W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4706_checked hwLo hwHi

def packedK5J3W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb0f0a2e04e500030b0f01ba0b0f0a2d04e400030b0f01ba0b100a2d04e400030b1001ba0b100a2d04e300030b1001b90b110a2d04e300030b1101b90b110a2d04e300030b1101b90b120a2c04e200030b1201b90b120a2e04e300030b1201b80b130a2d04e200030b1301b80b140a2d04e200030b1401b80b140a2e04e200030b1401b70b150a2d04e100030b1501b70b150a2d04e100030b1501b70b170a2c04df00030b1701b70b180a2d04e000030b1801b60b180a2d04e000030b1801b60b180a2c04df00030b1801b60b180a2d04e000030b1801b50b190a2d04e000030b1901b50b1a0a2d04de00030b1a01b50b1b0a2c04de00030b1b01b50b1b0a2e04df00030b1b01b40b1b0a2d04de00030b1b01b40b1c0a2d04de00030b1c01b40b1c0a2e04de00030b1c01b30b1d0a2e04de00030b1d01b30b1d0a2d04dc00030b1d01b30b1e0a2c04dc00030b1e01b30b1e0a2e04dd00030b1e01b20b1f0a2e04dd00030b1f01b20b200a2d04dc00030b2001b20b200a2e04dc00030b2001b10b210a2e04dc00030b2101b10b210a2d04db00030b2101b10b230a2e04db00030b2301b00b230a2e04db00030b2301b0⟩

theorem packedK5J3W4742_checked : checkPackedProductPage 5594 5 3 packedK5J3W4742 = true := by
  decide +kernel

private theorem packedK5J3W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4742_checked hwLo hwHi

def packedK5J3W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xafa0a2d04ef00030afa01c50afa0a2e04ef00030afa01c40afb0a2e04ef00030afb01c40afc0a2c04ed00030afc01c40afc0a2c04ed00030afc01c40afd0a2e04ee00030afd01c30afd0a2d04ed00030afd01c30aff0a2d04ec00030aff01c30aff0a2e04ed00030aff01c20aff0a2d04eb00030aff01c20b000a2c04eb00030b0001c20b000a2c04eb00030b0001c20b000a2e04ec00030b0001c10b010a2e04ec00030b0101c10b020a2d04eb00030b0201c10b020a2e04eb00030b0201c00b030a2d04eb00030b0301c00b040a2d04ea00030b0401c00b050a2c04e900030b0501c00b050a2e04ea00030b0501bf0b050a2d04e900030b0501bf0b050a2d04e900030b0501bf0b060a2e04ea00030b0601be0b070a2e04e900030b0701be0b070a2d04e800030b0701be0b080a2c04e700030b0801be0b080a2e04e800030b0801bd0b090a2e04e800030b0901bd0b0a0a2d04e700030b0a01bd0b0c0a2d04e600030b0c01bc0b0c0a2d04e600030b0c01bc0b0c0a2d04e600030b0c01bc0b0c0a2e04e600030b0c01bb0b0d0a2e04e600030b0d01bb0b0d0a2e04e600030b0d01bb0b0e0a2c04e400030b0e01bb⟩

theorem packedK5J3W4778_checked : checkPackedProductPage 5594 5 3 packedK5J3W4778 = true := by
  decide +kernel

private theorem packedK5J3W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4778_checked hwLo hwHi

def packedK5J3W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xae50a2e04fa00030ae501cf0ae50a2d04f900030ae501cf0ae60a2c04f800030ae601cf0ae60a2e04f900030ae601ce0ae70a2d04f900030ae701ce0ae80a2d04f800030ae801ce0ae80a2e04f800030ae801cd0ae90a2e04f800030ae901cd0ae90a2d04f700030ae901cd0aea0a2c04f600030aea01cd0aeb0a2e04f700030aeb01cc0aeb0a2e04f700030aeb01cc0aeb0a2d04f600030aeb01cc0aec0a2d04f500030aec01cb0aed0a2d04f500030aed01cb0aee0a2d04f500030aee01cb0aee0a2c04f500030aee01cb0aee0a2d04f500030aee01ca0aef0a2d04f400030aef01ca0af00a2d04f400030af001ca0af10a2e04f400030af101c90af10a2e04f400030af101c90af20a2d04f300030af201c90af20a2e04f300030af201c80af20a2e04f300030af201c80af30a2d04f200030af301c80af40a2d04f100030af401c80af40a2e04f200030af401c70af60a2d04f100030af601c70af60a2d04f100030af601c70af60a2e04f100030af601c60af70a2e04f100030af701c60af70a2d04f000030af701c60af80a2d04f000030af801c60af80a2e04f000030af801c50af90a2d04f000030af901c5⟩

theorem packedK5J3W4814_checked : checkPackedProductPage 5594 5 3 packedK5J3W4814 = true := by
  decide +kernel

private theorem packedK5J3W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4814_checked hwLo hwHi

def packedK5J3W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xad00a2d050400030ad001da0ad10a2d050300030ad101d90ad20a2d050300030ad201d90ad20a2d050300030ad201d90ad20a2d050200030ad201d80ad30a2d050200030ad301d80ad30a2d050200030ad301d80ad40a2b04ff00030ad401d80ad50a2c050000030ad501d70ad50a2c050000030ad501d70ad60a2c050000030ad601d70ad60a2e050100030ad601d60ad70a2e050100030ad701d60ad70a2d050000030ad701d60ad90a2e050000030ad901d50ad90a2e050000030ad901d50ad90a2d04ff00030ad901d50ad90a2d04ff00030ad901d50ada0a2e04ff00030ada01d40adb0a2d04ff00030adb01d40adc0a2d04fe00030adc01d40adc0a2e04fe00030adc01d30add0a2e04fe00030add01d30ade0a2d04fd00030ade01d30ade0a2c04fd00030ade01d30ade0a2d04fd00030ade01d20adf0a2d04fd00030adf01d20adf0a2d04fc00030adf01d20ae00a2e04fc00030ae001d10ae10a2e04fc00030ae101d10ae10a2d04fb00030ae101d10ae20a2c04fa00030ae201d10ae20a2e04fb00030ae201d00ae30a2d04fa00030ae301d00ae40a2d04fa00030ae401d00ae40a2e04fa00030ae401cf⟩

theorem packedK5J3W4850_checked : checkPackedProductPage 5594 5 3 packedK5J3W4850 = true := by
  decide +kernel

private theorem packedK5J3W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4850_checked hwLo hwHi

def packedK5J3W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xabc0a2d050e00030abc01e40abc0a2d050e00030abc01e40abc0a2e050e00030abc01e30abd0a2e050e00030abd01e30abd0a2c050b00030abd01e30abe0a2c050b00030abe01e30ac00a2d050c00030ac001e20ac00a2c050b00030ac001e20ac00a2c050b00030ac001e20ac10a2e050c00030ac101e10ac10a2e050c00030ac101e10ac10a2d050b00030ac101e10ac20a2e050c00030ac201e00ac20a2e050b00030ac201e00ac30a2d050a00030ac301e00ac40a2d050900030ac401e00ac40a2e050a00030ac401df0ac50a2d050900030ac501df0ac60a2d050900030ac601df0ac60a2d050800030ac601de0ac70a2d050800030ac701de0ac80a2d050800030ac801de0ac80a2d050800030ac801de0ac80a2d050800030ac801dd0ac90a2d050700030ac901dd0aca0a2d050700030aca01dd0aca0a2d050800030aca01dc0acb0a2d050700030acb01dc0acb0a2d050600030acb01dc0acc0a2d050600030acc01dc0acc0a2e050600030acc01db0acd0a2d050500030acd01db0acd0a2d050500030acd01db0ace0a2e050500030ace01da0acf0a2d050400030acf01da0ad00a2d050400030ad001da⟩

theorem packedK5J3W4886_checked : checkPackedProductPage 5594 5 3 packedK5J3W4886 = true := by
  decide +kernel

private theorem packedK5J3W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4886_checked hwLo hwHi

def packedK5J3W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xab40a2e051300030ab401e70ab40a2e051300030ab401e70ab50a2e051200030ab501e70ab50a2d051100030ab501e70ab60a2d051100030ab601e70ab70a2e051100030ab701e60ab70a2e051100030ab701e60ab80a2d051000030ab801e60ab80a2e051100030ab801e50ab90a2e051000030ab901e50ab90a2d050f00030ab901e50aba0a2d050f00030aba01e50abb0a2d050e00030abb01e4⟩

theorem packedK5J3W4922_checked : checkPackedProductPage 5594 5 3 packedK5J3W4922 = true := by
  decide +kernel

private theorem packedK5J3W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4922_checked hwLo hwHi

theorem product_rows_k5_j3_covered5594 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 3 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact packedK5J3W4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact packedK5J3W4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact packedK5J3W4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact packedK5J3W4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact packedK5J3W4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact packedK5J3W4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact packedK5J3W4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact packedK5J3W4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact packedK5J3W4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact packedK5J3W4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

def packedK5J4W4598 : PackedProductTerminalPage :=
  ⟨4598, 36, 3, 0xb610a7004e700030b6101910b620a7104e800030b6201900b630a7104e700030b6301900b640a7004e600030b6401900b640a7004e600030b6401900b660a7004e500030b66018f0b670a7004e500030b67018f0b670a7004e500030b67018f0b670a7104e600030b67018e0b670a7104e500030b67018e0b680a7104e500030b68018e0b680a7004e500030b68018e0b680a7104e500030b68018d0b690a7104e500030b69018d0b690a7004e400030b69018d0b6a0a7104e400030b6a018c0b6b0a7104e400030b6b018c0b6b0a7004e200030b6b018c0b6c0a7104e300030b6c018b0b6c0a7104e300030b6c018b0b6d0a7104e200030b6d018b0b6d0a7104e200030b6d018b0b6e0a7104e200030b6e018a0b6f0a7104e200030b6f018a0b6f0a7004e000030b6f018a0b700a7104e100030b7001890b710a7104e100030b7101890b720a7004df00030b7201890b720a7004df00030b7201890b720a7104e000030b7201880b730a7104df00030b7301880b750a7004de00030b7501880b750a7104df00030b7501870b750a7104de00030b7501870b760a7004dd00030b7601870b760a7004dd00030b760187⟩

theorem packedK5J4W4598_checked : checkPackedProductPage 5594 5 4 packedK5J4W4598 = true := by
  decide +kernel

private theorem packedK5J4W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4598_checked hwLo hwHi

def packedK5J4W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xb4d0a7104f300030b4d019b0b4d0a7004f200030b4d019b0b4e0a7004f200030b4e019b0b4e0a7104f200030b4e019a0b4f0a7104f100030b4f019a0b500a7004f000030b50019a0b500a7104f100030b5001990b510a7104f100030b5101990b510a7004f000030b5101990b520a7004f000030b5201990b520a7104f000030b5201980b530a7104f000030b5301980b540a7004ef00030b5401980b540a7104ef00030b5401970b550a7104ee00030b5501970b560a7004ee00030b5601970b560a7104ee00030b5601960b580a7104ed00030b5801960b580a7004ed00030b5801960b590a7004ec00030b5901960b590a7104ed00030b5901950b590a7104ec00030b5901950b590a7004ec00030b5901950b5b0a7104ec00030b5b01940b5b0a7104ec00030b5b01940b5b0a7004ea00030b5b01940b5c0a7004ea00030b5c01940b5c0a7104eb00030b5c01930b5d0a7104ea00030b5d01930b5d0a7004e900030b5d01930b5e0a7104e900030b5e01920b5f0a7104e900030b5f01920b5f0a7104e900030b5f01920b600a7004e800030b6001920b600a7104e900030b6001910b610a7104e900030b610191⟩

theorem packedK5J4W4634_checked : checkPackedProductPage 5594 5 4 packedK5J4W4634 = true := by
  decide +kernel

private theorem packedK5J4W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4634_checked hwLo hwHi

def packedK5J4W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xb380a7004fc00030b3801a60b390a7104fd00030b3901a50b390a7104fc00030b3901a50b390a7104fc00030b3901a50b3a0a7104fc00030b3a01a40b3b0a7104fb00030b3b01a40b3b0a7104fb00030b3b01a40b3c0a7104fb00030b3c01a30b3c0a7104fb00030b3c01a30b3d0a7104fa00030b3d01a30b3e0a7004f900030b3e01a30b3f0a7104fa00030b3f01a20b3f0a7104fa00030b3f01a20b400a7004f800030b4001a20b400a7104f900030b4001a10b400a7104f900030b4001a10b410a7104f800030b4101a10b420a7104f800030b4201a10b430a7104f800030b4301a00b430a7104f800030b4301a00b440a7104f700030b4401a00b440a7104f700030b44019f0b450a7104f600030b45019f0b450a7104f600030b45019f0b460a7104f600030b46019f0b460a7104f600030b46019e0b470a7004f500030b47019e0b470a7004f500030b47019e0b480a7104f500030b48019d0b490a7104f500030b49019d0b490a7104f400030b49019d0b4a0a6f04f200030b4a019d0b4b0a7104f300030b4b019c0b4b0a7104f300030b4b019c0b4b0a7004f300030b4b019c0b4c0a7104f300030b4c019b⟩

theorem packedK5J4W4670_checked : checkPackedProductPage 5594 5 4 packedK5J4W4670 = true := by
  decide +kernel

private theorem packedK5J4W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4670_checked hwLo hwHi

def packedK5J4W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb230a70050700030b2301b00b240a70050700030b2401b00b240a71050700030b2401af0b250a71050600030b2501af0b260a71050600030b2601af0b260a72050700030b2601ae0b260a70050500030b2601ae0b270a70050500030b2701ae0b280a70050500030b2801ae0b280a71050500030b2801ad0b290a71050500030b2901ad0b2a0a70050300030b2a01ad0b2a0a71050400030b2a01ac0b2b0a71050400030b2b01ac0b2d0a70050200030b2d01ac0b2d0a6f050100030b2d01ac0b2e0a71050200030b2e01ab0b2e0a71050200030b2e01ab0b2e0a6f050000030b2e01ab0b2f0a71050100030b2f01aa0b2f0a71050100030b2f01aa0b2f0a71050100030b2f01aa0b300a70050100030b3001aa0b320a71050000030b3201a90b320a71050000030b3201a90b320a7004ff00030b3201a90b330a71050000030b3301a80b330a71050000030b3301a80b330a7004ff00030b3301a80b340a7004fe00030b3401a80b340a7104ff00030b3401a70b350a7104ff00030b3501a70b360a7004fe00030b3601a70b360a7104fe00030b3601a60b370a7104fe00030b3701a60b370a7004fd00030b3701a6⟩

theorem packedK5J4W4706_checked : checkPackedProductPage 5594 5 4 packedK5J4W4706 = true := by
  decide +kernel

private theorem packedK5J4W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4706_checked hwLo hwHi

def packedK5J4W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb0f0a71051200030b0f01ba0b0f0a71051100030b0f01ba0b100a71051100030b1001ba0b100a71051000030b1001b90b110a70051000030b1101b90b110a70051000030b1101b90b120a70050f00030b1201b90b120a71051000030b1201b80b130a71050f00030b1301b80b140a71050f00030b1401b80b140a71050f00030b1401b70b150a71050e00030b1501b70b150a71050e00030b1501b70b170a70050c00030b1701b70b180a71050d00030b1801b60b180a71050d00030b1801b60b180a6f050c00030b1801b60b180a71050d00030b1801b50b190a71050d00030b1901b50b1a0a70050b00030b1a01b50b1b0a70050b00030b1b01b50b1b0a71050c00030b1b01b40b1b0a70050b00030b1b01b40b1c0a70050b00030b1c01b40b1c0a71050b00030b1c01b30b1d0a71050b00030b1d01b30b1d0a70050900030b1d01b30b1e0a70050900030b1e01b30b1e0a71050a00030b1e01b20b1f0a71050a00030b1f01b20b200a70050900030b2001b20b200a71050900030b2001b10b210a71050900030b2101b10b210a71050800030b2101b10b230a71050800030b2301b00b230a71050800030b2301b0⟩

theorem packedK5J4W4742_checked : checkPackedProductPage 5594 5 4 packedK5J4W4742 = true := by
  decide +kernel

private theorem packedK5J4W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4742_checked hwLo hwHi

def packedK5J4W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xafa0a71051c00030afa01c50afa0a71051c00030afa01c40afb0a71051c00030afb01c40afc0a70051a00030afc01c40afc0a70051a00030afc01c40afd0a71051b00030afd01c30afd0a70051a00030afd01c30aff0a70051900030aff01c30aff0a71051a00030aff01c20aff0a70051800030aff01c20b000a70051800030b0001c20b000a70051800030b0001c20b000a71051900030b0001c10b010a71051900030b0101c10b020a71051800030b0201c10b020a71051800030b0201c00b030a71051800030b0301c00b040a71051700030b0401c00b050a70051600030b0501c00b050a71051700030b0501bf0b050a71051600030b0501bf0b050a70051600030b0501bf0b060a71051700030b0601be0b070a71051600030b0701be0b070a70051500030b0701be0b080a70051400030b0801be0b080a71051500030b0801bd0b090a71051500030b0901bd0b0a0a71051400030b0a01bd0b0c0a71051300030b0c01bc0b0c0a71051300030b0c01bc0b0c0a71051300030b0c01bc0b0c0a71051300030b0c01bb0b0d0a71051300030b0d01bb0b0d0a71051300030b0d01bb0b0e0a70051100030b0e01bb⟩

theorem packedK5J4W4778_checked : checkPackedProductPage 5594 5 4 packedK5J4W4778 = true := by
  decide +kernel

private theorem packedK5J4W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4778_checked hwLo hwHi

def packedK5J4W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xae50a71052700030ae501cf0ae50a70052600030ae501cf0ae60a70052500030ae601cf0ae60a71052600030ae601ce0ae70a71052600030ae701ce0ae80a70052500030ae801ce0ae80a71052500030ae801cd0ae90a71052500030ae901cd0ae90a71052400030ae901cd0aea0a6f052300030aea01cd0aeb0a71052400030aeb01cc0aeb0a71052400030aeb01cc0aeb0a70052300030aeb01cc0aec0a71052200030aec01cb0aed0a71052200030aed01cb0aee0a71052200030aee01cb0aee0a71052200030aee01cb0aee0a71052200030aee01ca0aef0a71052100030aef01ca0af00a70052100030af001ca0af10a71052100030af101c90af10a71052100030af101c90af20a71052000030af201c90af20a71052000030af201c80af20a71052000030af201c80af30a71051f00030af301c80af40a70051e00030af401c80af40a71051f00030af401c70af60a71051e00030af601c70af60a71051e00030af601c70af60a71051e00030af601c60af70a71051e00030af701c60af70a70051d00030af701c60af80a70051d00030af801c60af80a71051d00030af801c50af90a71051d00030af901c5⟩

theorem packedK5J4W4814_checked : checkPackedProductPage 5594 5 4 packedK5J4W4814 = true := by
  decide +kernel

private theorem packedK5J4W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4814_checked hwLo hwHi

def packedK5J4W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xad00a70053100030ad001da0ad10a71053000030ad101d90ad20a70053000030ad201d90ad20a70053000030ad201d90ad20a71052f00030ad201d80ad30a71052f00030ad301d80ad30a71052f00030ad301d80ad40a6e052c00030ad401d80ad50a70052d00030ad501d70ad50a70052d00030ad501d70ad60a70052d00030ad601d70ad60a71052e00030ad601d60ad70a71052e00030ad701d60ad70a71052d00030ad701d60ad90a71052d00030ad901d50ad90a71052d00030ad901d50ad90a71052c00030ad901d50ad90a70052c00030ad901d50ada0a71052c00030ada01d40adb0a71052c00030adb01d40adc0a71052b00030adc01d40adc0a71052b00030adc01d30add0a71052b00030add01d30ade0a71052a00030ade01d30ade0a70052a00030ade01d30ade0a71052a00030ade01d20adf0a71052a00030adf01d20adf0a70052900030adf01d20ae00a71052900030ae001d10ae10a71052900030ae101d10ae10a71052800030ae101d10ae20a70052700030ae201d10ae20a71052800030ae201d00ae30a70052700030ae301d00ae40a70052700030ae401d00ae40a71052700030ae401cf⟩

theorem packedK5J4W4850_checked : checkPackedProductPage 5594 5 4 packedK5J4W4850 = true := by
  decide +kernel

private theorem packedK5J4W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4850_checked hwLo hwHi

def packedK5J4W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xabc0a71053b00030abc01e40abc0a71053b00030abc01e40abc0a71053b00030abc01e30abd0a71053b00030abd01e30abd0a6f053800030abd01e30abe0a6f053800030abe01e30ac00a71053900030ac001e20ac00a70053800030ac001e20ac00a70053800030ac001e20ac10a71053900030ac101e10ac10a71053900030ac101e10ac10a70053800030ac101e10ac20a72053900030ac201e00ac20a71053800030ac201e00ac30a70053700030ac301e00ac40a70053600030ac401e00ac40a71053700030ac401df0ac50a70053600030ac501df0ac60a70053600030ac601df0ac60a71053500030ac601de0ac70a71053500030ac701de0ac80a70053500030ac801de0ac80a70053500030ac801de0ac80a71053500030ac801dd0ac90a70053400030ac901dd0aca0a70053400030aca01dd0aca0a72053500030aca01dc0acb0a71053400030acb01dc0acb0a71053300030acb01dc0acc0a70053300030acc01dc0acc0a71053300030acc01db0acd0a71053200030acd01db0acd0a71053200030acd01db0ace0a71053200030ace01da0acf0a70053100030acf01da0ad00a70053100030ad001da⟩

theorem packedK5J4W4886_checked : checkPackedProductPage 5594 5 4 packedK5J4W4886 = true := by
  decide +kernel

private theorem packedK5J4W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4886_checked hwLo hwHi

def packedK5J4W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xab40a72054000030ab401e70ab40a72054000030ab401e70ab50a71053f00030ab501e70ab50a71053e00030ab501e70ab60a71053e00030ab601e70ab70a71053e00030ab701e60ab70a71053e00030ab701e60ab80a71053d00030ab801e60ab80a72053e00030ab801e50ab90a71053d00030ab901e50ab90a71053c00030ab901e50aba0a70053c00030aba01e50abb0a71053b00030abb01e4⟩

theorem packedK5J4W4922_checked : checkPackedProductPage 5594 5 4 packedK5J4W4922 = true := by
  decide +kernel

private theorem packedK5J4W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4922_checked hwLo hwHi

theorem product_rows_k5_j4_covered5594 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5594 5 4 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact packedK5J4W4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact packedK5J4W4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact packedK5J4W4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact packedK5J4W4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact packedK5J4W4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact packedK5J4W4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact packedK5J4W4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact packedK5J4W4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact packedK5J4W4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact packedK5J4W4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

end OMA.Erdos1052Z11ProductTerminalRows5594
