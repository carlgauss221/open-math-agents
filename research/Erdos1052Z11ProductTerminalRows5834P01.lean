import Erdos1052Z11PackedProductTerminalPages

namespace OMA.Erdos1052Z11ProductTerminalRows5834

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11PackedProductTerminalPages

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

def packedK1J0W4067 : PackedProductTerminalPage :=
  ⟨4067, 36, 3, 0xd850beb04fa00030d8500f70d860beb04fa00030d8600f70d860bea04fa00030d8600f70d860beb04f900030d8600f60d870beb04f900030d8700f60d880bea04f900030d8800f60d880beb04f900030d8800f50d880beb04f900030d8800f50d890bea04f800030d8900f50d8a0be904f600030d8a00f50d8a0beb04f700030d8a00f40d8b0beb04f700030d8b00f40d8c0bea04f600030d8c00f40d8d0beb04f700030d8d00f30d8d0beb04f600030d8d00f30d8d0beb04f600030d8d00f30d8e0bea04f400030d8e00f30d8e0beb04f500030d8e00f20d8f0beb04f500030d8f00f20d8f0bea04f500030d8f00f20d900beb04f500030d9000f10d910beb04f500030d9100f10d920bea04f300030d9200f10d920bea04f300030d9200f10d920beb04f400030d9200f00d930beb04f300030d9300f00d930bea04f300030d9300f00d940beb04f300030d9400ef0d950beb04f200030d9500ef0d950beb04f200030d9500ef0d960bea04f100030d9600ef0d960beb04f200030d9600ee0d970beb04f200030d9700ee0d970bea04f100030d9700ee0d980bec04f200030d9800ed0d990beb04f100030d9900ed⟩

theorem packedK1J0W4067_checked : checkPackedProductPage 5834 1 0 packedK1J0W4067 = true := by
  decide +kernel

private theorem packedK1J0W4067_covered {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4103) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4067_checked hwLo hwHi

def packedK1J0W4103 : PackedProductTerminalPage :=
  ⟨4103, 36, 3, 0xd700beb050500030d7001020d700beb050400030d7001010d710beb050400030d7101010d710bea050300030d7101010d720beb050400030d7201000d730bea050300030d7301000d730bea050300030d7301000d740bea050300030d7401000d740beb050300030d7400ff0d750beb050300030d7500ff0d750bea050100030d7500ff0d760beb050200030d7600fe0d770beb050200030d7700fe0d770beb050100030d7700fe0d780bea050000030d7800fe0d780beb050100030d7800fd0d790beb050100030d7900fd0d790bea050000030d7900fd0d7a0bec050100030d7a00fc0d7b0beb050000030d7b00fc0d7b0beb04ff00030d7b00fc0d7c0bea04ff00030d7c00fc0d7c0beb04ff00030d7c00fb0d7d0beb04fe00030d7d00fb0d7f0bea04fd00030d7f00fb0d7f0beb04fe00030d7f00fa0d7f0beb04fe00030d7f00fa0d7f0beb04fd00030d7f00fa0d800bea04fc00030d8000fa0d810beb04fd00030d8100f90d820beb04fc00030d8200f90d830bea04fb00030d8300f90d830beb04fc00030d8300f80d830beb04fc00030d8300f80d830bea04fb00030d8300f80d850beb04fb00030d8500f7⟩

theorem packedK1J0W4103_checked : checkPackedProductPage 5834 1 0 packedK1J0W4103 = true := by
  decide +kernel

private theorem packedK1J0W4103_covered {w : ℕ} (hwLo : 4103 ≤ w) (hwHi : w < 4139) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4103_checked hwLo hwHi

def packedK1J0W4139 : PackedProductTerminalPage :=
  ⟨4139, 36, 3, 0xd5b0bea050f00030d5b010c0d5b0bea050e00030d5b010c0d5c0beb050f00030d5c010b0d5c0beb050f00030d5c010b0d5d0beb050e00030d5d010b0d5e0beb050e00030d5e010b0d5e0beb050e00030d5e010a0d5f0beb050e00030d5f010a0d5f0bea050b00030d5f010a0d600beb050c00030d6001090d600bea050c00030d6001090d610bea050c00030d6101090d620bea050c00030d6201090d620beb050b00030d6201080d630bea050b00030d6301080d640bea050a00030d6401080d650beb050b00030d6501070d650beb050b00030d6501070d650beb050a00030d6501070d660bea050a00030d6601070d660beb050a00030d6601060d670beb050a00030d6701060d680bea050800030d6801060d690beb050900030d6901050d690beb050800030d6901050d690beb050800030d6901050d6a0be9050500030d6a01050d6a0bea050600030d6a01040d6b0bea050600030d6b01040d6c0bea050600030d6c01040d6c0beb050700030d6c01030d6d0beb050600030d6d01030d6d0beb050600030d6d01030d6e0bec050600030d6e01020d6f0beb050600030d6f01020d700beb050500030d700102⟩

theorem packedK1J0W4139_checked : checkPackedProductPage 5834 1 0 packedK1J0W4139 = true := by
  decide +kernel

private theorem packedK1J0W4139_covered {w : ℕ} (hwLo : 4139 ≤ w) (hwHi : w < 4175) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4139_checked hwLo hwHi

def packedK1J0W4175 : PackedProductTerminalPage :=
  ⟨4175, 21, 3, 0xd4f0beb051600030d4f01120d4f0bea051500030d4f01120d500bea051400030d5001120d510beb051500030d5101110d510beb051400030d5101110d520bea051400030d5201110d520beb051400030d5201100d530beb051400030d5301100d540beb051300030d5401100d540bec051400030d54010f0d540beb051300030d54010f0d550bea051200030d55010f0d560bea051200030d56010f0d560beb051200030d56010e0d570bea051100030d57010e0d570bea051100030d57010e0d580beb051100030d58010d0d590beb051100030d59010d0d590beb051000030d59010d0d5b0bea050f00030d5b010d0d5b0beb051000030d5b010c⟩

theorem packedK1J0W4175_checked : checkPackedProductPage 5834 1 0 packedK1J0W4175 = true := by
  decide +kernel

private theorem packedK1J0W4175_covered {w : ℕ} (hwLo : 4175 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4175_checked hwLo hwHi

theorem product_rows_k1_j0_covered5834 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 1 0 row = true := by
  by_cases hBefore4103 : w < 4103
  · exact packedK1J0W4067_covered hwLo hBefore4103
  by_cases hBefore4139 : w < 4139
  · exact packedK1J0W4103_covered (Nat.le_of_not_gt hBefore4103) hBefore4139
  by_cases hBefore4175 : w < 4175
  · exact packedK1J0W4139_covered (Nat.le_of_not_gt hBefore4139) hBefore4175
  exact packedK1J0W4175_covered (Nat.le_of_not_gt hBefore4175) hwHi

def packedK2J0W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xd3a0b6804c900030d3a011c0d3b0b6704c800030d3b011c0d3b0b6704c800030d3b011c0d3c0b6604c700030d3c011c0d3c0b6704c700030d3c011b0d3d0b6604c600030d3d011b0d3d0b6604c600030d3d011b0d3e0b6704c600030d3e011a0d3f0b6704c600030d3f011a0d3f0b6604c500030d3f011a0d400b6604c500030d40011a0d410b6704c400030d4101190d410b6704c400030d4101190d420b6704c400030d4201190d420b6704c400030d4201180d420b6704c400030d4201180d430b6604c300030d4301180d440b6604c300030d4401180d440b6704c300030d4401170d450b6704c300030d4501170d450b6604c200030d4501170d460b6704c200030d4601160d460b6704c200030d4601160d470b6604c000030d4701160d480b6604c000030d4801160d480b6704c000030d4801150d490b6704c000030d4901150d490b6604c000030d4901150d4a0b6704c000030d4a01140d4b0b6604bf00030d4b01140d4b0b6604bf00030d4b01140d4d0b6604be00030d4d01140d4d0b6704bf00030d4d01130d4d0b6604be00030d4d01130d4d0b6604be00030d4d01130d4e0b6804bf00030d4e0112⟩

theorem packedK2J0W4196_checked : checkPackedProductPage 5834 2 0 packedK2J0W4196 = true := by
  decide +kernel

private theorem packedK2J0W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4196_checked hwLo hwHi

def packedK2J0W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xd250b6604d200030d2501270d260b6604d200030d2601270d260b6704d200030d2601260d270b6604d100030d2701260d270b6604d100030d2701260d280b6704d100030d2801250d290b6704d100030d2901250d290b6704d100030d2901250d2a0b6604cf00030d2a01250d2a0b6704d000030d2a01240d2d0b6604ce00030d2d01240d2d0b6604ce00030d2d01240d2d0b6704ce00030d2d01230d2d0b6704ce00030d2d01230d2e0b6604ce00030d2e01230d2e0b6604ce00030d2e01230d2e0b6704ce00030d2e01220d2f0b6604cd00030d2f01220d2f0b6604cd00030d2f01220d300b6704cd00030d3001210d310b6704cd00030d3101210d310b6704cc00030d3101210d320b6604cc00030d3201210d320b6704cc00030d3201200d330b6704cb00030d3301200d330b6604cb00030d3301200d340b6704cc00030d34011f0d350b6704ca00030d35011f0d350b6704ca00030d35011f0d360b6604c900030d36011f0d360b6704ca00030d36011e0d370b6704c900030d37011e0d390b6604c800030d39011e0d390b6704c900030d39011d0d390b6704c800030d39011d0d3a0b6704c800030d3a011d⟩

theorem packedK2J0W4232_checked : checkPackedProductPage 5834 2 0 packedK2J0W4232 = true := by
  decide +kernel

private theorem packedK2J0W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4232_checked hwLo hwHi

def packedK2J0W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xd100b6704dd00030d1001310d110b6704dc00030d1101310d110b6604dc00030d1101310d120b6704dc00030d1201300d130b6704dc00030d1301300d130b6504db00030d1301300d140b6404da00030d1401300d140b6604db00030d14012f0d150b6504da00030d15012f0d150b6504d900030d15012f0d160b6604da00030d16012e0d170b6604d900030d17012e0d180b6604d900030d18012e0d180b6604d900030d18012e0d180b6704d900030d18012d0d190b6704d900030d19012d0d1a0b6604d700030d1a012d0d1b0b6704d800030d1b012c0d1b0b6704d800030d1b012c0d1b0b6604d700030d1b012c0d1d0b6604d600030d1d012c0d1d0b6704d600030d1d012b0d1d0b6704d600030d1d012b0d1e0b6604d600030d1e012b0d1e0b6704d600030d1e012a0d1f0b6704d600030d1f012a0d200b6704d500030d20012a0d200b6604d500030d20012a0d210b6704d400030d2101290d210b6704d400030d2101290d210b6604d400030d2101290d220b6704d400030d2201280d230b6704d400030d2301280d230b6604d300030d2301280d240b6704d300030d2401270d250b6704d200030d250127⟩

theorem packedK2J0W4268_checked : checkPackedProductPage 5834 2 0 packedK2J0W4268 = true := by
  decide +kernel

private theorem packedK2J0W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4268_checked hwLo hwHi

def packedK2J0W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xd070b6704e200030d0701360d080b6604e100030d0801360d080b6604e100030d0801360d080b6704e100030d0801350d090b6704e100030d0901350d090b6704e000030d0901350d0a0b6704e000030d0a01340d0a0b6704e000030d0a01340d0b0b6704df00030d0b01340d0c0b6604de00030d0c01340d0c0b6704df00030d0c01330d0d0b6604dd00030d0d01330d0e0b6604dd00030d0e01330d0e0b6704de00030d0e01320d0f0b6704de00030d0f01320d0f0b6604dd00030d0f01320d100b6604dd00030d100132⟩

theorem packedK2J0W4304_checked : checkPackedProductPage 5834 2 0 packedK2J0W4304 = true := by
  decide +kernel

private theorem packedK2J0W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4304_checked hwLo hwHi

theorem product_rows_k2_j0_covered5834 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 0 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J0W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J0W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J0W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J0W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK2J1W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xd3a0bab04f600030d3a011c0d3b0baa04f500030d3b011c0d3b0baa04f500030d3b011c0d3c0baa04f400030d3c011c0d3c0bab04f400030d3c011b0d3d0baa04f300030d3d011b0d3d0baa04f300030d3d011b0d3e0bab04f300030d3e011a0d3f0bab04f300030d3f011a0d3f0baa04f200030d3f011a0d400baa04f200030d40011a0d410baa04f100030d4101190d410baa04f100030d4101190d420baa04f100030d4201190d420bab04f100030d4201180d420bab04f100030d4201180d430baa04f000030d4301180d440baa04f000030d4401180d440bab04f000030d4401170d450baa04f000030d4501170d450baa04ef00030d4501170d460bab04ef00030d4601160d460baa04ef00030d4601160d470ba904ed00030d4701160d480ba904ed00030d4801160d480baa04ed00030d4801150d490baa04ed00030d4901150d490baa04ed00030d4901150d4a0bab04ed00030d4a01140d4b0baa04ec00030d4b01140d4b0baa04ec00030d4b01140d4d0baa04eb00030d4d01140d4d0baa04ec00030d4d01130d4d0baa04eb00030d4d01130d4d0baa04eb00030d4d01130d4e0bab04ec00030d4e0112⟩

theorem packedK2J1W4196_checked : checkPackedProductPage 5834 2 1 packedK2J1W4196 = true := by
  decide +kernel

private theorem packedK2J1W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4196_checked hwLo hwHi

def packedK2J1W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xd250baa04ff00030d2501270d260baa04ff00030d2601270d260baa04ff00030d2601260d270baa04fe00030d2701260d270baa04fe00030d2701260d280bab04fe00030d2801250d290bab04fe00030d2901250d290bab04fe00030d2901250d2a0ba904fc00030d2a01250d2a0bab04fd00030d2a01240d2d0ba904fb00030d2d01240d2d0ba904fb00030d2d01240d2d0baa04fb00030d2d01230d2d0baa04fb00030d2d01230d2e0baa04fb00030d2e01230d2e0baa04fb00030d2e01230d2e0bab04fb00030d2e01220d2f0baa04fa00030d2f01220d2f0baa04fa00030d2f01220d300bab04fa00030d3001210d310bab04fa00030d3101210d310baa04f900030d3101210d320baa04f900030d3201210d320bab04f900030d3201200d330baa04f800030d3301200d330baa04f800030d3301200d340bab04f900030d34011f0d350baa04f700030d35011f0d350baa04f700030d35011f0d360baa04f600030d36011f0d360bab04f700030d36011e0d370baa04f600030d37011e0d390ba904f500030d39011e0d390bab04f600030d39011d0d390ba904f500030d39011d0d3a0ba904f500030d3a011d⟩

theorem packedK2J1W4232_checked : checkPackedProductPage 5834 2 1 packedK2J1W4232 = true := by
  decide +kernel

private theorem packedK2J1W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4232_checked hwLo hwHi

def packedK2J1W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xd100bab050a00030d1001310d110baa050900030d1101310d110baa050900030d1101310d120bab050900030d1201300d130bab050900030d1301300d130baa050800030d1301300d140baa050700030d1401300d140bab050800030d14012f0d150baa050700030d15012f0d150ba9050600030d15012f0d160bab050700030d16012e0d170baa050600030d17012e0d180baa050600030d18012e0d180baa050600030d18012e0d180bab050600030d18012d0d190bab050600030d19012d0d1a0baa050400030d1a012d0d1b0bab050500030d1b012c0d1b0bab050500030d1b012c0d1b0baa050400030d1b012c0d1d0ba9050300030d1d012c0d1d0baa050300030d1d012b0d1d0baa050300030d1d012b0d1e0baa050300030d1e012b0d1e0bab050300030d1e012a0d1f0bab050300030d1f012a0d200baa050200030d20012a0d200baa050200030d20012a0d210baa050100030d2101290d210baa050100030d2101290d210baa050100030d2101290d220bab050100030d2201280d230bab050100030d2301280d230baa050000030d2301280d240bab050000030d2401270d250baa04ff00030d250127⟩

theorem packedK2J1W4268_checked : checkPackedProductPage 5834 2 1 packedK2J1W4268 = true := by
  decide +kernel

private theorem packedK2J1W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4268_checked hwLo hwHi

def packedK2J1W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xd070bab050f00030d0701360d080baa050e00030d0801360d080baa050e00030d0801360d080bab050e00030d0801350d090bab050e00030d0901350d090baa050d00030d0901350d0a0bab050d00030d0a01340d0a0bab050d00030d0a01340d0b0baa050c00030d0b01340d0c0ba9050b00030d0c01340d0c0bab050c00030d0c01330d0d0baa050a00030d0d01330d0e0baa050a00030d0e01330d0e0bab050b00030d0e01320d0f0bab050b00030d0f01320d0f0baa050a00030d0f01320d100baa050a00030d100132⟩

theorem packedK2J1W4304_checked : checkPackedProductPage 5834 2 1 packedK2J1W4304 = true := by
  decide +kernel

private theorem packedK2J1W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4304_checked hwLo hwHi

theorem product_rows_k2_j1_covered5834 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 2 1 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J1W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J1W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J1W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J1W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK3J0W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xcf20b2604c000030cf201410cf20b2804c100030cf201400cf30b2804c100030cf301400cf30b2804c100030cf301400cf40b2804c100030cf4013f0cf40b2804c100030cf4013f0cf50b2704c000030cf5013f0cf60b2704bf00030cf6013f0cf60b2804c000030cf6013e0cf70b2804bf00030cf7013e0cf70b2804bf00030cf7013e0cf80b2804bf00030cf8013d0cf80b2804bf00030cf8013d0cf90b2704be00030cf9013d0cfa0b2704bd00030cfa013d0cfb0b2804bd00030cfb013c0cfb0b2704bd00030cfb013c0cfc0b2704bd00030cfc013c0cfc0b2904be00030cfc013b0cfd0b2704bc00030cfd013b0cfd0b2704bc00030cfd013b0cfe0b2704bc00030cfe013b0cff0b2804bb00030cff013a0cff0b2804bb00030cff013a0d000b2804bb00030d00013a0d010b2804bb00030d0101390d010b2804bb00030d0101390d010b2804ba00030d0101390d020b2704ba00030d0201390d030b2804ba00030d0301380d030b2804ba00030d0301380d030b2704b900030d0301380d040b2904ba00030d0401370d050b2804b900030d0501370d050b2804b800030d0501370d060b2704b700030d060137⟩

theorem packedK3J0W4321_checked : checkPackedProductPage 5834 3 0 packedK3J0W4321 = true := by
  decide +kernel

private theorem packedK3J0W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4321_checked hwLo hwHi

def packedK3J0W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xcdd0b2704cc00030cdd014b0cdd0b2704cc00030cdd014b0cde0b2804cc00030cde014a0cdf0b2804cb00030cdf014a0cdf0b2804cb00030cdf014a0ce00b2704cb00030ce0014a0ce00b2804cb00030ce001490ce10b2804cb00030ce101490ce20b2804ca00030ce201490ce40b2804c900030ce401480ce40b2704c800030ce401480ce40b2704c800030ce401480ce50b2704c800030ce501480ce50b2804c900030ce501470ce50b2804c800030ce501470ce60b2804c800030ce601470ce70b2804c800030ce701460ce70b2804c700030ce701460ce80b2704c700030ce801460ce80b2704c700030ce801460cea0b2804c600030cea01450cea0b2804c600030cea01450cea0b2704c600030cea01450cea0b2804c600030cea01440ceb0b2804c600030ceb01440cec0b2704c500030cec01440cec0b2704c500030cec01440cec0b2704c200030cec01430ced0b2704c200030ced01430cef0b2704c200030cef01430cef0b2804c300030cef01420cef0b2804c300030cef01420cf00b2804c300030cf001420cf00b2904c400030cf001410cf10b2804c300030cf101410cf20b2804c200030cf20141⟩

theorem packedK3J0W4357_checked : checkPackedProductPage 5834 3 0 packedK3J0W4357 = true := by
  decide +kernel

private theorem packedK3J0W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4357_checked hwLo hwHi

def packedK3J0W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xcc80b2804d700030cc801550cc90b2804d700030cc901550cc90b2704d600030cc901550cca0b2704d600030cca01550cca0b2804d500030cca01540ccb0b2804d500030ccb01540ccb0b2704d500030ccb01540ccc0b2804d500030ccc01530cce0b2804d400030cce01530ccf0b2604d300030ccf01530ccf0b2604d300030ccf01530ccf0b2704d300030ccf01520ccf0b2704d300030ccf01520cd00b2704d300030cd001520cd00b2804d300030cd001510cd10b2804d300030cd101510cd10b2804d200030cd101510cd20b2704d200030cd201510cd30b2804d200030cd301500cd30b2804d200030cd301500cd40b2704d000030cd401500cd40b2804d100030cd4014f0cd50b2804d100030cd5014f0cd60b2704d000030cd6014f0cd60b2704d000030cd6014f0cd70b2804cf00030cd7014e0cd70b2804cf00030cd7014e0cd70b2804cf00030cd7014e0cd80b2904d000030cd8014d0cd90b2804cf00030cd9014d0cd90b2704cd00030cd9014d0cda0b2804ce00030cda014c0cdb0b2704cd00030cdb014c0cdc0b2704cd00030cdc014c0cdc0b2704cc00030cdc014c0cdd0b2704cc00030cdd014b⟩

theorem packedK3J0W4393_checked : checkPackedProductPage 5834 3 0 packedK3J0W4393 = true := by
  decide +kernel

private theorem packedK3J0W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4393_checked hwLo hwHi

def packedK3J0W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xcbc0b2704dc00030cbc015c0cbd0b2804dd00030cbd015b0cbd0b2804dd00030cbd015b0cbd0b2704dc00030cbd015b0cbe0b2804dc00030cbe015a0cbf0b2804dc00030cbf015a0cbf0b2704db00030cbf015a0cc00b2804db00030cc001590cc00b2804db00030cc001590cc10b2704da00030cc101590cc20b2704da00030cc201590cc20b2804d900030cc201580cc30b2804d900030cc301580cc40b2804d900030cc401580cc40b2904da00030cc401570cc50b2804d900030cc501570cc60b2804d800030cc601570cc60b2704d800030cc601570cc60b2804d800030cc601560cc70b2804d800030cc701560cc80b2804d700030cc80156⟩

theorem packedK3J0W4429_checked : checkPackedProductPage 5834 3 0 packedK3J0W4429 = true := by
  decide +kernel

private theorem packedK3J0W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4429_checked hwLo hwHi

theorem product_rows_k3_j0_covered5834 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 0 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J0W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J0W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J0W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J0W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J1W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xcf20b2504bf00030cf201410cf20b2604c000030cf201400cf30b2604c000030cf301400cf30b2604c000030cf301400cf40b2704c000030cf4013f0cf40b2704c000030cf4013f0cf50b2604bf00030cf5013f0cf60b2604be00030cf6013f0cf60b2704bf00030cf6013e0cf70b2604be00030cf7013e0cf70b2604be00030cf7013e0cf80b2704be00030cf8013d0cf80b2604be00030cf8013d0cf90b2604bd00030cf9013d0cfa0b2504bc00030cfa013d0cfb0b2604bc00030cfb013c0cfb0b2604bc00030cfb013c0cfc0b2604bc00030cfc013c0cfc0b2704bd00030cfc013b0cfd0b2604bb00030cfd013b0cfd0b2604bb00030cfd013b0cfe0b2604bb00030cfe013b0cff0b2604ba00030cff013a0cff0b2604ba00030cff013a0d000b2604ba00030d00013a0d010b2704ba00030d0101390d010b2704ba00030d0101390d010b2604b900030d0101390d020b2604b900030d0201390d030b2604b900030d0301380d030b2604b900030d0301380d030b2604b800030d0301380d040b2704b900030d0401370d050b2704b800030d0501370d050b2604b700030d0501370d060b2504b600030d060137⟩

theorem packedK3J1W4321_checked : checkPackedProductPage 5834 3 1 packedK3J1W4321 = true := by
  decide +kernel

private theorem packedK3J1W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4321_checked hwLo hwHi

def packedK3J1W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xcdd0b2604cb00030cdd014b0cdd0b2604cb00030cdd014b0cde0b2704cb00030cde014a0cdf0b2604ca00030cdf014a0cdf0b2604ca00030cdf014a0ce00b2604ca00030ce0014a0ce00b2704ca00030ce001490ce10b2704ca00030ce101490ce20b2604c900030ce201490ce40b2604c800030ce401480ce40b2604c700030ce401480ce40b2604c700030ce401480ce50b2504c700030ce501480ce50b2704c800030ce501470ce50b2604c700030ce501470ce60b2604c700030ce601470ce70b2704c700030ce701460ce70b2604c600030ce701460ce80b2604c600030ce801460ce80b2604c600030ce801460cea0b2604c500030cea01450cea0b2604c500030cea01450cea0b2604c500030cea01450cea0b2704c500030cea01440ceb0b2604c500030ceb01440cec0b2604c400030cec01440cec0b2604c400030cec01440cec0b2504c100030cec01430ced0b2504c100030ced01430cef0b2504c100030cef01430cef0b2604c200030cef01420cef0b2604c200030cef01420cf00b2604c200030cf001420cf00b2704c300030cf001410cf10b2704c200030cf101410cf20b2604c100030cf20141⟩

theorem packedK3J1W4357_checked : checkPackedProductPage 5834 3 1 packedK3J1W4357 = true := by
  decide +kernel

private theorem packedK3J1W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4357_checked hwLo hwHi

def packedK3J1W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xcc80b2704d600030cc801550cc90b2704d600030cc901550cc90b2604d500030cc901550cca0b2604d500030cca01550cca0b2604d400030cca01540ccb0b2604d400030ccb01540ccb0b2604d400030ccb01540ccc0b2704d400030ccc01530cce0b2604d300030cce01530ccf0b2504d200030ccf01530ccf0b2504d200030ccf01530ccf0b2604d200030ccf01520ccf0b2604d200030ccf01520cd00b2604d200030cd001520cd00b2704d200030cd001510cd10b2704d200030cd101510cd10b2604d100030cd101510cd20b2604d100030cd201510cd30b2704d100030cd301500cd30b2604d100030cd301500cd40b2504cf00030cd401500cd40b2704d000030cd4014f0cd50b2704d000030cd5014f0cd60b2604cf00030cd6014f0cd60b2604cf00030cd6014f0cd70b2604ce00030cd7014e0cd70b2604ce00030cd7014e0cd70b2604ce00030cd7014e0cd80b2704cf00030cd8014d0cd90b2704ce00030cd9014d0cd90b2604cc00030cd9014d0cda0b2604cd00030cda014c0cdb0b2604cc00030cdb014c0cdc0b2604cc00030cdc014c0cdc0b2504cb00030cdc014c0cdd0b2604cb00030cdd014b⟩

theorem packedK3J1W4393_checked : checkPackedProductPage 5834 3 1 packedK3J1W4393 = true := by
  decide +kernel

private theorem packedK3J1W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4393_checked hwLo hwHi

def packedK3J1W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xcbc0b2504db00030cbc015c0cbd0b2704dc00030cbd015b0cbd0b2704dc00030cbd015b0cbd0b2604db00030cbd015b0cbe0b2704db00030cbe015a0cbf0b2704db00030cbf015a0cbf0b2604da00030cbf015a0cc00b2704da00030cc001590cc00b2704da00030cc001590cc10b2604d900030cc101590cc20b2604d900030cc201590cc20b2604d800030cc201580cc30b2604d800030cc301580cc40b2604d800030cc401580cc40b2704d900030cc401570cc50b2704d800030cc501570cc60b2604d700030cc601570cc60b2604d700030cc601570cc60b2704d700030cc601560cc70b2704d700030cc701560cc80b2604d600030cc80156⟩

theorem packedK3J1W4429_checked : checkPackedProductPage 5834 3 1 packedK3J1W4429 = true := by
  decide +kernel

private theorem packedK3J1W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4429_checked hwLo hwHi

theorem product_rows_k3_j1_covered5834 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 1 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J1W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J1W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J1W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J1W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J2W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xcf20b6804ec00030cf201410cf20b6a04ed00030cf201400cf30b6a04ed00030cf301400cf30b6a04ed00030cf301400cf40b6a04ed00030cf4013f0cf40b6a04ed00030cf4013f0cf50b6904ec00030cf5013f0cf60b6904eb00030cf6013f0cf60b6a04ec00030cf6013e0cf70b6a04eb00030cf7013e0cf70b6a04eb00030cf7013e0cf80b6a04eb00030cf8013d0cf80b6a04eb00030cf8013d0cf90b6904ea00030cf9013d0cfa0b6904e900030cfa013d0cfb0b6a04e900030cfb013c0cfb0b6904e900030cfb013c0cfc0b6904e900030cfc013c0cfc0b6b04ea00030cfc013b0cfd0b6a04e800030cfd013b0cfd0b6a04e800030cfd013b0cfe0b6904e800030cfe013b0cff0b6a04e700030cff013a0cff0b6a04e700030cff013a0d000b6904e700030d00013a0d010b6a04e700030d0101390d010b6a04e700030d0101390d010b6904e600030d0101390d020b6904e600030d0201390d030b6a04e600030d0301380d030b6a04e600030d0301380d030b6a04e500030d0301380d040b6b04e600030d0401370d050b6a04e500030d0501370d050b6904e400030d0501370d060b6904e300030d060137⟩

theorem packedK3J2W4321_checked : checkPackedProductPage 5834 3 2 packedK3J2W4321 = true := by
  decide +kernel

private theorem packedK3J2W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4321_checked hwLo hwHi

def packedK3J2W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xcdd0b6a04f800030cdd014b0cdd0b6904f800030cdd014b0cde0b6a04f800030cde014a0cdf0b6a04f700030cdf014a0cdf0b6a04f700030cdf014a0ce00b6904f700030ce0014a0ce00b6a04f700030ce001490ce10b6a04f700030ce101490ce20b6a04f600030ce201490ce40b6a04f500030ce401480ce40b6904f400030ce401480ce40b6904f400030ce401480ce50b6904f400030ce501480ce50b6a04f500030ce501470ce50b6a04f400030ce501470ce60b6904f400030ce601470ce70b6a04f400030ce701460ce70b6a04f300030ce701460ce80b6a04f300030ce801460ce80b6904f300030ce801460cea0b6a04f200030cea01450cea0b6a04f200030cea01450cea0b6a04f200030cea01450cea0b6a04f200030cea01440ceb0b6a04f200030ceb01440cec0b6a04f100030cec01440cec0b6904f100030cec01440cec0b6904ee00030cec01430ced0b6904ee00030ced01430cef0b6904ee00030cef01430cef0b6a04ef00030cef01420cef0b6a04ef00030cef01420cf00b6a04ef00030cf001420cf00b6b04f000030cf001410cf10b6a04ef00030cf101410cf20b6a04ee00030cf20141⟩

theorem packedK3J2W4357_checked : checkPackedProductPage 5834 3 2 packedK3J2W4357 = true := by
  decide +kernel

private theorem packedK3J2W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4357_checked hwLo hwHi

def packedK3J2W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xcc80b6a050300030cc801550cc90b6a050300030cc901550cc90b69050200030cc901550cca0b69050200030cca01550cca0b69050100030cca01540ccb0b69050100030ccb01540ccb0b69050100030ccb01540ccc0b6a050100030ccc01530cce0b6a050000030cce01530ccf0b6904ff00030ccf01530ccf0b6904ff00030ccf01530ccf0b6a04ff00030ccf01520ccf0b6a04ff00030ccf01520cd00b6904ff00030cd001520cd00b6a04ff00030cd001510cd10b6a04ff00030cd101510cd10b6a04fe00030cd101510cd20b6904fe00030cd201510cd30b6a04fe00030cd301500cd30b6a04fe00030cd301500cd40b6904fc00030cd401500cd40b6a04fd00030cd4014f0cd50b6a04fd00030cd5014f0cd60b6904fc00030cd6014f0cd60b6904fc00030cd6014f0cd70b6904fb00030cd7014e0cd70b6904fb00030cd7014e0cd70b6904fb00030cd7014e0cd80b6b04fc00030cd8014d0cd90b6a04fb00030cd9014d0cd90b6904f900030cd9014d0cda0b6a04fa00030cda014c0cdb0b6a04f900030cdb014c0cdc0b6a04f900030cdc014c0cdc0b6904f800030cdc014c0cdd0b6a04f800030cdd014b⟩

theorem packedK3J2W4393_checked : checkPackedProductPage 5834 3 2 packedK3J2W4393 = true := by
  decide +kernel

private theorem packedK3J2W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4393_checked hwLo hwHi

def packedK3J2W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xcbc0b68050800030cbc015c0cbd0b6a050900030cbd015b0cbd0b6a050900030cbd015b0cbd0b69050800030cbd015b0cbe0b6a050800030cbe015a0cbf0b6a050800030cbf015a0cbf0b6a050700030cbf015a0cc00b6a050700030cc001590cc00b6a050700030cc001590cc10b6a050600030cc101590cc20b6a050600030cc201590cc20b6a050500030cc201580cc30b6a050500030cc301580cc40b6a050500030cc401580cc40b6b050600030cc401570cc50b6a050500030cc501570cc60b69050400030cc601570cc60b69050400030cc601570cc60b6a050400030cc601560cc70b6a050400030cc701560cc80b6a050300030cc80156⟩

theorem packedK3J2W4429_checked : checkPackedProductPage 5834 3 2 packedK3J2W4429 = true := by
  decide +kernel

private theorem packedK3J2W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4429_checked hwLo hwHi

theorem product_rows_k3_j2_covered5834 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 3 2 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J2W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J2W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J2W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J2W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK4J0W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xca70ae704bc00030ca701660ca80ae604bb00030ca801660ca80ae704bc00030ca801650ca90ae704bc00030ca901650ca90ae704bb00030ca901650cab0ae804bb00030cab01640cab0ae704ba00030cab01640cab0ae704ba00030cab01640cad0ae704b900030cad01640cad0ae804ba00030cad01630cad0ae704b900030cad01630cad0ae704b900030cad01630cae0ae804b900030cae01620caf0ae804b900030caf01620cb00ae704b700030cb001620cb00ae604b700030cb001620cb00ae804b800030cb001610cb20ae704b700030cb201610cb20ae704b700030cb201610cb20ae804b700030cb201600cb30ae704b600030cb301600cb30ae704b600030cb301600cb40ae704b600030cb401600cb40ae804b600030cb4015f0cb50ae804b600030cb5015f0cb50ae704b500030cb5015f0cb60ae804b500030cb6015e0cb70ae804b500030cb7015e0cb70ae704b400030cb7015e0cba0ae504b100030cba015e0cbb0ae704b200030cbb015d0cbb0ae704b200030cbb015d0cbb0ae704b200030cbb015d0cbb0ae704b200030cbb015c0cbc0ae704b200030cbc015c0cbc0ae704b100030cbc015c⟩

theorem packedK4J0W4450_checked : checkPackedProductPage 5834 4 0 packedK4J0W4450 = true := by
  decide +kernel

private theorem packedK4J0W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4450_checked hwLo hwHi

def packedK4J0W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc920ae804c700030c9201700c930ae804c700030c9301700c930ae704c600030c9301700c940ae704c600030c94016f0c950ae704c500030c95016f0c950ae704c500030c95016f0c960ae704c500030c96016f0c970ae804c500030c97016e0c970ae804c500030c97016e0c980ae704c400030c98016e0c9a0ae704c200030c9a016d0c9a0ae704c200030c9a016d0c9a0ae704c200030c9a016d0c9b0ae604c200030c9b016d0c9b0ae804c300030c9b016c0c9b0ae704c200030c9b016c0c9c0ae704c200030c9c016c0c9d0ae704c100030c9d016b0c9d0ae704c100030c9d016b0c9d0ae704c100030c9d016b0c9e0ae604c000030c9e016b0c9e0ae804c100030c9e016a0c9f0ae704c000030c9f016a0ca00ae704c000030ca0016a0ca10ae804c000030ca101690ca10ae704bf00030ca101690ca20ae704bf00030ca201690ca20ae704bf00030ca201690ca40ae704be00030ca401680ca40ae704be00030ca401680ca50ae604bc00030ca501680ca50ae704bd00030ca501670ca50ae704bd00030ca501670ca60ae704bd00030ca601670ca60ae804be00030ca601660ca70ae804bd00030ca70166⟩

theorem packedK4J0W4486_checked : checkPackedProductPage 5834 4 0 packedK4J0W4486 = true := by
  decide +kernel

private theorem packedK4J0W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4486_checked hwLo hwHi

def packedK4J0W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc7e0ae704d100030c7e017b0c7e0ae804d100030c7e017a0c7f0ae804d100030c7f017a0c800ae704d000030c80017a0c800ae604cf00030c80017a0c820ae704cf00030c8201790c820ae704cf00030c8201790c830ae704ce00030c8301790c830ae804cf00030c8301780c830ae704ce00030c8301780c840ae704ce00030c8401780c840ae704ce00030c8401780c850ae804ce00030c8501770c850ae704cd00030c8501770c860ae704cd00030c8601770c870ae804cd00030c8701760c870ae804cd00030c8701760c870ae704cc00030c8701760c880ae704cc00030c8801760c880ae804cc00030c8801750c890ae704cb00030c8901750c890ae704cb00030c8901750c8a0ae804cb00030c8a01740c8b0ae704ca00030c8b01740c8b0ae704ca00030c8b01740c8c0ae704ca00030c8c01740c8e0ae704c800030c8e01730c8f0ae704c800030c8f01730c8f0ae704c800030c8f01730c8f0ae804c900030c8f01720c8f0ae704c800030c8f01720c900ae604c700030c9001720c900ae804c800030c9001710c900ae804c800030c9001710c910ae704c700030c9101710c910ae604c600030c910171⟩

theorem packedK4J0W4522_checked : checkPackedProductPage 5834 4 0 packedK4J0W4522 = true := by
  decide +kernel

private theorem packedK4J0W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4522_checked hwLo hwHi

def packedK4J0W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xc690ae804dc00030c6901850c6a0ae604d900030c6a01850c6a0ae604d900030c6a01850c6b0ae704da00030c6b01840c6b0ae704da00030c6b01840c6c0ae604d700030c6c01840c6c0ae704d800030c6c01830c6c0ae704d800030c6c01830c6d0ae604d800030c6d01830c6e0ae604d800030c6e01830c6e0ae804d900030c6e01820c6f0ae804d900030c6f01820c700ae604d700030c7001820c700ae804d800030c7001810c710ae804d800030c7101810c710ae704d700030c7101810c720ae704d700030c7201810c730ae804d700030c7301800c740ae604d500030c7401800c740ae604d500030c7401800c740ae804d600030c74017f0c770ae604d300030c77017f0c770ae604d300030c77017f0c770ae704d400030c77017e0c780ae704d400030c78017e0c780ae704d400030c78017e0c780ae604d300030c78017e0c790ae704d400030c79017d0c790ae704d400030c79017d0c7a0ae604d200030c7a017d0c7a0ae804d300030c7a017c0c7a0ae804d300030c7a017c0c7b0ae704d300030c7b017c0c7c0ae704d200030c7c017c0c7d0ae804d200030c7d017b0c7d0ae704d100030c7d017b⟩

theorem packedK4J0W4558_checked : checkPackedProductPage 5834 4 0 packedK4J0W4558 = true := by
  decide +kernel

private theorem packedK4J0W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4558_checked hwLo hwHi

def packedK4J0W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xc660ae804dd00030c6601860c670ae704dc00030c6701860c670ae704dc00030c6701860c680ae804dc00030c680185⟩

theorem packedK4J0W4594_checked : checkPackedProductPage 5834 4 0 packedK4J0W4594 = true := by
  decide +kernel

private theorem packedK4J0W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4594_checked hwLo hwHi

theorem product_rows_k4_j0_covered5834 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 0 row = true := by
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
  ⟨4450, 36, 3, 0xca70ae704bc00030ca701660ca80ae604bb00030ca801660ca80ae704bc00030ca801650ca90ae704bc00030ca901650ca90ae704bb00030ca901650cab0ae804bb00030cab01640cab0ae704ba00030cab01640cab0ae704ba00030cab01640cad0ae704b900030cad01640cad0ae804ba00030cad01630cad0ae704b900030cad01630cad0ae704b900030cad01630cae0ae804b900030cae01620caf0ae804b900030caf01620cb00ae704b700030cb001620cb00ae604b700030cb001620cb00ae804b800030cb001610cb20ae704b700030cb201610cb20ae704b700030cb201610cb20ae804b700030cb201600cb30ae704b600030cb301600cb30ae704b600030cb301600cb40ae704b600030cb401600cb40ae804b600030cb4015f0cb50ae804b600030cb5015f0cb50ae704b500030cb5015f0cb60ae804b500030cb6015e0cb70ae804b500030cb7015e0cb70ae704b400030cb7015e0cba0ae504b100030cba015e0cbb0ae704b200030cbb015d0cbb0ae704b200030cbb015d0cbb0ae704b200030cbb015d0cbb0ae704b200030cbb015c0cbc0ae704b200030cbc015c0cbc0ae704b100030cbc015c⟩

theorem packedK4J1W4450_checked : checkPackedProductPage 5834 4 1 packedK4J1W4450 = true := by
  decide +kernel

private theorem packedK4J1W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4450_checked hwLo hwHi

def packedK4J1W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc920ae804c700030c9201700c930ae804c700030c9301700c930ae704c600030c9301700c940ae704c600030c94016f0c950ae704c500030c95016f0c950ae704c500030c95016f0c960ae704c500030c96016f0c970ae804c500030c97016e0c970ae804c500030c97016e0c980ae704c400030c98016e0c9a0ae704c200030c9a016d0c9a0ae704c200030c9a016d0c9a0ae704c200030c9a016d0c9b0ae604c200030c9b016d0c9b0ae804c300030c9b016c0c9b0ae704c200030c9b016c0c9c0ae704c200030c9c016c0c9d0ae704c100030c9d016b0c9d0ae704c100030c9d016b0c9d0ae704c100030c9d016b0c9e0ae604c000030c9e016b0c9e0ae804c100030c9e016a0c9f0ae704c000030c9f016a0ca00ae704c000030ca0016a0ca10ae804c000030ca101690ca10ae704bf00030ca101690ca20ae704bf00030ca201690ca20ae704bf00030ca201690ca40ae704be00030ca401680ca40ae704be00030ca401680ca50ae604bc00030ca501680ca50ae704bd00030ca501670ca50ae704bd00030ca501670ca60ae704bd00030ca601670ca60ae804be00030ca601660ca70ae804bd00030ca70166⟩

theorem packedK4J1W4486_checked : checkPackedProductPage 5834 4 1 packedK4J1W4486 = true := by
  decide +kernel

private theorem packedK4J1W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4486_checked hwLo hwHi

def packedK4J1W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc7e0ae704d100030c7e017b0c7e0ae804d100030c7e017a0c7f0ae804d100030c7f017a0c800ae704d000030c80017a0c800ae604cf00030c80017a0c820ae704cf00030c8201790c820ae704cf00030c8201790c830ae704ce00030c8301790c830ae804cf00030c8301780c830ae704ce00030c8301780c840ae704ce00030c8401780c840ae704ce00030c8401780c850ae804ce00030c8501770c850ae704cd00030c8501770c860ae704cd00030c8601770c870ae804cd00030c8701760c870ae804cd00030c8701760c870ae704cc00030c8701760c880ae704cc00030c8801760c880ae804cc00030c8801750c890ae704cb00030c8901750c890ae704cb00030c8901750c8a0ae804cb00030c8a01740c8b0ae704ca00030c8b01740c8b0ae704ca00030c8b01740c8c0ae704ca00030c8c01740c8e0ae704c800030c8e01730c8f0ae704c800030c8f01730c8f0ae704c800030c8f01730c8f0ae804c900030c8f01720c8f0ae704c800030c8f01720c900ae604c700030c9001720c900ae804c800030c9001710c900ae804c800030c9001710c910ae704c700030c9101710c910ae604c600030c910171⟩

theorem packedK4J1W4522_checked : checkPackedProductPage 5834 4 1 packedK4J1W4522 = true := by
  decide +kernel

private theorem packedK4J1W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4522_checked hwLo hwHi

def packedK4J1W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xc690ae804dc00030c6901850c6a0ae604d900030c6a01850c6a0ae604d900030c6a01850c6b0ae704da00030c6b01840c6b0ae704da00030c6b01840c6c0ae604d700030c6c01840c6c0ae704d800030c6c01830c6c0ae704d800030c6c01830c6d0ae604d800030c6d01830c6e0ae604d800030c6e01830c6e0ae804d900030c6e01820c6f0ae804d900030c6f01820c700ae604d700030c7001820c700ae804d800030c7001810c710ae804d800030c7101810c710ae704d700030c7101810c720ae704d700030c7201810c730ae804d700030c7301800c740ae604d500030c7401800c740ae604d500030c7401800c740ae804d600030c74017f0c770ae604d300030c77017f0c770ae604d300030c77017f0c770ae704d400030c77017e0c780ae704d400030c78017e0c780ae704d400030c78017e0c780ae604d300030c78017e0c790ae704d400030c79017d0c790ae704d400030c79017d0c7a0ae604d200030c7a017d0c7a0ae804d300030c7a017c0c7a0ae804d300030c7a017c0c7b0ae704d300030c7b017c0c7c0ae704d200030c7c017c0c7d0ae804d200030c7d017b0c7d0ae704d100030c7d017b⟩

theorem packedK4J1W4558_checked : checkPackedProductPage 5834 4 1 packedK4J1W4558 = true := by
  decide +kernel

private theorem packedK4J1W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4558_checked hwLo hwHi

def packedK4J1W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xc660ae804dd00030c6601860c670ae704dc00030c6701860c670ae704dc00030c6701860c680ae804dc00030c680185⟩

theorem packedK4J1W4594_checked : checkPackedProductPage 5834 4 1 packedK4J1W4594 = true := by
  decide +kernel

private theorem packedK4J1W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4594_checked hwLo hwHi

theorem product_rows_k4_j1_covered5834 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 1 row = true := by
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
  ⟨4450, 36, 3, 0xca70ae604bb00030ca701660ca80ae504ba00030ca801660ca80ae604bb00030ca801650ca90ae604bb00030ca901650ca90ae604ba00030ca901650cab0ae604ba00030cab01640cab0ae604b900030cab01640cab0ae604b900030cab01640cad0ae504b800030cad01640cad0ae604b900030cad01630cad0ae504b800030cad01630cad0ae504b800030cad01630cae0ae604b800030cae01620caf0ae604b800030caf01620cb00ae504b600030cb001620cb00ae504b600030cb001620cb00ae604b700030cb001610cb20ae604b600030cb201610cb20ae604b600030cb201610cb20ae604b600030cb201600cb30ae604b500030cb301600cb30ae604b500030cb301600cb40ae604b500030cb401600cb40ae604b500030cb4015f0cb50ae604b500030cb5015f0cb50ae504b400030cb5015f0cb60ae604b400030cb6015e0cb70ae604b400030cb7015e0cb70ae604b300030cb7015e0cba0ae404b000030cba015e0cbb0ae504b100030cbb015d0cbb0ae504b100030cbb015d0cbb0ae504b100030cbb015d0cbb0ae604b100030cbb015c0cbc0ae604b100030cbc015c0cbc0ae504b000030cbc015c⟩

theorem packedK4J2W4450_checked : checkPackedProductPage 5834 4 2 packedK4J2W4450 = true := by
  decide +kernel

private theorem packedK4J2W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4450_checked hwLo hwHi

def packedK4J2W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc920ae604c600030c9201700c930ae604c600030c9301700c930ae604c500030c9301700c940ae604c500030c94016f0c950ae504c400030c95016f0c950ae504c400030c95016f0c960ae504c400030c96016f0c970ae604c400030c97016e0c970ae604c400030c97016e0c980ae604c300030c98016e0c9a0ae504c100030c9a016d0c9a0ae504c100030c9a016d0c9a0ae504c100030c9a016d0c9b0ae504c100030c9b016d0c9b0ae604c200030c9b016c0c9b0ae604c100030c9b016c0c9c0ae504c100030c9c016c0c9d0ae604c000030c9d016b0c9d0ae504c000030c9d016b0c9d0ae504c000030c9d016b0c9e0ae504bf00030c9e016b0c9e0ae604c000030c9e016a0c9f0ae604bf00030c9f016a0ca00ae604bf00030ca0016a0ca10ae604bf00030ca101690ca10ae504be00030ca101690ca20ae504be00030ca201690ca20ae504be00030ca201690ca40ae604bd00030ca401680ca40ae504bd00030ca401680ca50ae504bb00030ca501680ca50ae604bc00030ca501670ca50ae604bc00030ca501670ca60ae604bc00030ca601670ca60ae704bd00030ca601660ca70ae604bc00030ca70166⟩

theorem packedK4J2W4486_checked : checkPackedProductPage 5834 4 2 packedK4J2W4486 = true := by
  decide +kernel

private theorem packedK4J2W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4486_checked hwLo hwHi

def packedK4J2W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc7e0ae504d000030c7e017b0c7e0ae604d000030c7e017a0c7f0ae604d000030c7f017a0c800ae504cf00030c80017a0c800ae504ce00030c80017a0c820ae604ce00030c8201790c820ae604ce00030c8201790c830ae504cd00030c8301790c830ae604ce00030c8301780c830ae504cd00030c8301780c840ae504cd00030c8401780c840ae504cd00030c8401780c850ae604cd00030c8501770c850ae604cc00030c8501770c860ae604cc00030c8601770c870ae604cc00030c8701760c870ae604cc00030c8701760c870ae604cb00030c8701760c880ae504cb00030c8801760c880ae604cb00030c8801750c890ae604ca00030c8901750c890ae604ca00030c8901750c8a0ae604ca00030c8a01740c8b0ae604c900030c8b01740c8b0ae604c900030c8b01740c8c0ae504c900030c8c01740c8e0ae504c700030c8e01730c8f0ae504c700030c8f01730c8f0ae504c700030c8f01730c8f0ae604c800030c8f01720c8f0ae604c700030c8f01720c900ae504c600030c9001720c900ae604c700030c9001710c900ae604c700030c9001710c910ae604c600030c9101710c910ae504c500030c910171⟩

theorem packedK4J2W4522_checked : checkPackedProductPage 5834 4 2 packedK4J2W4522 = true := by
  decide +kernel

private theorem packedK4J2W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4522_checked hwLo hwHi

def packedK4J2W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xc690ae604db00030c6901850c6a0ae504d800030c6a01850c6a0ae504d800030c6a01850c6b0ae604d900030c6b01840c6b0ae604d900030c6b01840c6c0ae404d600030c6c01840c6c0ae504d700030c6c01830c6c0ae504d700030c6c01830c6d0ae504d700030c6d01830c6e0ae504d700030c6e01830c6e0ae604d800030c6e01820c6f0ae604d800030c6f01820c700ae404d600030c7001820c700ae604d700030c7001810c710ae604d700030c7101810c710ae504d600030c7101810c720ae504d600030c7201810c730ae604d600030c7301800c740ae504d400030c7401800c740ae504d400030c7401800c740ae604d500030c74017f0c770ae504d200030c77017f0c770ae404d200030c77017f0c770ae604d300030c77017e0c780ae504d300030c78017e0c780ae504d300030c78017e0c780ae404d200030c78017e0c790ae604d300030c79017d0c790ae604d300030c79017d0c7a0ae504d100030c7a017d0c7a0ae604d200030c7a017c0c7a0ae604d200030c7a017c0c7b0ae604d200030c7b017c0c7c0ae504d100030c7c017c0c7d0ae604d100030c7d017b0c7d0ae604d000030c7d017b⟩

theorem packedK4J2W4558_checked : checkPackedProductPage 5834 4 2 packedK4J2W4558 = true := by
  decide +kernel

private theorem packedK4J2W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4558_checked hwLo hwHi

def packedK4J2W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xc660ae604dc00030c6601860c670ae504db00030c6701860c670ae504db00030c6701860c680ae604db00030c680185⟩

theorem packedK4J2W4594_checked : checkPackedProductPage 5834 4 2 packedK4J2W4594 = true := by
  decide +kernel

private theorem packedK4J2W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4594_checked hwLo hwHi

theorem product_rows_k4_j2_covered5834 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 2 row = true := by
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
  ⟨4450, 36, 3, 0xca70b2904e800030ca701660ca80b2804e700030ca801660ca80b2904e800030ca801650ca90b2904e800030ca901650ca90b2804e700030ca901650cab0b2904e700030cab01640cab0b2904e600030cab01640cab0b2904e600030cab01640cad0b2804e500030cad01640cad0b2a04e600030cad01630cad0b2904e500030cad01630cad0b2904e500030cad01630cae0b2a04e500030cae01620caf0b2a04e500030caf01620cb00b2804e300030cb001620cb00b2804e300030cb001620cb00b2a04e400030cb001610cb20b2904e300030cb201610cb20b2904e300030cb201610cb20b2904e300030cb201600cb30b2904e200030cb301600cb30b2904e200030cb301600cb40b2904e200030cb401600cb40b2904e200030cb4015f0cb50b2904e200030cb5015f0cb50b2904e100030cb5015f0cb60b2904e100030cb6015e0cb70b2904e100030cb7015e0cb70b2904e000030cb7015e0cba0b2704dd00030cba015e0cbb0b2904de00030cbb015d0cbb0b2804de00030cbb015d0cbb0b2804de00030cbb015d0cbb0b2904de00030cbb015c0cbc0b2904de00030cbc015c0cbc0b2804dd00030cbc015c⟩

theorem packedK4J3W4450_checked : checkPackedProductPage 5834 4 3 packedK4J3W4450 = true := by
  decide +kernel

private theorem packedK4J3W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4450_checked hwLo hwHi

def packedK4J3W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc920b2a04f300030c9201700c930b2a04f300030c9301700c930b2904f200030c9301700c940b2a04f200030c94016f0c950b2904f100030c95016f0c950b2904f100030c95016f0c960b2904f100030c96016f0c970b2a04f100030c97016e0c970b2a04f100030c97016e0c980b2904f000030c98016e0c9a0b2904ee00030c9a016d0c9a0b2904ee00030c9a016d0c9a0b2804ee00030c9a016d0c9b0b2804ee00030c9b016d0c9b0b2a04ef00030c9b016c0c9b0b2904ee00030c9b016c0c9c0b2904ee00030c9c016c0c9d0b2904ed00030c9d016b0c9d0b2904ed00030c9d016b0c9d0b2904ed00030c9d016b0c9e0b2804ec00030c9e016b0c9e0b2a04ed00030c9e016a0c9f0b2904ec00030c9f016a0ca00b2904ec00030ca0016a0ca10b2a04ec00030ca101690ca10b2904eb00030ca101690ca20b2904eb00030ca201690ca20b2904eb00030ca201690ca40b2904ea00030ca401680ca40b2904ea00030ca401680ca50b2704e800030ca501680ca50b2904e900030ca501670ca50b2904e900030ca501670ca60b2904e900030ca601670ca60b2a04ea00030ca601660ca70b2a04e900030ca70166⟩

theorem packedK4J3W4486_checked : checkPackedProductPage 5834 4 3 packedK4J3W4486 = true := by
  decide +kernel

private theorem packedK4J3W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4486_checked hwLo hwHi

def packedK4J3W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc7e0b2904fd00030c7e017b0c7e0b2a04fd00030c7e017a0c7f0b2904fd00030c7f017a0c800b2904fc00030c80017a0c800b2804fb00030c80017a0c820b2904fb00030c8201790c820b2904fb00030c8201790c830b2904fa00030c8301790c830b2a04fb00030c8301780c830b2904fa00030c8301780c840b2904fa00030c8401780c840b2904fa00030c8401780c850b2a04fa00030c8501770c850b2904f900030c8501770c860b2904f900030c8601770c870b2a04f900030c8701760c870b2a04f900030c8701760c870b2904f800030c8701760c880b2904f800030c8801760c880b2a04f800030c8801750c890b2904f700030c8901750c890b2904f700030c8901750c8a0b2a04f700030c8a01740c8b0b2904f600030c8b01740c8b0b2904f600030c8b01740c8c0b2904f600030c8c01740c8e0b2804f400030c8e01730c8f0b2804f400030c8f01730c8f0b2804f400030c8f01730c8f0b2a04f500030c8f01720c8f0b2904f400030c8f01720c900b2804f300030c9001720c900b2a04f400030c9001710c900b2a04f400030c9001710c910b2904f300030c9101710c910b2904f200030c910171⟩

theorem packedK4J3W4522_checked : checkPackedProductPage 5834 4 3 packedK4J3W4522 = true := by
  decide +kernel

private theorem packedK4J3W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4522_checked hwLo hwHi

def packedK4J3W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xc690b29050800030c6901850c6a0b28050500030c6a01850c6a0b28050500030c6a01850c6b0b29050600030c6b01840c6b0b29050600030c6b01840c6c0b27050300030c6c01840c6c0b29050400030c6c01830c6c0b29050400030c6c01830c6d0b28050400030c6d01830c6e0b28050400030c6e01830c6e0b2a050500030c6e01820c6f0b29050500030c6f01820c700b29050300030c7001820c700b2a050400030c7001810c710b2a050400030c7101810c710b29050300030c7101810c720b29050300030c7201810c730b2a050300030c7301800c740b29050100030c7401800c740b29050100030c7401800c740b2a050200030c74017f0c770b2804ff00030c77017f0c770b2804ff00030c77017f0c770b29050000030c77017e0c780b29050000030c78017e0c780b29050000030c78017e0c780b2804ff00030c78017e0c790b2a050000030c79017d0c790b2a050000030c79017d0c7a0b2904fe00030c7a017d0c7a0b2904ff00030c7a017c0c7a0b2904ff00030c7a017c0c7b0b2904ff00030c7b017c0c7c0b2904fe00030c7c017c0c7d0b2a04fe00030c7d017b0c7d0b2904fd00030c7d017b⟩

theorem packedK4J3W4558_checked : checkPackedProductPage 5834 4 3 packedK4J3W4558 = true := by
  decide +kernel

private theorem packedK4J3W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4558_checked hwLo hwHi

def packedK4J3W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xc660b2a050900030c6601860c670b29050800030c6701860c670b28050800030c6701860c680b29050800030c680185⟩

theorem packedK4J3W4594_checked : checkPackedProductPage 5834 4 3 packedK4J3W4594 = true := by
  decide +kernel

private theorem packedK4J3W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4594_checked hwLo hwHi

theorem product_rows_k4_j3_covered5834 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 4 3 row = true := by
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
  ⟨4598, 36, 3, 0xc520aa504ba00030c5201910c520aa604bb00030c5201900c530aa604bb00030c5301900c540aa504b900030c5401900c540aa504b900030c5401900c540aa604ba00030c54018f0c550aa604ba00030c55018f0c570aa404b800030c57018f0c570aa604b900030c57018e0c570aa604b900030c57018e0c570aa504b800030c57018e0c580aa504b800030c58018e0c580aa604b800030c58018d0c590aa604b800030c59018d0c590aa504b700030c59018d0c5a0aa604b700030c5a018c0c5b0aa504b700030c5b018c0c5b0aa404b500030c5b018c0c5c0aa604b600030c5c018b0c5d0aa504b500030c5d018b0c5e0aa504b500030c5e018b0c5e0aa504b500030c5e018b0c5e0aa604b500030c5e018a0c5f0aa404b300030c5f018a0c5f0aa404b300030c5f018a0c600aa604b400030c6001890c600aa604b400030c6001890c610aa604b400030c6101890c620aa404b200030c6201890c630aa504b200030c6301880c630aa504b200030c6301880c640aa404b200030c6401880c640aa504b200030c6401870c650aa404b100030c6501870c650aa404b100030c6501870c660aa404b000030c660187⟩

theorem packedK5J0W4598_checked : checkPackedProductPage 5834 5 0 packedK5J0W4598 = true := by
  decide +kernel

private theorem packedK5J0W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4598_checked hwLo hwHi

def packedK5J0W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xc3d0aa604c600030c3d019b0c3e0aa504c500030c3e019b0c3e0aa504c500030c3e019b0c3f0aa604c500030c3f019a0c3f0aa504c400030c3f019a0c400aa404c300030c40019a0c400aa604c400030c4001990c410aa604c400030c4101990c420aa504c300030c4201990c420aa504c300030c4201990c420aa604c300030c4201980c430aa604c300030c4301980c440aa504c200030c4401980c440aa604c200030c4401970c450aa504c100030c4501970c460aa504c100030c4601970c460aa604c100030c4601960c470aa504c000030c4701960c480aa504c000030c4801960c480aa504c000030c4801960c480aa604c000030c4801950c490aa504bf00030c4901950c4b0aa404bd00030c4b01950c4c0aa504be00030c4c01940c4c0aa504be00030c4c01940c4c0aa404bd00030c4c01940c4c0aa404bd00030c4c01940c4d0aa504bd00030c4d01930c4d0aa504bd00030c4d01930c4d0aa504bd00030c4d01930c4e0aa604bd00030c4e01920c4e0aa604bd00030c4e01920c4f0aa504bc00030c4f01920c500aa404bb00030c5001920c510aa604bc00030c5101910c510aa604bc00030c510191⟩

theorem packedK5J0W4634_checked : checkPackedProductPage 5834 5 0 packedK5J0W4634 = true := by
  decide +kernel

private theorem packedK5J0W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4634_checked hwLo hwHi

def packedK5J0W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xc280aa404d000030c2801a60c280aa504d000030c2801a50c290aa504cf00030c2901a50c290aa504cf00030c2901a50c2a0aa604cf00030c2a01a40c2b0aa504ce00030c2b01a40c2b0aa504ce00030c2b01a40c2c0aa604ce00030c2c01a30c2d0aa604ce00030c2d01a30c2d0aa504cd00030c2d01a30c2d0aa504cc00030c2d01a30c2e0aa504cd00030c2e01a20c2f0aa504cd00030c2f01a20c2f0aa504cc00030c2f01a20c300aa604cc00030c3001a10c310aa604cc00030c3101a10c310aa504cb00030c3101a10c320aa504cb00030c3201a10c320aa604cb00030c3201a00c330aa604cb00030c3301a00c340aa504ca00030c3401a00c340aa604ca00030c34019f0c350aa504c900030c35019f0c360aa504c900030c36019f0c360aa504c900030c36019f0c370aa504c800030c37019e0c370aa504c800030c37019e0c380aa504c800030c38019e0c380aa604c800030c38019d0c390aa604c800030c39019d0c390aa504c700030c39019d0c3a0aa404c500030c3a019d0c3a0aa504c600030c3a019c0c3b0aa504c600030c3b019c0c3c0aa504c600030c3c019c0c3c0aa604c600030c3c019b⟩

theorem packedK5J0W4670_checked : checkPackedProductPage 5834 5 0 packedK5J0W4670 = true := by
  decide +kernel

private theorem packedK5J0W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4670_checked hwLo hwHi

def packedK5J0W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xc130aa504da00030c1301b00c140aa504d900030c1401b00c150aa604da00030c1501af0c150aa504d900030c1501af0c150aa504d900030c1501af0c160aa604da00030c1601ae0c170aa504d800030c1701ae0c170aa504d800030c1701ae0c180aa504d800030c1801ae0c1a0aa504d700030c1a01ad0c1a0aa504d600030c1a01ad0c1a0aa404d600030c1a01ad0c1a0aa604d700030c1a01ac0c1b0aa604d700030c1b01ac0c1b0aa504d600030c1b01ac0c1c0aa404d500030c1c01ac0c1d0aa604d600030c1d01ab0c1d0aa504d500030c1d01ab0c1d0aa504d500030c1d01ab0c1e0aa604d500030c1e01aa0c1f0aa504d400030c1f01aa0c200aa404d300030c2001aa0c210aa404d300030c2101aa0c210aa604d400030c2101a90c210aa504d300030c2101a90c210aa504d300030c2101a90c220aa604d300030c2201a80c230aa604d300030c2301a80c240aa504d100030c2401a80c240aa404d100030c2401a80c250aa604d200030c2501a70c250aa604d200030c2501a70c260aa504d100030c2601a70c270aa604d100030c2701a60c270aa604d100030c2701a60c270aa504d000030c2701a6⟩

theorem packedK5J0W4706_checked : checkPackedProductPage 5834 5 0 packedK5J0W4706 = true := by
  decide +kernel

private theorem packedK5J0W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4706_checked hwLo hwHi

def packedK5J0W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xbff0aa604e500030bff01ba0bff0aa504e400030bff01ba0bff0aa504e400030bff01ba0c000aa604e500030c0001b90c000aa404e300030c0001b90c010aa404e300030c0101b90c030aa404e100030c0301b90c030aa504e200030c0301b80c040aa504e200030c0401b80c040aa504e200030c0401b80c040aa604e200030c0401b70c040aa504e100030c0401b70c050aa504e100030c0501b70c060aa504e100030c0601b70c060aa604e100030c0601b60c070aa504e100030c0701b60c080aa404e000030c0801b60c080aa604e100030c0801b50c090aa504df00030c0901b50c090aa504df00030c0901b50c0a0aa504df00030c0a01b50c0a0aa604df00030c0a01b40c0c0aa504de00030c0c01b40c0c0aa504de00030c0c01b40c0c0aa504de00030c0c01b30c0d0aa404dc00030c0d01b30c0e0aa404dc00030c0e01b30c0e0aa404dc00030c0e01b30c0e0aa604dd00030c0e01b20c0f0aa504dc00030c0f01b20c110aa404da00030c1101b20c120aa504db00030c1201b10c120aa504db00030c1201b10c120aa504db00030c1201b10c130aa604db00030c1301b00c130aa604db00030c1301b0⟩

theorem packedK5J0W4742_checked : checkPackedProductPage 5834 5 0 packedK5J0W4742 = true := by
  decide +kernel

private theorem packedK5J0W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4742_checked hwLo hwHi

def packedK5J0W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xbe90aa504ef00030be901c50bea0aa604ef00030bea01c40beb0aa604ef00030beb01c40beb0aa504ee00030beb01c40bec0aa404ed00030bec01c40bec0aa604ee00030bec01c30bed0aa504ed00030bed01c30bed0aa504ed00030bed01c30bee0aa604ee00030bee01c20bef0aa604ed00030bef01c20bef0aa504ec00030bef01c20bf00aa404eb00030bf001c20bf10aa604ec00030bf101c10bf10aa504eb00030bf101c10bf20aa504eb00030bf201c10bf30aa604eb00030bf301c00bf30aa604eb00030bf301c00bf30aa504ea00030bf301c00bf40aa504ea00030bf401c00bf40aa504ea00030bf401bf0bf50aa504e900030bf501bf0bf60aa504e900030bf601bf0bf60aa604ea00030bf601be0bf70aa604e900030bf701be0bf70aa504e800030bf701be0bf80aa404e700030bf801be0bf90aa504e700030bf901bd0bfa0aa504e700030bfa01bd0bfa0aa504e700030bfa01bd0bfa0aa604e700030bfa01bc0bfb0aa604e700030bfb01bc0bfb0aa504e600030bfb01bc0bfc0aa604e600030bfc01bb0bfd0aa604e600030bfd01bb0bfd0aa504e500030bfd01bb0bfe0aa504e400030bfe01bb⟩

theorem packedK5J0W4778_checked : checkPackedProductPage 5834 5 0 packedK5J0W4778 = true := by
  decide +kernel

private theorem packedK5J0W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4778_checked hwLo hwHi

def packedK5J0W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xbd40aa604fa00030bd401cf0bd50aa504f900030bd501cf0bd60aa404f800030bd601cf0bd70aa604f900030bd701ce0bd70aa604f900030bd701ce0bd90aa404f600030bd901ce0bd90aa504f700030bd901cd0bd90aa504f700030bd901cd0bda0aa504f700030bda01cd0bda0aa404f600030bda01cd0bdb0aa604f700030bdb01cc0bdb0aa504f600030bdb01cc0bdc0aa404f600030bdc01cc0bdd0aa504f500030bdd01cb0bdd0aa504f500030bdd01cb0bdd0aa504f500030bdd01cb0be00aa304f200030be001cb0be10aa504f300030be101ca0be10aa504f300030be101ca0be10aa404f200030be101ca0be10aa504f300030be101c90be20aa504f300030be201c90be20aa504f300030be201c90be20aa604f300030be201c80be30aa604f300030be301c80be30aa504f200030be301c80be40aa504f100030be401c80be40aa604f200030be401c70be50aa504f100030be501c70be60aa504f100030be601c70be60aa604f200030be601c60be60aa604f100030be601c60be70aa504f000030be701c60be80aa404ef00030be801c60be80aa604f000030be801c50be90aa604f000030be901c5⟩

theorem packedK5J0W4814_checked : checkPackedProductPage 5834 5 0 packedK5J0W4814 = true := by
  decide +kernel

private theorem packedK5J0W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4814_checked hwLo hwHi

def packedK5J0W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xbc00aa5050400030bc001da0bc20aa5050300030bc201d90bc20aa5050300030bc201d90bc20aa5050200030bc201d90bc20aa5050200030bc201d80bc30aa5050200030bc301d80bc40aa5050200030bc401d80bc40aa304ff00030bc401d80bc50aa4050000030bc501d70bc60aa4050000030bc601d70bc60aa4050000030bc601d70bc60aa6050100030bc601d60bc70aa6050100030bc701d60bc80aa504ff00030bc801d60bc80aa5050000030bc801d50bc80aa5050000030bc801d50bc90aa5050000030bc901d50bca0aa504ff00030bca01d50bca0aa604ff00030bca01d40bcb0aa604ff00030bcb01d40bcc0aa504fe00030bcc01d40bcc0aa604fe00030bcc01d30bcd0aa504fd00030bcd01d30bcd0aa504fd00030bcd01d30bce0aa504fd00030bce01d30bce0aa604fd00030bce01d20bcf0aa604fd00030bcf01d20bcf0aa504fc00030bcf01d20bd00aa604fc00030bd001d10bd10aa604fc00030bd101d10bd10aa504fb00030bd101d10bd20aa504fa00030bd201d10bd20aa604fb00030bd201d00bd30aa604fb00030bd301d00bd40aa404f900030bd401d00bd40aa604fa00030bd401cf⟩

theorem packedK5J0W4850_checked : checkPackedProductPage 5834 5 0 packedK5J0W4850 = true := by
  decide +kernel

private theorem packedK5J0W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4850_checked hwLo hwHi

def packedK5J0W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xbab0aa5050e00030bab01e40bac0aa5050e00030bac01e40bad0aa6050e00030bad01e30bad0aa4050b00030bad01e30baf0aa4050b00030baf01e30baf0aa4050b00030baf01e30bb00aa5050c00030bb001e20bb00aa5050b00030bb001e20bb00aa4050b00030bb001e20bb10aa6050c00030bb101e10bb10aa6050c00030bb101e10bb20aa4050a00030bb201e10bb20aa6050b00030bb201e00bb30aa6050b00030bb301e00bb30aa5050a00030bb301e00bb40aa4050900030bb401e00bb40aa5050900030bb401df0bb50aa5050900030bb501df0bb60aa5050900030bb601df0bb60aa5050800030bb601de0bb70aa5050800030bb701de0bb70aa5050800030bb701de0bb80aa5050800030bb801de0bb80aa6050800030bb801dd0bb90aa6050800030bb901dd0bba0aa5050700030bba01dd0bba0aa6050800030bba01dc0bba0aa6050700030bba01dc0bbb0aa5050600030bbb01dc0bbc0aa5050600030bbc01dc0bbd0aa6050600030bbd01db0bbd0aa5050500030bbd01db0bbd0aa5050500030bbd01db0bbe0aa6050500030bbe01da0bbf0aa6050500030bbf01da0bbf0aa5050400030bbf01da⟩

theorem packedK5J0W4886_checked : checkPackedProductPage 5834 5 0 packedK5J0W4886 = true := by
  decide +kernel

private theorem packedK5J0W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4886_checked hwLo hwHi

def packedK5J0W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xba40aa6051300030ba401e70ba40aa6051200030ba401e70ba40aa6051200030ba401e70ba50aa5051100030ba501e70ba60aa5051100030ba601e70ba70aa5051000030ba701e60ba70aa5051000030ba701e60ba80aa5051000030ba801e60ba80aa5051000030ba801e50ba90aa5051000030ba901e50baa0aa5050f00030baa01e50baa0aa5050f00030baa01e50baa0aa6050f00030baa01e4⟩

theorem packedK5J0W4922_checked : checkPackedProductPage 5834 5 0 packedK5J0W4922 = true := by
  decide +kernel

private theorem packedK5J0W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4922_checked hwLo hwHi

theorem product_rows_k5_j0_covered5834 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 0 row = true := by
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
  ⟨4598, 36, 3, 0xc520aa604bb00030c5201910c520aa704bc00030c5201900c530aa704bc00030c5301900c540aa604ba00030c5401900c540aa604ba00030c5401900c540aa704bb00030c54018f0c550aa704bb00030c55018f0c570aa604b900030c57018f0c570aa704ba00030c57018e0c570aa704ba00030c57018e0c570aa704b900030c57018e0c580aa604b900030c58018e0c580aa704b900030c58018d0c590aa704b900030c59018d0c590aa704b800030c59018d0c5a0aa704b800030c5a018c0c5b0aa704b800030c5b018c0c5b0aa604b600030c5b018c0c5c0aa704b700030c5c018b0c5d0aa704b600030c5d018b0c5e0aa604b600030c5e018b0c5e0aa604b600030c5e018b0c5e0aa704b600030c5e018a0c5f0aa604b400030c5f018a0c5f0aa604b400030c5f018a0c600aa704b500030c6001890c600aa704b500030c6001890c610aa704b500030c6101890c620aa604b300030c6201890c630aa704b300030c6301880c630aa704b300030c6301880c640aa604b300030c6401880c640aa704b300030c6401870c650aa604b200030c6501870c650aa604b200030c6501870c660aa504b100030c660187⟩

theorem packedK5J1W4598_checked : checkPackedProductPage 5834 5 1 packedK5J1W4598 = true := by
  decide +kernel

private theorem packedK5J1W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4598_checked hwLo hwHi

def packedK5J1W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xc3d0aa704c700030c3d019b0c3e0aa604c600030c3e019b0c3e0aa604c600030c3e019b0c3f0aa704c600030c3f019a0c3f0aa704c500030c3f019a0c400aa604c400030c40019a0c400aa704c500030c4001990c410aa704c500030c4101990c420aa604c400030c4201990c420aa604c400030c4201990c420aa704c400030c4201980c430aa704c400030c4301980c440aa704c300030c4401980c440aa704c300030c4401970c450aa704c200030c4501970c460aa704c200030c4601970c460aa804c200030c4601960c470aa704c100030c4701960c480aa704c100030c4801960c480aa604c100030c4801960c480aa704c100030c4801950c490aa704c000030c4901950c4b0aa504be00030c4b01950c4c0aa704bf00030c4c01940c4c0aa704bf00030c4c01940c4c0aa604be00030c4c01940c4c0aa604be00030c4c01940c4d0aa704be00030c4d01930c4d0aa704be00030c4d01930c4d0aa704be00030c4d01930c4e0aa704be00030c4e01920c4e0aa704be00030c4e01920c4f0aa704bd00030c4f01920c500aa604bc00030c5001920c510aa704bd00030c5101910c510aa704bd00030c510191⟩

theorem packedK5J1W4634_checked : checkPackedProductPage 5834 5 1 packedK5J1W4634 = true := by
  decide +kernel

private theorem packedK5J1W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4634_checked hwLo hwHi

def packedK5J1W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xc280aa604d100030c2801a60c280aa704d100030c2801a50c290aa604d000030c2901a50c290aa604d000030c2901a50c2a0aa704d000030c2a01a40c2b0aa704cf00030c2b01a40c2b0aa704cf00030c2b01a40c2c0aa704cf00030c2c01a30c2d0aa704cf00030c2d01a30c2d0aa604ce00030c2d01a30c2d0aa604cd00030c2d01a30c2e0aa704ce00030c2e01a20c2f0aa704ce00030c2f01a20c2f0aa604cd00030c2f01a20c300aa704cd00030c3001a10c310aa704cd00030c3101a10c310aa704cc00030c3101a10c320aa704cc00030c3201a10c320aa704cc00030c3201a00c330aa704cc00030c3301a00c340aa704cb00030c3401a00c340aa704cb00030c34019f0c350aa704ca00030c35019f0c360aa704ca00030c36019f0c360aa704ca00030c36019f0c370aa704c900030c37019e0c370aa704c900030c37019e0c380aa704c900030c38019e0c380aa704c900030c38019d0c390aa704c900030c39019d0c390aa704c800030c39019d0c3a0aa504c600030c3a019d0c3a0aa704c700030c3a019c0c3b0aa704c700030c3b019c0c3c0aa704c700030c3c019c0c3c0aa704c700030c3c019b⟩

theorem packedK5J1W4670_checked : checkPackedProductPage 5834 5 1 packedK5J1W4670 = true := by
  decide +kernel

private theorem packedK5J1W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4670_checked hwLo hwHi

def packedK5J1W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xc130aa704db00030c1301b00c140aa604da00030c1401b00c150aa704db00030c1501af0c150aa704da00030c1501af0c150aa704da00030c1501af0c160aa804db00030c1601ae0c170aa704d900030c1701ae0c170aa704d900030c1701ae0c180aa604d900030c1801ae0c1a0aa704d800030c1a01ad0c1a0aa604d700030c1a01ad0c1a0aa604d700030c1a01ad0c1a0aa704d800030c1a01ac0c1b0aa704d800030c1b01ac0c1b0aa704d700030c1b01ac0c1c0aa604d600030c1c01ac0c1d0aa704d700030c1d01ab0c1d0aa704d600030c1d01ab0c1d0aa704d600030c1d01ab0c1e0aa704d600030c1e01aa0c1f0aa704d500030c1f01aa0c200aa604d400030c2001aa0c210aa604d400030c2101aa0c210aa704d500030c2101a90c210aa704d400030c2101a90c210aa704d400030c2101a90c220aa704d400030c2201a80c230aa704d400030c2301a80c240aa604d200030c2401a80c240aa604d200030c2401a80c250aa704d300030c2501a70c250aa704d300030c2501a70c260aa604d200030c2601a70c270aa704d200030c2701a60c270aa704d200030c2701a60c270aa704d100030c2701a6⟩

theorem packedK5J1W4706_checked : checkPackedProductPage 5834 5 1 packedK5J1W4706 = true := by
  decide +kernel

private theorem packedK5J1W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4706_checked hwLo hwHi

def packedK5J1W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xbff0aa704e600030bff01ba0bff0aa704e500030bff01ba0bff0aa604e500030bff01ba0c000aa804e600030c0001b90c000aa604e400030c0001b90c010aa604e400030c0101b90c030aa504e200030c0301b90c030aa604e300030c0301b80c040aa604e300030c0401b80c040aa604e300030c0401b80c040aa704e300030c0401b70c040aa704e200030c0401b70c050aa704e200030c0501b70c060aa604e200030c0601b70c060aa704e200030c0601b60c070aa704e200030c0701b60c080aa604e100030c0801b60c080aa804e200030c0801b50c090aa604e000030c0901b50c090aa604e000030c0901b50c0a0aa604e000030c0a01b50c0a0aa704e000030c0a01b40c0c0aa604df00030c0c01b40c0c0aa604df00030c0c01b40c0c0aa704df00030c0c01b30c0d0aa604dd00030c0d01b30c0e0aa604dd00030c0e01b30c0e0aa604dd00030c0e01b30c0e0aa704de00030c0e01b20c0f0aa704dd00030c0f01b20c110aa604db00030c1101b20c120aa704dc00030c1201b10c120aa704dc00030c1201b10c120aa704dc00030c1201b10c130aa704dc00030c1301b00c130aa704dc00030c1301b0⟩

theorem packedK5J1W4742_checked : checkPackedProductPage 5834 5 1 packedK5J1W4742 = true := by
  decide +kernel

private theorem packedK5J1W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4742_checked hwLo hwHi

def packedK5J1W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xbe90aa604f000030be901c50bea0aa704f000030bea01c40beb0aa704f000030beb01c40beb0aa704ef00030beb01c40bec0aa604ee00030bec01c40bec0aa704ef00030bec01c30bed0aa704ee00030bed01c30bed0aa704ee00030bed01c30bee0aa804ef00030bee01c20bef0aa704ee00030bef01c20bef0aa704ed00030bef01c20bf00aa604ec00030bf001c20bf10aa704ed00030bf101c10bf10aa704ec00030bf101c10bf20aa604ec00030bf201c10bf30aa704ec00030bf301c00bf30aa704ec00030bf301c00bf30aa604eb00030bf301c00bf40aa604eb00030bf401c00bf40aa704eb00030bf401bf0bf50aa604ea00030bf501bf0bf60aa604ea00030bf601bf0bf60aa804eb00030bf601be0bf70aa704ea00030bf701be0bf70aa604e900030bf701be0bf80aa604e800030bf801be0bf90aa704e800030bf901bd0bfa0aa704e800030bfa01bd0bfa0aa704e800030bfa01bd0bfa0aa704e800030bfa01bc0bfb0aa704e800030bfb01bc0bfb0aa604e700030bfb01bc0bfc0aa704e700030bfc01bb0bfd0aa704e700030bfd01bb0bfd0aa704e600030bfd01bb0bfe0aa604e500030bfe01bb⟩

theorem packedK5J1W4778_checked : checkPackedProductPage 5834 5 1 packedK5J1W4778 = true := by
  decide +kernel

private theorem packedK5J1W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4778_checked hwLo hwHi

def packedK5J1W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xbd40aa704fb00030bd401cf0bd50aa704fa00030bd501cf0bd60aa604f900030bd601cf0bd70aa704fa00030bd701ce0bd70aa704fa00030bd701ce0bd90aa504f700030bd901ce0bd90aa704f800030bd901cd0bd90aa704f800030bd901cd0bda0aa704f800030bda01cd0bda0aa604f700030bda01cd0bdb0aa704f800030bdb01cc0bdb0aa704f700030bdb01cc0bdc0aa604f700030bdc01cc0bdd0aa604f600030bdd01cb0bdd0aa604f600030bdd01cb0bdd0aa604f600030bdd01cb0be00aa504f300030be001cb0be10aa604f400030be101ca0be10aa604f400030be101ca0be10aa504f300030be101ca0be10aa604f400030be101c90be20aa604f400030be201c90be20aa604f400030be201c90be20aa704f400030be201c80be30aa704f400030be301c80be30aa704f300030be301c80be40aa604f200030be401c80be40aa704f300030be401c70be50aa704f200030be501c70be60aa704f200030be601c70be60aa804f300030be601c60be60aa704f200030be601c60be70aa704f100030be701c60be80aa604f000030be801c60be80aa704f100030be801c50be90aa704f100030be901c5⟩

theorem packedK5J1W4814_checked : checkPackedProductPage 5834 5 1 packedK5J1W4814 = true := by
  decide +kernel

private theorem packedK5J1W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4814_checked hwLo hwHi

def packedK5J1W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xbc00aa6050500030bc001da0bc20aa7050400030bc201d90bc20aa6050400030bc201d90bc20aa6050300030bc201d90bc20aa7050300030bc201d80bc30aa7050300030bc301d80bc40aa7050300030bc401d80bc40aa4050000030bc401d80bc50aa6050100030bc501d70bc60aa6050100030bc601d70bc60aa6050100030bc601d70bc60aa7050200030bc601d60bc70aa7050200030bc701d60bc80aa6050000030bc801d60bc80aa7050100030bc801d50bc80aa7050100030bc801d50bc90aa7050100030bc901d50bca0aa6050000030bca01d50bca0aa7050000030bca01d40bcb0aa7050000030bcb01d40bcc0aa704ff00030bcc01d40bcc0aa704ff00030bcc01d30bcd0aa704fe00030bcd01d30bcd0aa704fe00030bcd01d30bce0aa604fe00030bce01d30bce0aa704fe00030bce01d20bcf0aa704fe00030bcf01d20bcf0aa704fd00030bcf01d20bd00aa704fd00030bd001d10bd10aa704fd00030bd101d10bd10aa704fc00030bd101d10bd20aa604fb00030bd201d10bd20aa704fc00030bd201d00bd30aa704fc00030bd301d00bd40aa604fa00030bd401d00bd40aa704fb00030bd401cf⟩

theorem packedK5J1W4850_checked : checkPackedProductPage 5834 5 1 packedK5J1W4850 = true := by
  decide +kernel

private theorem packedK5J1W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4850_checked hwLo hwHi

def packedK5J1W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xbab0aa7050f00030bab01e40bac0aa6050f00030bac01e40bad0aa7050f00030bad01e30bad0aa6050c00030bad01e30baf0aa5050c00030baf01e30baf0aa5050c00030baf01e30bb00aa7050d00030bb001e20bb00aa6050c00030bb001e20bb00aa6050c00030bb001e20bb10aa7050d00030bb101e10bb10aa7050d00030bb101e10bb20aa6050b00030bb201e10bb20aa7050c00030bb201e00bb30aa7050c00030bb301e00bb30aa7050b00030bb301e00bb40aa6050a00030bb401e00bb40aa7050a00030bb401df0bb50aa6050a00030bb501df0bb60aa6050a00030bb601df0bb60aa7050900030bb601de0bb70aa7050900030bb701de0bb70aa7050900030bb701de0bb80aa7050900030bb801de0bb80aa7050900030bb801dd0bb90aa7050900030bb901dd0bba0aa7050800030bba01dd0bba0aa8050900030bba01dc0bba0aa7050800030bba01dc0bbb0aa7050700030bbb01dc0bbc0aa6050700030bbc01dc0bbd0aa7050700030bbd01db0bbd0aa7050600030bbd01db0bbd0aa6050600030bbd01db0bbe0aa7050600030bbe01da0bbf0aa7050600030bbf01da0bbf0aa6050500030bbf01da⟩

theorem packedK5J1W4886_checked : checkPackedProductPage 5834 5 1 packedK5J1W4886 = true := by
  decide +kernel

private theorem packedK5J1W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4886_checked hwLo hwHi

def packedK5J1W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xba40aa8051400030ba401e70ba40aa7051300030ba401e70ba40aa7051300030ba401e70ba50aa6051200030ba501e70ba60aa6051200030ba601e70ba70aa7051100030ba701e60ba70aa7051100030ba701e60ba80aa6051100030ba801e60ba80aa7051100030ba801e50ba90aa7051100030ba901e50baa0aa6051000030baa01e50baa0aa6051000030baa01e50baa0aa7051000030baa01e4⟩

theorem packedK5J1W4922_checked : checkPackedProductPage 5834 5 1 packedK5J1W4922 = true := by
  decide +kernel

private theorem packedK5J1W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4922_checked hwLo hwHi

theorem product_rows_k5_j1_covered5834 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 1 row = true := by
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
  ⟨4598, 36, 3, 0xc520aa604bb00030c5201910c520aa704bc00030c5201900c530aa704bc00030c5301900c540aa604ba00030c5401900c540aa604ba00030c5401900c540aa704bb00030c54018f0c550aa704bb00030c55018f0c570aa604b900030c57018f0c570aa704ba00030c57018e0c570aa704ba00030c57018e0c570aa704b900030c57018e0c580aa604b900030c58018e0c580aa704b900030c58018d0c590aa704b900030c59018d0c590aa704b800030c59018d0c5a0aa704b800030c5a018c0c5b0aa704b800030c5b018c0c5b0aa604b600030c5b018c0c5c0aa704b700030c5c018b0c5d0aa704b600030c5d018b0c5e0aa604b600030c5e018b0c5e0aa604b600030c5e018b0c5e0aa704b600030c5e018a0c5f0aa604b400030c5f018a0c5f0aa604b400030c5f018a0c600aa704b500030c6001890c600aa704b500030c6001890c610aa704b500030c6101890c620aa604b300030c6201890c630aa704b300030c6301880c630aa704b300030c6301880c640aa604b300030c6401880c640aa704b300030c6401870c650aa604b200030c6501870c650aa604b200030c6501870c660aa504b100030c660187⟩

theorem packedK5J2W4598_checked : checkPackedProductPage 5834 5 2 packedK5J2W4598 = true := by
  decide +kernel

private theorem packedK5J2W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4598_checked hwLo hwHi

def packedK5J2W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xc3d0aa704c700030c3d019b0c3e0aa604c600030c3e019b0c3e0aa604c600030c3e019b0c3f0aa704c600030c3f019a0c3f0aa704c500030c3f019a0c400aa604c400030c40019a0c400aa704c500030c4001990c410aa704c500030c4101990c420aa604c400030c4201990c420aa604c400030c4201990c420aa704c400030c4201980c430aa704c400030c4301980c440aa704c300030c4401980c440aa704c300030c4401970c450aa704c200030c4501970c460aa704c200030c4601970c460aa804c200030c4601960c470aa704c100030c4701960c480aa704c100030c4801960c480aa604c100030c4801960c480aa704c100030c4801950c490aa704c000030c4901950c4b0aa504be00030c4b01950c4c0aa704bf00030c4c01940c4c0aa704bf00030c4c01940c4c0aa604be00030c4c01940c4c0aa604be00030c4c01940c4d0aa704be00030c4d01930c4d0aa704be00030c4d01930c4d0aa704be00030c4d01930c4e0aa704be00030c4e01920c4e0aa704be00030c4e01920c4f0aa704bd00030c4f01920c500aa604bc00030c5001920c510aa704bd00030c5101910c510aa704bd00030c510191⟩

theorem packedK5J2W4634_checked : checkPackedProductPage 5834 5 2 packedK5J2W4634 = true := by
  decide +kernel

private theorem packedK5J2W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4634_checked hwLo hwHi

def packedK5J2W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xc280aa604d100030c2801a60c280aa704d100030c2801a50c290aa604d000030c2901a50c290aa604d000030c2901a50c2a0aa704d000030c2a01a40c2b0aa704cf00030c2b01a40c2b0aa704cf00030c2b01a40c2c0aa704cf00030c2c01a30c2d0aa704cf00030c2d01a30c2d0aa604ce00030c2d01a30c2d0aa604cd00030c2d01a30c2e0aa704ce00030c2e01a20c2f0aa704ce00030c2f01a20c2f0aa604cd00030c2f01a20c300aa704cd00030c3001a10c310aa704cd00030c3101a10c310aa704cc00030c3101a10c320aa704cc00030c3201a10c320aa704cc00030c3201a00c330aa704cc00030c3301a00c340aa704cb00030c3401a00c340aa704cb00030c34019f0c350aa704ca00030c35019f0c360aa704ca00030c36019f0c360aa704ca00030c36019f0c370aa704c900030c37019e0c370aa704c900030c37019e0c380aa704c900030c38019e0c380aa704c900030c38019d0c390aa704c900030c39019d0c390aa704c800030c39019d0c3a0aa504c600030c3a019d0c3a0aa704c700030c3a019c0c3b0aa704c700030c3b019c0c3c0aa704c700030c3c019c0c3c0aa704c700030c3c019b⟩

theorem packedK5J2W4670_checked : checkPackedProductPage 5834 5 2 packedK5J2W4670 = true := by
  decide +kernel

private theorem packedK5J2W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4670_checked hwLo hwHi

def packedK5J2W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xc130aa704db00030c1301b00c140aa604da00030c1401b00c150aa704db00030c1501af0c150aa704da00030c1501af0c150aa704da00030c1501af0c160aa804db00030c1601ae0c170aa704d900030c1701ae0c170aa704d900030c1701ae0c180aa604d900030c1801ae0c1a0aa704d800030c1a01ad0c1a0aa604d700030c1a01ad0c1a0aa604d700030c1a01ad0c1a0aa704d800030c1a01ac0c1b0aa704d800030c1b01ac0c1b0aa704d700030c1b01ac0c1c0aa604d600030c1c01ac0c1d0aa704d700030c1d01ab0c1d0aa704d600030c1d01ab0c1d0aa704d600030c1d01ab0c1e0aa704d600030c1e01aa0c1f0aa704d500030c1f01aa0c200aa604d400030c2001aa0c210aa604d400030c2101aa0c210aa704d500030c2101a90c210aa704d400030c2101a90c210aa704d400030c2101a90c220aa704d400030c2201a80c230aa704d400030c2301a80c240aa604d200030c2401a80c240aa604d200030c2401a80c250aa704d300030c2501a70c250aa704d300030c2501a70c260aa604d200030c2601a70c270aa704d200030c2701a60c270aa704d200030c2701a60c270aa704d100030c2701a6⟩

theorem packedK5J2W4706_checked : checkPackedProductPage 5834 5 2 packedK5J2W4706 = true := by
  decide +kernel

private theorem packedK5J2W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4706_checked hwLo hwHi

def packedK5J2W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xbff0aa704e600030bff01ba0bff0aa704e500030bff01ba0bff0aa604e500030bff01ba0c000aa804e600030c0001b90c000aa604e400030c0001b90c010aa604e400030c0101b90c030aa504e200030c0301b90c030aa604e300030c0301b80c040aa604e300030c0401b80c040aa604e300030c0401b80c040aa704e300030c0401b70c040aa704e200030c0401b70c050aa704e200030c0501b70c060aa604e200030c0601b70c060aa704e200030c0601b60c070aa704e200030c0701b60c080aa604e100030c0801b60c080aa804e200030c0801b50c090aa604e000030c0901b50c090aa604e000030c0901b50c0a0aa604e000030c0a01b50c0a0aa704e000030c0a01b40c0c0aa604df00030c0c01b40c0c0aa604df00030c0c01b40c0c0aa704df00030c0c01b30c0d0aa604dd00030c0d01b30c0e0aa604dd00030c0e01b30c0e0aa604dd00030c0e01b30c0e0aa704de00030c0e01b20c0f0aa704dd00030c0f01b20c110aa604db00030c1101b20c120aa704dc00030c1201b10c120aa704dc00030c1201b10c120aa704dc00030c1201b10c130aa704dc00030c1301b00c130aa704dc00030c1301b0⟩

theorem packedK5J2W4742_checked : checkPackedProductPage 5834 5 2 packedK5J2W4742 = true := by
  decide +kernel

private theorem packedK5J2W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4742_checked hwLo hwHi

def packedK5J2W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xbe90aa604f000030be901c50bea0aa704f000030bea01c40beb0aa704f000030beb01c40beb0aa704ef00030beb01c40bec0aa604ee00030bec01c40bec0aa704ef00030bec01c30bed0aa704ee00030bed01c30bed0aa704ee00030bed01c30bee0aa804ef00030bee01c20bef0aa704ee00030bef01c20bef0aa704ed00030bef01c20bf00aa604ec00030bf001c20bf10aa704ed00030bf101c10bf10aa704ec00030bf101c10bf20aa604ec00030bf201c10bf30aa704ec00030bf301c00bf30aa704ec00030bf301c00bf30aa604eb00030bf301c00bf40aa604eb00030bf401c00bf40aa704eb00030bf401bf0bf50aa604ea00030bf501bf0bf60aa604ea00030bf601bf0bf60aa804eb00030bf601be0bf70aa704ea00030bf701be0bf70aa604e900030bf701be0bf80aa604e800030bf801be0bf90aa704e800030bf901bd0bfa0aa704e800030bfa01bd0bfa0aa704e800030bfa01bd0bfa0aa704e800030bfa01bc0bfb0aa704e800030bfb01bc0bfb0aa604e700030bfb01bc0bfc0aa704e700030bfc01bb0bfd0aa704e700030bfd01bb0bfd0aa704e600030bfd01bb0bfe0aa604e500030bfe01bb⟩

theorem packedK5J2W4778_checked : checkPackedProductPage 5834 5 2 packedK5J2W4778 = true := by
  decide +kernel

private theorem packedK5J2W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4778_checked hwLo hwHi

def packedK5J2W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xbd40aa704fb00030bd401cf0bd50aa704fa00030bd501cf0bd60aa604f900030bd601cf0bd70aa704fa00030bd701ce0bd70aa704fa00030bd701ce0bd90aa504f700030bd901ce0bd90aa704f800030bd901cd0bd90aa704f800030bd901cd0bda0aa704f800030bda01cd0bda0aa604f700030bda01cd0bdb0aa704f800030bdb01cc0bdb0aa704f700030bdb01cc0bdc0aa604f700030bdc01cc0bdd0aa604f600030bdd01cb0bdd0aa604f600030bdd01cb0bdd0aa604f600030bdd01cb0be00aa504f300030be001cb0be10aa604f400030be101ca0be10aa604f400030be101ca0be10aa504f300030be101ca0be10aa604f400030be101c90be20aa604f400030be201c90be20aa604f400030be201c90be20aa704f400030be201c80be30aa704f400030be301c80be30aa704f300030be301c80be40aa604f200030be401c80be40aa704f300030be401c70be50aa704f200030be501c70be60aa704f200030be601c70be60aa804f300030be601c60be60aa704f200030be601c60be70aa704f100030be701c60be80aa604f000030be801c60be80aa704f100030be801c50be90aa704f100030be901c5⟩

theorem packedK5J2W4814_checked : checkPackedProductPage 5834 5 2 packedK5J2W4814 = true := by
  decide +kernel

private theorem packedK5J2W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4814_checked hwLo hwHi

def packedK5J2W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xbc00aa6050500030bc001da0bc20aa7050400030bc201d90bc20aa6050400030bc201d90bc20aa6050300030bc201d90bc20aa7050300030bc201d80bc30aa7050300030bc301d80bc40aa7050300030bc401d80bc40aa4050000030bc401d80bc50aa6050100030bc501d70bc60aa6050100030bc601d70bc60aa6050100030bc601d70bc60aa7050200030bc601d60bc70aa7050200030bc701d60bc80aa6050000030bc801d60bc80aa7050100030bc801d50bc80aa7050100030bc801d50bc90aa7050100030bc901d50bca0aa6050000030bca01d50bca0aa7050000030bca01d40bcb0aa7050000030bcb01d40bcc0aa704ff00030bcc01d40bcc0aa704ff00030bcc01d30bcd0aa704fe00030bcd01d30bcd0aa704fe00030bcd01d30bce0aa604fe00030bce01d30bce0aa704fe00030bce01d20bcf0aa704fe00030bcf01d20bcf0aa704fd00030bcf01d20bd00aa704fd00030bd001d10bd10aa704fd00030bd101d10bd10aa704fc00030bd101d10bd20aa604fb00030bd201d10bd20aa704fc00030bd201d00bd30aa704fc00030bd301d00bd40aa604fa00030bd401d00bd40aa704fb00030bd401cf⟩

theorem packedK5J2W4850_checked : checkPackedProductPage 5834 5 2 packedK5J2W4850 = true := by
  decide +kernel

private theorem packedK5J2W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4850_checked hwLo hwHi

def packedK5J2W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xbab0aa7050f00030bab01e40bac0aa6050f00030bac01e40bad0aa7050f00030bad01e30bad0aa6050c00030bad01e30baf0aa5050c00030baf01e30baf0aa5050c00030baf01e30bb00aa7050d00030bb001e20bb00aa6050c00030bb001e20bb00aa6050c00030bb001e20bb10aa7050d00030bb101e10bb10aa7050d00030bb101e10bb20aa6050b00030bb201e10bb20aa7050c00030bb201e00bb30aa7050c00030bb301e00bb30aa7050b00030bb301e00bb40aa6050a00030bb401e00bb40aa7050a00030bb401df0bb50aa6050a00030bb501df0bb60aa6050a00030bb601df0bb60aa7050900030bb601de0bb70aa7050900030bb701de0bb70aa7050900030bb701de0bb80aa7050900030bb801de0bb80aa7050900030bb801dd0bb90aa7050900030bb901dd0bba0aa7050800030bba01dd0bba0aa8050900030bba01dc0bba0aa7050800030bba01dc0bbb0aa7050700030bbb01dc0bbc0aa6050700030bbc01dc0bbd0aa7050700030bbd01db0bbd0aa7050600030bbd01db0bbd0aa6050600030bbd01db0bbe0aa7050600030bbe01da0bbf0aa7050600030bbf01da0bbf0aa6050500030bbf01da⟩

theorem packedK5J2W4886_checked : checkPackedProductPage 5834 5 2 packedK5J2W4886 = true := by
  decide +kernel

private theorem packedK5J2W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4886_checked hwLo hwHi

def packedK5J2W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xba40aa8051400030ba401e70ba40aa7051300030ba401e70ba40aa7051300030ba401e70ba50aa6051200030ba501e70ba60aa6051200030ba601e70ba70aa7051100030ba701e60ba70aa7051100030ba701e60ba80aa6051100030ba801e60ba80aa7051100030ba801e50ba90aa7051100030ba901e50baa0aa6051000030baa01e50baa0aa6051000030baa01e50baa0aa7051000030baa01e4⟩

theorem packedK5J2W4922_checked : checkPackedProductPage 5834 5 2 packedK5J2W4922 = true := by
  decide +kernel

private theorem packedK5J2W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4922_checked hwLo hwHi

theorem product_rows_k5_j2_covered5834 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 2 row = true := by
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
  ⟨4598, 36, 3, 0xc520aa504ba00030c5201910c520aa604bb00030c5201900c530aa604bb00030c5301900c540aa504b900030c5401900c540aa504b900030c5401900c540aa604ba00030c54018f0c550aa604ba00030c55018f0c570aa404b800030c57018f0c570aa604b900030c57018e0c570aa604b900030c57018e0c570aa504b800030c57018e0c580aa504b800030c58018e0c580aa604b800030c58018d0c590aa604b800030c59018d0c590aa504b700030c59018d0c5a0aa604b700030c5a018c0c5b0aa504b700030c5b018c0c5b0aa404b500030c5b018c0c5c0aa604b600030c5c018b0c5d0aa504b500030c5d018b0c5e0aa504b500030c5e018b0c5e0aa504b500030c5e018b0c5e0aa604b500030c5e018a0c5f0aa404b300030c5f018a0c5f0aa404b300030c5f018a0c600aa604b400030c6001890c600aa604b400030c6001890c610aa604b400030c6101890c620aa404b200030c6201890c630aa504b200030c6301880c630aa504b200030c6301880c640aa404b200030c6401880c640aa504b200030c6401870c650aa404b100030c6501870c650aa404b100030c6501870c660aa404b000030c660187⟩

theorem packedK5J3W4598_checked : checkPackedProductPage 5834 5 3 packedK5J3W4598 = true := by
  decide +kernel

private theorem packedK5J3W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4598_checked hwLo hwHi

def packedK5J3W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xc3d0aa604c600030c3d019b0c3e0aa504c500030c3e019b0c3e0aa504c500030c3e019b0c3f0aa604c500030c3f019a0c3f0aa504c400030c3f019a0c400aa404c300030c40019a0c400aa604c400030c4001990c410aa604c400030c4101990c420aa504c300030c4201990c420aa504c300030c4201990c420aa604c300030c4201980c430aa604c300030c4301980c440aa504c200030c4401980c440aa604c200030c4401970c450aa504c100030c4501970c460aa504c100030c4601970c460aa604c100030c4601960c470aa504c000030c4701960c480aa504c000030c4801960c480aa504c000030c4801960c480aa604c000030c4801950c490aa504bf00030c4901950c4b0aa404bd00030c4b01950c4c0aa504be00030c4c01940c4c0aa504be00030c4c01940c4c0aa404bd00030c4c01940c4c0aa404bd00030c4c01940c4d0aa504bd00030c4d01930c4d0aa504bd00030c4d01930c4d0aa504bd00030c4d01930c4e0aa604bd00030c4e01920c4e0aa604bd00030c4e01920c4f0aa504bc00030c4f01920c500aa404bb00030c5001920c510aa604bc00030c5101910c510aa604bc00030c510191⟩

theorem packedK5J3W4634_checked : checkPackedProductPage 5834 5 3 packedK5J3W4634 = true := by
  decide +kernel

private theorem packedK5J3W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4634_checked hwLo hwHi

def packedK5J3W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xc280aa404d000030c2801a60c280aa504d000030c2801a50c290aa504cf00030c2901a50c290aa504cf00030c2901a50c2a0aa604cf00030c2a01a40c2b0aa504ce00030c2b01a40c2b0aa504ce00030c2b01a40c2c0aa604ce00030c2c01a30c2d0aa604ce00030c2d01a30c2d0aa504cd00030c2d01a30c2d0aa504cc00030c2d01a30c2e0aa504cd00030c2e01a20c2f0aa504cd00030c2f01a20c2f0aa504cc00030c2f01a20c300aa604cc00030c3001a10c310aa604cc00030c3101a10c310aa504cb00030c3101a10c320aa504cb00030c3201a10c320aa604cb00030c3201a00c330aa604cb00030c3301a00c340aa504ca00030c3401a00c340aa604ca00030c34019f0c350aa504c900030c35019f0c360aa504c900030c36019f0c360aa504c900030c36019f0c370aa504c800030c37019e0c370aa504c800030c37019e0c380aa504c800030c38019e0c380aa604c800030c38019d0c390aa604c800030c39019d0c390aa504c700030c39019d0c3a0aa404c500030c3a019d0c3a0aa504c600030c3a019c0c3b0aa504c600030c3b019c0c3c0aa504c600030c3c019c0c3c0aa604c600030c3c019b⟩

theorem packedK5J3W4670_checked : checkPackedProductPage 5834 5 3 packedK5J3W4670 = true := by
  decide +kernel

private theorem packedK5J3W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4670_checked hwLo hwHi

def packedK5J3W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xc130aa504da00030c1301b00c140aa504d900030c1401b00c150aa604da00030c1501af0c150aa504d900030c1501af0c150aa504d900030c1501af0c160aa604da00030c1601ae0c170aa504d800030c1701ae0c170aa504d800030c1701ae0c180aa504d800030c1801ae0c1a0aa504d700030c1a01ad0c1a0aa504d600030c1a01ad0c1a0aa404d600030c1a01ad0c1a0aa604d700030c1a01ac0c1b0aa604d700030c1b01ac0c1b0aa504d600030c1b01ac0c1c0aa404d500030c1c01ac0c1d0aa604d600030c1d01ab0c1d0aa504d500030c1d01ab0c1d0aa504d500030c1d01ab0c1e0aa604d500030c1e01aa0c1f0aa504d400030c1f01aa0c200aa404d300030c2001aa0c210aa404d300030c2101aa0c210aa604d400030c2101a90c210aa504d300030c2101a90c210aa504d300030c2101a90c220aa604d300030c2201a80c230aa604d300030c2301a80c240aa504d100030c2401a80c240aa404d100030c2401a80c250aa604d200030c2501a70c250aa604d200030c2501a70c260aa504d100030c2601a70c270aa604d100030c2701a60c270aa604d100030c2701a60c270aa504d000030c2701a6⟩

theorem packedK5J3W4706_checked : checkPackedProductPage 5834 5 3 packedK5J3W4706 = true := by
  decide +kernel

private theorem packedK5J3W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4706_checked hwLo hwHi

def packedK5J3W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xbff0aa604e500030bff01ba0bff0aa504e400030bff01ba0bff0aa504e400030bff01ba0c000aa604e500030c0001b90c000aa404e300030c0001b90c010aa404e300030c0101b90c030aa404e100030c0301b90c030aa504e200030c0301b80c040aa504e200030c0401b80c040aa504e200030c0401b80c040aa604e200030c0401b70c040aa504e100030c0401b70c050aa504e100030c0501b70c060aa504e100030c0601b70c060aa604e100030c0601b60c070aa504e100030c0701b60c080aa404e000030c0801b60c080aa604e100030c0801b50c090aa504df00030c0901b50c090aa504df00030c0901b50c0a0aa504df00030c0a01b50c0a0aa604df00030c0a01b40c0c0aa504de00030c0c01b40c0c0aa504de00030c0c01b40c0c0aa504de00030c0c01b30c0d0aa404dc00030c0d01b30c0e0aa404dc00030c0e01b30c0e0aa404dc00030c0e01b30c0e0aa604dd00030c0e01b20c0f0aa504dc00030c0f01b20c110aa404da00030c1101b20c120aa504db00030c1201b10c120aa504db00030c1201b10c120aa504db00030c1201b10c130aa604db00030c1301b00c130aa604db00030c1301b0⟩

theorem packedK5J3W4742_checked : checkPackedProductPage 5834 5 3 packedK5J3W4742 = true := by
  decide +kernel

private theorem packedK5J3W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4742_checked hwLo hwHi

def packedK5J3W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xbe90aa504ef00030be901c50bea0aa604ef00030bea01c40beb0aa604ef00030beb01c40beb0aa504ee00030beb01c40bec0aa404ed00030bec01c40bec0aa604ee00030bec01c30bed0aa504ed00030bed01c30bed0aa504ed00030bed01c30bee0aa604ee00030bee01c20bef0aa604ed00030bef01c20bef0aa504ec00030bef01c20bf00aa404eb00030bf001c20bf10aa604ec00030bf101c10bf10aa504eb00030bf101c10bf20aa504eb00030bf201c10bf30aa604eb00030bf301c00bf30aa604eb00030bf301c00bf30aa504ea00030bf301c00bf40aa504ea00030bf401c00bf40aa504ea00030bf401bf0bf50aa504e900030bf501bf0bf60aa504e900030bf601bf0bf60aa604ea00030bf601be0bf70aa604e900030bf701be0bf70aa504e800030bf701be0bf80aa404e700030bf801be0bf90aa504e700030bf901bd0bfa0aa504e700030bfa01bd0bfa0aa504e700030bfa01bd0bfa0aa604e700030bfa01bc0bfb0aa604e700030bfb01bc0bfb0aa504e600030bfb01bc0bfc0aa604e600030bfc01bb0bfd0aa604e600030bfd01bb0bfd0aa504e500030bfd01bb0bfe0aa504e400030bfe01bb⟩

theorem packedK5J3W4778_checked : checkPackedProductPage 5834 5 3 packedK5J3W4778 = true := by
  decide +kernel

private theorem packedK5J3W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4778_checked hwLo hwHi

def packedK5J3W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xbd40aa604fa00030bd401cf0bd50aa504f900030bd501cf0bd60aa404f800030bd601cf0bd70aa604f900030bd701ce0bd70aa604f900030bd701ce0bd90aa404f600030bd901ce0bd90aa504f700030bd901cd0bd90aa504f700030bd901cd0bda0aa504f700030bda01cd0bda0aa404f600030bda01cd0bdb0aa604f700030bdb01cc0bdb0aa504f600030bdb01cc0bdc0aa404f600030bdc01cc0bdd0aa504f500030bdd01cb0bdd0aa504f500030bdd01cb0bdd0aa504f500030bdd01cb0be00aa304f200030be001cb0be10aa504f300030be101ca0be10aa504f300030be101ca0be10aa404f200030be101ca0be10aa504f300030be101c90be20aa504f300030be201c90be20aa504f300030be201c90be20aa604f300030be201c80be30aa604f300030be301c80be30aa504f200030be301c80be40aa504f100030be401c80be40aa604f200030be401c70be50aa504f100030be501c70be60aa504f100030be601c70be60aa604f200030be601c60be60aa604f100030be601c60be70aa504f000030be701c60be80aa404ef00030be801c60be80aa604f000030be801c50be90aa604f000030be901c5⟩

theorem packedK5J3W4814_checked : checkPackedProductPage 5834 5 3 packedK5J3W4814 = true := by
  decide +kernel

private theorem packedK5J3W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4814_checked hwLo hwHi

def packedK5J3W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xbc00aa5050400030bc001da0bc20aa5050300030bc201d90bc20aa5050300030bc201d90bc20aa5050200030bc201d90bc20aa5050200030bc201d80bc30aa5050200030bc301d80bc40aa5050200030bc401d80bc40aa304ff00030bc401d80bc50aa4050000030bc501d70bc60aa4050000030bc601d70bc60aa4050000030bc601d70bc60aa6050100030bc601d60bc70aa6050100030bc701d60bc80aa504ff00030bc801d60bc80aa5050000030bc801d50bc80aa5050000030bc801d50bc90aa5050000030bc901d50bca0aa504ff00030bca01d50bca0aa604ff00030bca01d40bcb0aa604ff00030bcb01d40bcc0aa504fe00030bcc01d40bcc0aa604fe00030bcc01d30bcd0aa504fd00030bcd01d30bcd0aa504fd00030bcd01d30bce0aa504fd00030bce01d30bce0aa604fd00030bce01d20bcf0aa604fd00030bcf01d20bcf0aa504fc00030bcf01d20bd00aa604fc00030bd001d10bd10aa604fc00030bd101d10bd10aa504fb00030bd101d10bd20aa504fa00030bd201d10bd20aa604fb00030bd201d00bd30aa604fb00030bd301d00bd40aa404f900030bd401d00bd40aa604fa00030bd401cf⟩

theorem packedK5J3W4850_checked : checkPackedProductPage 5834 5 3 packedK5J3W4850 = true := by
  decide +kernel

private theorem packedK5J3W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4850_checked hwLo hwHi

def packedK5J3W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xbab0aa5050e00030bab01e40bac0aa5050e00030bac01e40bad0aa6050e00030bad01e30bad0aa4050b00030bad01e30baf0aa4050b00030baf01e30baf0aa4050b00030baf01e30bb00aa5050c00030bb001e20bb00aa5050b00030bb001e20bb00aa4050b00030bb001e20bb10aa6050c00030bb101e10bb10aa6050c00030bb101e10bb20aa4050a00030bb201e10bb20aa6050b00030bb201e00bb30aa6050b00030bb301e00bb30aa5050a00030bb301e00bb40aa4050900030bb401e00bb40aa5050900030bb401df0bb50aa5050900030bb501df0bb60aa5050900030bb601df0bb60aa5050800030bb601de0bb70aa5050800030bb701de0bb70aa5050800030bb701de0bb80aa5050800030bb801de0bb80aa6050800030bb801dd0bb90aa6050800030bb901dd0bba0aa5050700030bba01dd0bba0aa6050800030bba01dc0bba0aa6050700030bba01dc0bbb0aa5050600030bbb01dc0bbc0aa5050600030bbc01dc0bbd0aa6050600030bbd01db0bbd0aa5050500030bbd01db0bbd0aa5050500030bbd01db0bbe0aa6050500030bbe01da0bbf0aa6050500030bbf01da0bbf0aa5050400030bbf01da⟩

theorem packedK5J3W4886_checked : checkPackedProductPage 5834 5 3 packedK5J3W4886 = true := by
  decide +kernel

private theorem packedK5J3W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4886_checked hwLo hwHi

def packedK5J3W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xba40aa6051300030ba401e70ba40aa6051200030ba401e70ba40aa6051200030ba401e70ba50aa5051100030ba501e70ba60aa5051100030ba601e70ba70aa5051000030ba701e60ba70aa5051000030ba701e60ba80aa5051000030ba801e60ba80aa5051000030ba801e50ba90aa5051000030ba901e50baa0aa5050f00030baa01e50baa0aa5050f00030baa01e50baa0aa6050f00030baa01e4⟩

theorem packedK5J3W4922_checked : checkPackedProductPage 5834 5 3 packedK5J3W4922 = true := by
  decide +kernel

private theorem packedK5J3W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4922_checked hwLo hwHi

theorem product_rows_k5_j3_covered5834 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 3 row = true := by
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
  ⟨4598, 36, 3, 0xc520ae804e700030c5201910c520ae904e800030c5201900c530ae904e800030c5301900c540ae804e600030c5401900c540ae804e600030c5401900c540ae904e700030c54018f0c550ae904e700030c55018f0c570ae804e500030c57018f0c570ae904e600030c57018e0c570ae904e600030c57018e0c570ae904e500030c57018e0c580ae804e500030c58018e0c580ae904e500030c58018d0c590ae904e500030c59018d0c590ae804e400030c59018d0c5a0ae904e400030c5a018c0c5b0ae904e400030c5b018c0c5b0ae804e200030c5b018c0c5c0ae904e300030c5c018b0c5d0ae904e200030c5d018b0c5e0ae904e200030c5e018b0c5e0ae804e200030c5e018b0c5e0ae904e200030c5e018a0c5f0ae804e000030c5f018a0c5f0ae804e000030c5f018a0c600ae904e100030c6001890c600ae904e100030c6001890c610ae904e100030c6101890c620ae804df00030c6201890c630ae904df00030c6301880c630ae904df00030c6301880c640ae904df00030c6401880c640ae904df00030c6401870c650ae804de00030c6501870c650ae804de00030c6501870c660ae804dd00030c660187⟩

theorem packedK5J4W4598_checked : checkPackedProductPage 5834 5 4 packedK5J4W4598 = true := by
  decide +kernel

private theorem packedK5J4W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4598_checked hwLo hwHi

def packedK5J4W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xc3d0ae904f300030c3d019b0c3e0ae904f200030c3e019b0c3e0ae904f200030c3e019b0c3f0ae904f200030c3f019a0c3f0ae904f100030c3f019a0c400ae704f000030c40019a0c400ae904f100030c4001990c410ae904f100030c4101990c420ae804f000030c4201990c420ae804f000030c4201990c420ae904f000030c4201980c430ae904f000030c4301980c440ae804ef00030c4401980c440ae804ef00030c4401970c450ae804ee00030c4501970c460ae804ee00030c4601970c460ae904ee00030c4601960c470ae904ed00030c4701960c480ae804ed00030c4801960c480ae804ed00030c4801960c480ae904ed00030c4801950c490ae904ec00030c4901950c4b0ae704ea00030c4b01950c4c0ae904eb00030c4c01940c4c0ae904eb00030c4c01940c4c0ae804ea00030c4c01940c4c0ae804ea00030c4c01940c4d0ae904ea00030c4d01930c4d0ae904ea00030c4d01930c4d0ae904ea00030c4d01930c4e0ae904ea00030c4e01920c4e0ae904ea00030c4e01920c4f0ae804e900030c4f01920c500ae804e800030c5001920c510ae904e900030c5101910c510ae904e900030c510191⟩

theorem packedK5J4W4634_checked : checkPackedProductPage 5834 5 4 packedK5J4W4634 = true := by
  decide +kernel

private theorem packedK5J4W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4634_checked hwLo hwHi

def packedK5J4W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xc280ae804fd00030c2801a60c280ae904fd00030c2801a50c290ae904fc00030c2901a50c290ae904fc00030c2901a50c2a0ae904fc00030c2a01a40c2b0ae904fb00030c2b01a40c2b0ae904fb00030c2b01a40c2c0ae904fb00030c2c01a30c2d0ae904fb00030c2d01a30c2d0ae904fa00030c2d01a30c2d0ae804f900030c2d01a30c2e0ae904fa00030c2e01a20c2f0ae904fa00030c2f01a20c2f0ae804f900030c2f01a20c300ae904f900030c3001a10c310ae904f900030c3101a10c310ae904f800030c3101a10c320ae804f800030c3201a10c320ae904f800030c3201a00c330ae904f800030c3301a00c340ae904f700030c3401a00c340ae904f700030c34019f0c350ae804f600030c35019f0c360ae804f600030c36019f0c360ae804f600030c36019f0c370ae904f500030c37019e0c370ae904f500030c37019e0c380ae804f500030c38019e0c380ae904f500030c38019d0c390ae804f500030c39019d0c390ae804f400030c39019d0c3a0ae704f200030c3a019d0c3a0ae804f300030c3a019c0c3b0ae804f300030c3b019c0c3c0ae804f300030c3c019c0c3c0ae904f300030c3c019b⟩

theorem packedK5J4W4670_checked : checkPackedProductPage 5834 5 4 packedK5J4W4670 = true := by
  decide +kernel

private theorem packedK5J4W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4670_checked hwLo hwHi

def packedK5J4W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xc130ae8050700030c1301b00c140ae8050600030c1401b00c150ae9050700030c1501af0c150ae8050600030c1501af0c150ae8050600030c1501af0c160aea050700030c1601ae0c170ae9050500030c1701ae0c170ae9050500030c1701ae0c180ae9050500030c1801ae0c1a0ae9050400030c1a01ad0c1a0ae8050300030c1a01ad0c1a0ae8050300030c1a01ad0c1a0ae9050400030c1a01ac0c1b0ae9050400030c1b01ac0c1b0ae9050300030c1b01ac0c1c0ae8050200030c1c01ac0c1d0ae9050300030c1d01ab0c1d0ae9050200030c1d01ab0c1d0ae9050200030c1d01ab0c1e0ae9050200030c1e01aa0c1f0ae9050100030c1f01aa0c200ae8050000030c2001aa0c210ae8050000030c2101aa0c210ae9050100030c2101a90c210ae9050000030c2101a90c210ae8050000030c2101a90c220ae9050000030c2201a80c230ae9050000030c2301a80c240ae804fe00030c2401a80c240ae804fe00030c2401a80c250ae904ff00030c2501a70c250ae904ff00030c2501a70c260ae904fe00030c2601a70c270ae904fe00030c2701a60c270ae904fe00030c2701a60c270ae904fd00030c2701a6⟩

theorem packedK5J4W4706_checked : checkPackedProductPage 5834 5 4 packedK5J4W4706 = true := by
  decide +kernel

private theorem packedK5J4W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4706_checked hwLo hwHi

def packedK5J4W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xbff0ae9051200030bff01ba0bff0ae8051100030bff01ba0bff0ae8051100030bff01ba0c000aea051200030c0001b90c000ae9051000030c0001b90c010ae9051000030c0101b90c030ae7050e00030c0301b90c030ae9050f00030c0301b80c040ae9050f00030c0401b80c040ae8050f00030c0401b80c040ae9050f00030c0401b70c040ae8050e00030c0401b70c050ae8050e00030c0501b70c060ae8050e00030c0601b70c060ae9050e00030c0601b60c070ae9050e00030c0701b60c080ae8050d00030c0801b60c080aea050e00030c0801b50c090ae8050c00030c0901b50c090ae8050c00030c0901b50c0a0ae8050c00030c0a01b50c0a0ae9050c00030c0a01b40c0c0ae9050b00030c0c01b40c0c0ae8050b00030c0c01b40c0c0ae9050b00030c0c01b30c0d0ae8050900030c0d01b30c0e0ae8050900030c0e01b30c0e0ae8050900030c0e01b30c0e0ae9050a00030c0e01b20c0f0ae9050900030c0f01b20c110ae7050700030c1101b20c120ae9050800030c1201b10c120ae9050800030c1201b10c120ae9050800030c1201b10c130ae9050800030c1301b00c130ae9050800030c1301b0⟩

theorem packedK5J4W4742_checked : checkPackedProductPage 5834 5 4 packedK5J4W4742 = true := by
  decide +kernel

private theorem packedK5J4W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4742_checked hwLo hwHi

def packedK5J4W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xbe90ae8051c00030be901c50bea0ae9051c00030bea01c40beb0ae9051c00030beb01c40beb0ae9051b00030beb01c40bec0ae8051a00030bec01c40bec0ae9051b00030bec01c30bed0ae9051a00030bed01c30bed0ae8051a00030bed01c30bee0ae9051b00030bee01c20bef0ae9051a00030bef01c20bef0ae9051900030bef01c20bf00ae8051800030bf001c20bf10ae9051900030bf101c10bf10ae8051800030bf101c10bf20ae8051800030bf201c10bf30ae9051800030bf301c00bf30ae9051800030bf301c00bf30ae8051700030bf301c00bf40ae8051700030bf401c00bf40ae9051700030bf401bf0bf50ae9051600030bf501bf0bf60ae9051600030bf601bf0bf60aea051700030bf601be0bf70ae9051600030bf701be0bf70ae9051500030bf701be0bf80ae8051400030bf801be0bf90ae9051400030bf901bd0bfa0ae9051400030bfa01bd0bfa0ae8051400030bfa01bd0bfa0ae9051400030bfa01bc0bfb0ae9051400030bfb01bc0bfb0ae8051300030bfb01bc0bfc0ae9051300030bfc01bb0bfd0ae9051300030bfd01bb0bfd0ae9051200030bfd01bb0bfe0ae8051100030bfe01bb⟩

theorem packedK5J4W4778_checked : checkPackedProductPage 5834 5 4 packedK5J4W4778 = true := by
  decide +kernel

private theorem packedK5J4W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4778_checked hwLo hwHi

def packedK5J4W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xbd40ae9052700030bd401cf0bd50ae9052600030bd501cf0bd60ae8052500030bd601cf0bd70ae9052600030bd701ce0bd70ae9052600030bd701ce0bd90ae7052300030bd901ce0bd90ae9052400030bd901cd0bd90ae9052400030bd901cd0bda0ae9052400030bda01cd0bda0ae8052300030bda01cd0bdb0ae9052400030bdb01cc0bdb0ae9052300030bdb01cc0bdc0ae8052300030bdc01cc0bdd0ae9052200030bdd01cb0bdd0ae9052200030bdd01cb0bdd0ae9052200030bdd01cb0be00ae7051f00030be001cb0be10ae8052000030be101ca0be10ae8052000030be101ca0be10ae7051f00030be101ca0be10ae9052000030be101c90be20ae9052000030be201c90be20ae9052000030be201c90be20aea052000030be201c80be30ae9052000030be301c80be30ae9051f00030be301c80be40ae8051e00030be401c80be40ae9051f00030be401c70be50ae9051e00030be501c70be60ae8051e00030be601c70be60aea051f00030be601c60be60ae9051e00030be601c60be70ae9051d00030be701c60be80ae8051c00030be801c60be80ae9051d00030be801c50be90ae9051d00030be901c5⟩

theorem packedK5J4W4814_checked : checkPackedProductPage 5834 5 4 packedK5J4W4814 = true := by
  decide +kernel

private theorem packedK5J4W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4814_checked hwLo hwHi

def packedK5J4W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xbc00ae9053100030bc001da0bc20ae9053000030bc201d90bc20ae9053000030bc201d90bc20ae8052f00030bc201d90bc20ae9052f00030bc201d80bc30ae9052f00030bc301d80bc40ae9052f00030bc401d80bc40ae7052c00030bc401d80bc50ae8052d00030bc501d70bc60ae8052d00030bc601d70bc60ae8052d00030bc601d70bc60ae9052e00030bc601d60bc70ae9052e00030bc701d60bc80ae8052c00030bc801d60bc80ae9052d00030bc801d50bc80ae9052d00030bc801d50bc90ae9052d00030bc901d50bca0ae8052c00030bca01d50bca0ae9052c00030bca01d40bcb0ae9052c00030bcb01d40bcc0ae8052b00030bcc01d40bcc0ae9052b00030bcc01d30bcd0ae9052a00030bcd01d30bcd0ae8052a00030bcd01d30bce0ae8052a00030bce01d30bce0ae9052a00030bce01d20bcf0ae9052a00030bcf01d20bcf0ae9052900030bcf01d20bd00ae9052900030bd001d10bd10ae9052900030bd101d10bd10ae8052800030bd101d10bd20ae8052700030bd201d10bd20ae9052800030bd201d00bd30ae9052800030bd301d00bd40ae8052600030bd401d00bd40ae9052700030bd401cf⟩

theorem packedK5J4W4850_checked : checkPackedProductPage 5834 5 4 packedK5J4W4850 = true := by
  decide +kernel

private theorem packedK5J4W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4850_checked hwLo hwHi

def packedK5J4W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xbab0ae8053b00030bab01e40bac0ae8053b00030bac01e40bad0ae9053b00030bad01e30bad0ae8053800030bad01e30baf0ae8053800030baf01e30baf0ae8053800030baf01e30bb00ae9053900030bb001e20bb00ae8053800030bb001e20bb00ae7053800030bb001e20bb10ae9053900030bb101e10bb10ae9053900030bb101e10bb20ae8053700030bb201e10bb20ae9053800030bb201e00bb30ae9053800030bb301e00bb30ae9053700030bb301e00bb40ae8053600030bb401e00bb40ae9053600030bb401df0bb50ae9053600030bb501df0bb60ae9053600030bb601df0bb60ae9053500030bb601de0bb70ae9053500030bb701de0bb70ae9053500030bb701de0bb80ae8053500030bb801de0bb80ae9053500030bb801dd0bb90ae9053500030bb901dd0bba0ae8053400030bba01dd0bba0ae9053500030bba01dc0bba0ae9053400030bba01dc0bbb0ae9053300030bbb01dc0bbc0ae9053300030bbc01dc0bbd0ae9053300030bbd01db0bbd0ae9053200030bbd01db0bbd0ae9053200030bbd01db0bbe0ae9053200030bbe01da0bbf0ae9053200030bbf01da0bbf0ae9053100030bbf01da⟩

theorem packedK5J4W4886_checked : checkPackedProductPage 5834 5 4 packedK5J4W4886 = true := by
  decide +kernel

private theorem packedK5J4W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4886_checked hwLo hwHi

def packedK5J4W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xba40aea054000030ba401e70ba40ae9053f00030ba401e70ba40ae9053f00030ba401e70ba50ae8053e00030ba501e70ba60ae8053e00030ba601e70ba70ae9053d00030ba701e60ba70ae8053d00030ba701e60ba80ae8053d00030ba801e60ba80ae9053d00030ba801e50ba90ae9053d00030ba901e50baa0ae9053c00030baa01e50baa0ae8053c00030baa01e50baa0ae9053c00030baa01e4⟩

theorem packedK5J4W4922_checked : checkPackedProductPage 5834 5 4 packedK5J4W4922 = true := by
  decide +kernel

private theorem packedK5J4W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4922_checked hwLo hwHi

theorem product_rows_k5_j4_covered5834 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5834 5 4 row = true := by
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

end OMA.Erdos1052Z11ProductTerminalRows5834
