import Erdos1052Z11PackedProductTerminalPages

namespace OMA.Erdos1052Z11ProductTerminalRows6382

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11PackedProductTerminalPages

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

def packedK1J0W4067 : PackedProductTerminalPage :=
  ⟨4067, 36, 3, 0xfa90cfd04fb00030fa900f70faa0cfc04fa00030faa00f70faa0cfc04f900030faa00f70fab0cfd04f900030fab00f60fab0cfd04f900030fab00f60fac0cfc04f800030fac00f60fac0cfd04f900030fac00f50fae0cfd04f800030fae00f50fae0cfd04f800030fae00f50fae0cfc04f600030fae00f50faf0cfd04f700030faf00f40faf0cfd04f700030faf00f40fb00cfd04f700030fb000f40fb00cfe04f800030fb000f30fb20cfd04f600030fb200f30fb20cfd04f600030fb200f30fb20cfb04f400030fb200f30fb20cfd04f500030fb200f20fb40cfd04f500030fb400f20fb40cfd04f500030fb400f20fb50cfd04f500030fb500f10fb50cfd04f500030fb500f10fb50cfd04f400030fb500f10fb60cfc04f300030fb600f10fb60cfd04f400030fb600f00fb70cfc04f300030fb700f00fb70cfc04f300030fb700f00fb80cfd04f300030fb800ef0fb90cfd04f200030fb900ef0fb90cfd04f200030fb900ef0fba0cfc04f100030fba00ef0fbb0cfd04f200030fbb00ee0fbb0cfd04f200030fbb00ee0fbc0cfc04f100030fbc00ee0fbe0cfd04f000030fbe00ed0fbe0cfd04f000030fbe00ed⟩

theorem packedK1J0W4067_checked : checkPackedProductPage 6382 1 0 packedK1J0W4067 = true := by
  decide +kernel

private theorem packedK1J0W4067_covered {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4103) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4067_checked hwLo hwHi

def packedK1J0W4103 : PackedProductTerminalPage :=
  ⟨4103, 36, 3, 0xf940cfc050500030f9401020f940cfd050400030f9401010f950cfc050400030f9501010f950cfc050300030f9501010f960cfd050400030f9601000f960cfd050400030f9601000f970cfd050300030f9701000f980cfd050300030f9801000f980cfd050300030f9800ff0f990cfd050300030f9900ff0f990cfc050100030f9900ff0f9a0cfd050200030f9a00fe0f9b0cfd050200030f9b00fe0f9c0cfc050000030f9c00fe0f9c0cfc050000030f9c00fe0f9c0cfd050100030f9c00fd0f9e0cfd050000030f9e00fd0f9e0cfc04ff00030f9e00fd0f9e0cfd050000030f9e00fc0f9f0cfd050000030f9f00fc0fa00cfd04ff00030fa000fc0fa00cfc04fe00030fa000fc0fa10cfd04fe00030fa100fb0fa20cfd04fe00030fa200fb0fa20cfc04fe00030fa200fb0fa20cfd04fe00030fa200fa0fa30cfd04fe00030fa300fa0fa30cfd04fd00030fa300fa0fa40cfc04fc00030fa400fa0fa50cfd04fc00030fa500f90fa50cfd04fc00030fa500f90fa60cfc04fb00030fa600f90fa70cfd04fc00030fa700f80fa70cfd04fc00030fa700f80fa80cfc04fa00030fa800f80fa80cfd04fb00030fa800f7⟩

theorem packedK1J0W4103_checked : checkPackedProductPage 6382 1 0 packedK1J0W4103 = true := by
  decide +kernel

private theorem packedK1J0W4103_covered {w : ℕ} (hwLo : 4103 ≤ w) (hwHi : w < 4139) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4103_checked hwLo hwHi

def packedK1J0W4139 : PackedProductTerminalPage :=
  ⟨4139, 36, 3, 0xf7f0cfd050f00030f7f010c0f800cfc050e00030f80010c0f810cfd050f00030f81010b0f810cfd050e00030f81010b0f820cfd050e00030f82010b0f820cfc050e00030f82010b0f820cfd050e00030f82010a0f830cfc050b00030f83010a0f850cfc050b00030f85010a0f850cfd050c00030f8501090f850cfd050c00030f8501090f860cfc050c00030f8601090f860cfb050a00030f8601090f860cfd050b00030f8601080f870cfd050b00030f8701080f870cfc050b00030f8701080f880cfd050b00030f8801070f890cfd050b00030f8901070f890cfc050a00030f8901070f8a0cfc050a00030f8a01070f8a0cfd050a00030f8a01060f8b0cfd050a00030f8b01060f8c0cfd050900030f8c01060f8c0cfd050900030f8c01050f8e0cfd050800030f8e01050f8e0cfd050800030f8e01050f8e0cfb050500030f8e01050f8f0cfc050600030f8f01040f8f0cfc050600030f8f01040f8f0cfc050600030f8f01040f900cfd050700030f9001030f910cfd050600030f9101030f910cfd050600030f9101030f920cfd050600030f9201020f920cfd050600030f9201020f930cfd050600030f930102⟩

theorem packedK1J0W4139_checked : checkPackedProductPage 6382 1 0 packedK1J0W4139 = true := by
  decide +kernel

private theorem packedK1J0W4139_covered {w : ℕ} (hwLo : 4139 ≤ w) (hwHi : w < 4175) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4139_checked hwLo hwHi

def packedK1J0W4175 : PackedProductTerminalPage :=
  ⟨4175, 21, 3, 0xf730cfd051600030f7301120f730cfd051500030f7301120f740cfd051500030f7401120f740cfd051500030f7401110f750cfd051400030f7501110f760cfd051400030f7601110f760cfd051400030f7601100f770cfd051400030f7701100f770cfd051300030f7701100f780cfe051400030f78010f0f780cfd051300030f78010f0f790cfd051200030f79010f0f7a0cfd051200030f7a010f0f7b0cfd051200030f7b010e0f7b0cfc051100030f7b010e0f7c0cfc051000030f7c010e0f7c0cfd051100030f7c010d0f7d0cfd051100030f7d010d0f7d0cfd051100030f7d010d0f7e0cfd051000030f7e010d0f7e0cfd051000030f7e010c⟩

theorem packedK1J0W4175_checked : checkPackedProductPage 6382 1 0 packedK1J0W4175 = true := by
  decide +kernel

private theorem packedK1J0W4175_covered {w : ℕ} (hwLo : 4175 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4175_checked hwLo hwHi

theorem product_rows_k1_j0_covered6382 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 1 0 row = true := by
  by_cases hBefore4103 : w < 4103
  · exact packedK1J0W4067_covered hwLo hBefore4103
  by_cases hBefore4139 : w < 4139
  · exact packedK1J0W4103_covered (Nat.le_of_not_gt hBefore4103) hBefore4139
  by_cases hBefore4175 : w < 4175
  · exact packedK1J0W4139_covered (Nat.le_of_not_gt hBefore4139) hBefore4175
  exact packedK1J0W4175_covered (Nat.le_of_not_gt hBefore4175) hwHi

def packedK2J0W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xf5f0c7904c700030f5f011c0f5f0c7904c700030f5f011c0f600c7904c700030f60011c0f600c7904c700030f60011c0f600c7904c700030f60011b0f610c7904c600030f61011b0f620c7904c600030f62011b0f620c7a04c700030f62011a0f620c7904c600030f62011a0f630c7904c500030f63011a0f640c7904c500030f64011a0f640c7904c500030f6401190f650c7904c400030f6501190f650c7904c400030f6501190f660c7a04c500030f6601180f670c7904c400030f6701180f670c7904c300030f6701180f690c7704c100030f6901180f6a0c7904c200030f6a01170f6a0c7904c200030f6a01170f6a0c7804c200030f6a01170f6a0c7904c200030f6a01160f6b0c7904c200030f6b01160f6c0c7804c000030f6c01160f6c0c7804c000030f6c01160f6c0c7904c000030f6c01150f6d0c7904c000030f6d01150f6e0c7804bf00030f6e01150f6e0c7904c000030f6e01140f6f0c7904bf00030f6f01140f700c7904bf00030f7001140f700c7804be00030f7001140f700c7904bf00030f7001130f710c7904be00030f7101130f720c7904be00030f7201130f720c7904be00030f720112⟩

theorem packedK2J0W4196_checked : checkPackedProductPage 6382 2 0 packedK2J0W4196 = true := by
  decide +kernel

private theorem packedK2J0W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4196_checked hwLo hwHi

def packedK2J0W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xf490c7804d200030f4901270f4a0c7804d200030f4a01270f4a0c7904d200030f4a01260f4c0c7904d100030f4c01260f4c0c7804d100030f4c01260f4c0c7904d100030f4c01250f4d0c7904d100030f4d01250f4d0c7804cf00030f4d01250f4e0c7804cf00030f4e01250f4e0c7904d000030f4e01240f4f0c7904d000030f4f01240f4f0c7904cf00030f4f01240f500c7904cf00030f5001230f510c7904cf00030f5101230f520c7804ce00030f5201230f520c7804ce00030f5201230f520c7904ce00030f5201220f540c7904cd00030f5401220f540c7904cd00030f5401220f540c7904cd00030f5401210f550c7904cd00030f5501210f550c7804cc00030f5501210f560c7804cc00030f5601210f560c7904cc00030f5601200f570c7904cb00030f5701200f580c7904cb00030f5801200f580c7a04cc00030f58011f0f590c7804ca00030f59011f0f590c7804ca00030f59011f0f5a0c7804c900030f5a011f0f5a0c7904ca00030f5a011e0f5b0c7804c900030f5b011e0f5c0c7804c900030f5c011e0f5c0c7904c900030f5c011d0f5d0c7904c900030f5d011d0f5d0c7804c800030f5d011d⟩

theorem packedK2J0W4232_checked : checkPackedProductPage 6382 2 0 packedK2J0W4232 = true := by
  decide +kernel

private theorem packedK2J0W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4232_checked hwLo hwHi

def packedK2J0W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xf340c7904dd00030f3401310f350c7804dc00030f3501310f360c7804dc00030f3601310f360c7904dc00030f3601300f360c7904dc00030f3601300f370c7904db00030f3701300f380c7804da00030f3801300f380c7904db00030f38012f0f390c7904da00030f39012f0f3a0c7804d900030f3a012f0f3a0c7904da00030f3a012e0f3b0c7904d900030f3b012e0f3b0c7904d900030f3b012e0f3c0c7804d900030f3c012e0f3c0c7904d900030f3c012d0f3d0c7904d900030f3d012d0f3e0c7804d700030f3e012d0f3f0c7904d800030f3f012c0f3f0c7904d800030f3f012c0f3f0c7904d700030f3f012c0f400c7804d600030f40012c0f410c7904d700030f41012b0f410c7904d700030f41012b0f420c7904d600030f42012b0f430c7904d600030f43012a0f430c7904d600030f43012a0f430c7804d500030f43012a0f450c7704d300030f45012a0f450c7904d400030f4501290f450c7904d400030f4501290f470c7804d300030f4701290f470c7904d400030f4701280f470c7904d400030f4701280f480c7804d300030f4801280f480c7904d300030f4801270f490c7804d200030f490127⟩

theorem packedK2J0W4268_checked : checkPackedProductPage 6382 2 0 packedK2J0W4268 = true := by
  decide +kernel

private theorem packedK2J0W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4268_checked hwLo hwHi

def packedK2J0W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xf2b0c7904e200030f2b01360f2b0c7904e200030f2b01360f2b0c7804e100030f2b01360f2c0c7904e100030f2c01350f2d0c7904e000030f2d01350f2f0c7704de00030f2f01350f2f0c7904df00030f2f01340f2f0c7904df00030f2f01340f300c7904df00030f3001340f300c7804df00030f3001340f300c7904df00030f3001330f310c7904df00030f3101330f320c7804dd00030f3201330f320c7904de00030f3201320f330c7904de00030f3301320f330c7904dd00030f3301320f340c7804dd00030f340132⟩

theorem packedK2J0W4304_checked : checkPackedProductPage 6382 2 0 packedK2J0W4304 = true := by
  decide +kernel

private theorem packedK2J0W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4304_checked hwLo hwHi

theorem product_rows_k2_j0_covered6382 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 0 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J0W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J0W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J0W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J0W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK2J1W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xf5f0cbc04f400030f5f011c0f5f0cbc04f400030f5f011c0f600cbc04f400030f60011c0f600cbc04f400030f60011c0f600cbd04f400030f60011b0f610cbc04f300030f61011b0f620cbc04f300030f62011b0f620cbd04f400030f62011a0f620cbd04f300030f62011a0f630cbc04f200030f63011a0f640cbc04f200030f64011a0f640cbd04f200030f6401190f650cbc04f100030f6501190f650cbc04f100030f6501190f660cbd04f200030f6601180f670cbd04f100030f6701180f670cbc04f000030f6701180f690cbb04ee00030f6901180f6a0cbc04ef00030f6a01170f6a0cbc04ef00030f6a01170f6a0cbc04ef00030f6a01170f6a0cbd04ef00030f6a01160f6b0cbd04ef00030f6b01160f6c0cbc04ed00030f6c01160f6c0cbb04ed00030f6c01160f6c0cbc04ed00030f6c01150f6d0cbc04ed00030f6d01150f6e0cbc04ec00030f6e01150f6e0cbd04ed00030f6e01140f6f0cbc04ec00030f6f01140f700cbc04ec00030f7001140f700cbb04eb00030f7001140f700cbd04ec00030f7001130f710cbc04eb00030f7101130f720cbc04eb00030f7201130f720cbd04eb00030f720112⟩

theorem packedK2J1W4196_checked : checkPackedProductPage 6382 2 1 packedK2J1W4196 = true := by
  decide +kernel

private theorem packedK2J1W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4196_checked hwLo hwHi

def packedK2J1W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xf490cbc04ff00030f4901270f4a0cbc04ff00030f4a01270f4a0cbd04ff00030f4a01260f4c0cbc04fe00030f4c01260f4c0cbc04fe00030f4c01260f4c0cbd04fe00030f4c01250f4d0cbd04fe00030f4d01250f4d0cbb04fc00030f4d01250f4e0cbb04fc00030f4e01250f4e0cbd04fd00030f4e01240f4f0cbd04fd00030f4f01240f4f0cbc04fc00030f4f01240f500cbd04fc00030f5001230f510cbd04fc00030f5101230f520cbc04fb00030f5201230f520cbc04fb00030f5201230f520cbd04fb00030f5201220f540cbc04fa00030f5401220f540cbc04fa00030f5401220f540cbd04fa00030f5401210f550cbc04fa00030f5501210f550cbc04f900030f5501210f560cbc04f900030f5601210f560cbd04f900030f5601200f570cbc04f800030f5701200f580cbc04f800030f5801200f580cbd04f900030f58011f0f590cbc04f700030f59011f0f590cbc04f700030f59011f0f5a0cbc04f600030f5a011f0f5a0cbd04f700030f5a011e0f5b0cbc04f600030f5b011e0f5c0cbc04f600030f5c011e0f5c0cbc04f600030f5c011d0f5d0cbc04f600030f5d011d0f5d0cbb04f500030f5d011d⟩

theorem packedK2J1W4232_checked : checkPackedProductPage 6382 2 1 packedK2J1W4232 = true := by
  decide +kernel

private theorem packedK2J1W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4232_checked hwLo hwHi

def packedK2J1W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xf340cbd050a00030f3401310f350cbc050900030f3501310f360cbc050900030f3601310f360cbd050900030f3601300f360cbd050900030f3601300f370cbc050800030f3701300f380cbb050700030f3801300f380cbd050800030f38012f0f390cbb050700030f39012f0f3a0cbb050600030f3a012f0f3a0cbc050700030f3a012e0f3b0cbc050600030f3b012e0f3b0cbc050600030f3b012e0f3c0cbc050600030f3c012e0f3c0cbd050600030f3c012d0f3d0cbd050600030f3d012d0f3e0cbc050400030f3e012d0f3f0cbd050500030f3f012c0f3f0cbd050500030f3f012c0f3f0cbc050400030f3f012c0f400cbb050300030f40012c0f410cbd050400030f41012b0f410cbd050400030f41012b0f420cbc050300030f42012b0f430cbd050300030f43012a0f430cbd050300030f43012a0f430cbc050200030f43012a0f450cbb050000030f45012a0f450cbc050100030f4501290f450cbc050100030f4501290f470cbb050000030f4701290f470cbd050100030f4701280f470cbc050100030f4701280f480cbc050000030f4801280f480cbd050000030f4801270f490cbc04ff00030f490127⟩

theorem packedK2J1W4268_checked : checkPackedProductPage 6382 2 1 packedK2J1W4268 = true := by
  decide +kernel

private theorem packedK2J1W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4268_checked hwLo hwHi

def packedK2J1W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xf2b0cbc050f00030f2b01360f2b0cbc050f00030f2b01360f2b0cbc050e00030f2b01360f2c0cbd050e00030f2c01350f2d0cbc050d00030f2d01350f2f0cbb050b00030f2f01350f2f0cbc050c00030f2f01340f2f0cbc050c00030f2f01340f300cbc050c00030f3001340f300cbc050c00030f3001340f300cbd050c00030f3001330f310cbd050c00030f3101330f320cbc050a00030f3201330f320cbd050b00030f3201320f330cbd050b00030f3301320f330cbc050a00030f3301320f340cbc050a00030f340132⟩

theorem packedK2J1W4304_checked : checkPackedProductPage 6382 2 1 packedK2J1W4304 = true := by
  decide +kernel

private theorem packedK2J1W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4304_checked hwLo hwHi

theorem product_rows_k2_j1_covered6382 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 2 1 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J1W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J1W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J1W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J1W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK3J0W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xf160c3804c000030f1601410f160c3a04c100030f1601400f170c3a04c100030f1701400f180c3904c100030f1801400f180c3a04c100030f18013f0f190c3a04c000030f19013f0f190c3904c000030f19013f0f1a0c3904bf00030f1a013f0f1b0c3a04c000030f1b013e0f1b0c3a04bf00030f1b013e0f1c0c3a04bf00030f1c013e0f1c0c3a04bf00030f1c013d0f1d0c3a04bf00030f1d013d0f1d0c3a04be00030f1d013d0f1e0c3904bd00030f1e013d0f1f0c3a04be00030f1f013c0f1f0c3a04be00030f1f013c0f1f0c3a04bd00030f1f013c0f200c3b04be00030f20013b0f210c3a04bc00030f21013b0f210c3904bc00030f21013b0f220c3904bc00030f22013b0f230c3a04bb00030f23013a0f230c3a04bb00030f23013a0f240c3a04bb00030f24013a0f270c3904b900030f2701390f270c3904b900030f2701390f270c3904b900030f2701390f270c3904b900030f2701390f280c3a04b900030f2801380f280c3a04b900030f2801380f280c3904b800030f2801380f290c3a04b900030f2901370f290c3a04b900030f2901370f290c3a04b800030f2901370f2a0c3904b700030f2a0137⟩

theorem packedK3J0W4321_checked : checkPackedProductPage 6382 3 0 packedK3J0W4321 = true := by
  decide +kernel

private theorem packedK3J0W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4321_checked hwLo hwHi

def packedK3J0W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xf010c3a04cc00030f01014b0f010c3a04cc00030f01014b0f030c3a04cc00030f03014a0f030c3904cb00030f03014a0f040c3904cb00030f04014a0f040c3904cb00030f04014a0f040c3a04cb00030f0401490f050c3a04cb00030f0501490f060c3a04ca00030f0601490f060c3a04ca00030f0601480f070c3a04ca00030f0701480f070c3904c900030f0701480f080c3904c800030f0801480f090c3a04c900030f0901470f090c3a04c900030f0901470f090c3904c800030f0901470f0a0c3b04c900030f0a01460f0b0c3a04c700030f0b01460f0c0c3a04c700030f0c01460f0c0c3904c700030f0c01460f0d0c3a04c600030f0d01450f0e0c3a04c600030f0e01450f0e0c3a04c600030f0e01450f0e0c3a04c600030f0e01440f0f0c3a04c600030f0f01440f0f0c3a04c500030f0f01440f100c3a04c500030f1001440f100c3904c200030f1001430f120c3904c200030f1201430f120c3904c200030f1201430f120c3a04c300030f1201420f130c3a04c300030f1301420f130c3a04c300030f1301420f140c3b04c400030f1401410f150c3a04c300030f1501410f150c3a04c300030f150141⟩

theorem packedK3J0W4357_checked : checkPackedProductPage 6382 3 0 packedK3J0W4357 = true := by
  decide +kernel

private theorem packedK3J0W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4357_checked hwLo hwHi

def packedK3J0W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xeec0c3a04d700030eec01550eee0c3a04d600030eee01550eee0c3904d400030eee01550eee0c3904d400030eee01550eee0c3a04d500030eee01540eef0c3a04d500030eef01540eef0c3904d500030eef01540ef00c3a04d500030ef001530ef10c3a04d500030ef101530ef10c3904d400030ef101530ef20c3904d400030ef201530ef30c3a04d400030ef301520ef30c3a04d300030ef301520ef30c3a04d300030ef301520ef40c3a04d300030ef401510ef50c3a04d200030ef501510ef50c3904d200030ef501510ef60c3904d200030ef601510ef60c3a04d200030ef601500ef80c3a04d100030ef801500ef80c3904d000030ef801500ef80c3a04d100030ef8014f0ef90c3a04d100030ef9014f0efa0c3904d000030efa014f0efa0c3904d000030efa014f0efa0c3a04cf00030efa014e0efb0c3904cf00030efb014e0efc0c3904cf00030efc014e0efc0c3b04d000030efc014d0efd0c3a04cf00030efd014d0efd0c3904cd00030efd014d0efe0c3a04ce00030efe014c0efe0c3904cd00030efe014c0eff0c3904cd00030eff014c0f000c3904cd00030f00014c0f000c3a04cd00030f00014b⟩

theorem packedK3J0W4393_checked : checkPackedProductPage 6382 3 0 packedK3J0W4393 = true := by
  decide +kernel

private theorem packedK3J0W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4393_checked hwLo hwHi

def packedK3J0W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xee00c3904dc00030ee0015c0ee00c3a04dd00030ee0015b0ee10c3a04dd00030ee1015b0ee20c3a04dc00030ee2015b0ee20c3a04dc00030ee2015a0ee30c3a04dc00030ee3015a0ee30c3a04db00030ee3015a0ee40c3a04db00030ee401590ee50c3a04db00030ee501590ee50c3a04da00030ee501590ee60c3904da00030ee601590ee60c3a04d900030ee601580ee80c3904d800030ee801580ee80c3904d800030ee801580ee90c3a04d900030ee901570ee90c3a04d900030ee901570ee90c3904d800030ee901570eea0c3904d800030eea01570eea0c3a04d800030eea01560eeb0c3a04d800030eeb01560eeb0c3a04d700030eeb0156⟩

theorem packedK3J0W4429_checked : checkPackedProductPage 6382 3 0 packedK3J0W4429 = true := by
  decide +kernel

private theorem packedK3J0W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4429_checked hwLo hwHi

theorem product_rows_k3_j0_covered6382 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 0 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J0W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J0W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J0W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J0W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J1W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xf160c3704bf00030f1601410f160c3804c000030f1601400f170c3804c000030f1701400f180c3804c000030f1801400f180c3904c000030f18013f0f190c3804bf00030f19013f0f190c3804bf00030f19013f0f1a0c3704be00030f1a013f0f1b0c3904bf00030f1b013e0f1b0c3804be00030f1b013e0f1c0c3804be00030f1c013e0f1c0c3904be00030f1c013d0f1d0c3904be00030f1d013d0f1d0c3804bd00030f1d013d0f1e0c3804bc00030f1e013d0f1f0c3904bd00030f1f013c0f1f0c3904bd00030f1f013c0f1f0c3804bc00030f1f013c0f200c3904bd00030f20013b0f210c3804bb00030f21013b0f210c3804bb00030f21013b0f220c3804bb00030f22013b0f230c3804ba00030f23013a0f230c3804ba00030f23013a0f240c3804ba00030f24013a0f270c3804b800030f2701390f270c3704b800030f2701390f270c3704b800030f2701390f270c3704b800030f2701390f280c3804b800030f2801380f280c3804b800030f2801380f280c3804b700030f2801380f290c3904b800030f2901370f290c3904b800030f2901370f290c3804b700030f2901370f2a0c3704b600030f2a0137⟩

theorem packedK3J1W4321_checked : checkPackedProductPage 6382 3 1 packedK3J1W4321 = true := by
  decide +kernel

private theorem packedK3J1W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4321_checked hwLo hwHi

def packedK3J1W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xf010c3804cb00030f01014b0f010c3804cb00030f01014b0f030c3904cb00030f03014a0f030c3804ca00030f03014a0f040c3804ca00030f04014a0f040c3804ca00030f04014a0f040c3904ca00030f0401490f050c3904ca00030f0501490f060c3804c900030f0601490f060c3804c900030f0601480f070c3804c900030f0701480f070c3804c800030f0701480f080c3804c700030f0801480f090c3804c800030f0901470f090c3804c800030f0901470f090c3804c700030f0901470f0a0c3904c800030f0a01460f0b0c3804c600030f0b01460f0c0c3804c600030f0c01460f0c0c3804c600030f0c01460f0d0c3804c500030f0d01450f0e0c3804c500030f0e01450f0e0c3804c500030f0e01450f0e0c3904c500030f0e01440f0f0c3904c500030f0f01440f0f0c3804c400030f0f01440f100c3804c400030f1001440f100c3704c100030f1001430f120c3704c100030f1201430f120c3704c100030f1201430f120c3804c200030f1201420f130c3804c200030f1301420f130c3804c200030f1301420f140c3a04c300030f1401410f150c3904c200030f1501410f150c3904c200030f150141⟩

theorem packedK3J1W4357_checked : checkPackedProductPage 6382 3 1 packedK3J1W4357 = true := by
  decide +kernel

private theorem packedK3J1W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4357_checked hwLo hwHi

def packedK3J1W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xeec0c3904d600030eec01550eee0c3804d500030eee01550eee0c3704d300030eee01550eee0c3704d300030eee01550eee0c3804d400030eee01540eef0c3804d400030eef01540eef0c3804d400030eef01540ef00c3904d400030ef001530ef10c3904d400030ef101530ef10c3804d300030ef101530ef20c3804d300030ef201530ef30c3904d300030ef301520ef30c3804d200030ef301520ef30c3804d200030ef301520ef40c3904d200030ef401510ef50c3804d100030ef501510ef50c3804d100030ef501510ef60c3804d100030ef601510ef60c3904d100030ef601500ef80c3804d000030ef801500ef80c3704cf00030ef801500ef80c3904d000030ef8014f0ef90c3904d000030ef9014f0efa0c3804cf00030efa014f0efa0c3804cf00030efa014f0efa0c3804ce00030efa014e0efb0c3704ce00030efb014e0efc0c3704ce00030efc014e0efc0c3904cf00030efc014d0efd0c3804ce00030efd014d0efd0c3704cc00030efd014d0efe0c3904cd00030efe014c0efe0c3804cc00030efe014c0eff0c3804cc00030eff014c0f000c3804cc00030f00014c0f000c3904cc00030f00014b⟩

theorem packedK3J1W4393_checked : checkPackedProductPage 6382 3 1 packedK3J1W4393 = true := by
  decide +kernel

private theorem packedK3J1W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4393_checked hwLo hwHi

def packedK3J1W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xee00c3704db00030ee0015c0ee00c3904dc00030ee0015b0ee10c3904dc00030ee1015b0ee20c3804db00030ee2015b0ee20c3904db00030ee2015a0ee30c3904db00030ee3015a0ee30c3804da00030ee3015a0ee40c3904da00030ee401590ee50c3904da00030ee501590ee50c3804d900030ee501590ee60c3804d900030ee601590ee60c3804d800030ee601580ee80c3804d700030ee801580ee80c3804d700030ee801580ee90c3904d800030ee901570ee90c3804d800030ee901570ee90c3804d700030ee901570eea0c3804d700030eea01570eea0c3904d700030eea01560eeb0c3904d700030eeb01560eeb0c3804d600030eeb0156⟩

theorem packedK3J1W4429_checked : checkPackedProductPage 6382 3 1 packedK3J1W4429 = true := by
  decide +kernel

private theorem packedK3J1W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4429_checked hwLo hwHi

theorem product_rows_k3_j1_covered6382 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 1 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J1W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J1W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J1W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J1W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J2W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xf160c7b04ec00030f1601410f160c7b04ed00030f1601400f170c7b04ed00030f1701400f180c7b04ed00030f1801400f180c7c04ed00030f18013f0f190c7c04ec00030f19013f0f190c7b04ec00030f19013f0f1a0c7b04eb00030f1a013f0f1b0c7c04ec00030f1b013e0f1b0c7b04eb00030f1b013e0f1c0c7b04eb00030f1c013e0f1c0c7c04eb00030f1c013d0f1d0c7c04eb00030f1d013d0f1d0c7b04ea00030f1d013d0f1e0c7b04e900030f1e013d0f1f0c7c04ea00030f1f013c0f1f0c7c04ea00030f1f013c0f1f0c7b04e900030f1f013c0f200c7d04ea00030f20013b0f210c7c04e800030f21013b0f210c7c04e800030f21013b0f220c7b04e800030f22013b0f230c7c04e700030f23013a0f230c7c04e700030f23013a0f240c7c04e700030f24013a0f270c7b04e500030f2701390f270c7b04e500030f2701390f270c7b04e500030f2701390f270c7b04e500030f2701390f280c7c04e500030f2801380f280c7c04e500030f2801380f280c7b04e400030f2801380f290c7c04e500030f2901370f290c7c04e500030f2901370f290c7c04e400030f2901370f2a0c7b04e300030f2a0137⟩

theorem packedK3J2W4321_checked : checkPackedProductPage 6382 3 2 packedK3J2W4321 = true := by
  decide +kernel

private theorem packedK3J2W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4321_checked hwLo hwHi

def packedK3J2W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xf010c7c04f800030f01014b0f010c7c04f800030f01014b0f030c7c04f800030f03014a0f030c7c04f700030f03014a0f040c7c04f700030f04014a0f040c7c04f700030f04014a0f040c7c04f700030f0401490f050c7c04f700030f0501490f060c7b04f600030f0601490f060c7c04f600030f0601480f070c7c04f600030f0701480f070c7c04f500030f0701480f080c7b04f400030f0801480f090c7c04f500030f0901470f090c7c04f500030f0901470f090c7b04f400030f0901470f0a0c7d04f500030f0a01460f0b0c7c04f300030f0b01460f0c0c7b04f300030f0c01460f0c0c7b04f300030f0c01460f0d0c7c04f200030f0d01450f0e0c7b04f200030f0e01450f0e0c7b04f200030f0e01450f0e0c7c04f200030f0e01440f0f0c7c04f200030f0f01440f0f0c7b04f100030f0f01440f100c7b04f100030f1001440f100c7b04ee00030f1001430f120c7a04ee00030f1201430f120c7a04ee00030f1201430f120c7b04ef00030f1201420f130c7b04ef00030f1301420f130c7b04ef00030f1301420f140c7d04f000030f1401410f150c7c04ef00030f1501410f150c7c04ef00030f150141⟩

theorem packedK3J2W4357_checked : checkPackedProductPage 6382 3 2 packedK3J2W4357 = true := by
  decide +kernel

private theorem packedK3J2W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4357_checked hwLo hwHi

def packedK3J2W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xeec0c7c050300030eec01550eee0c7c050200030eee01550eee0c7b050000030eee01550eee0c7a050000030eee01550eee0c7c050100030eee01540eef0c7c050100030eef01540eef0c7b050100030eef01540ef00c7c050100030ef001530ef10c7c050100030ef101530ef10c7c050000030ef101530ef20c7c050000030ef201530ef30c7c050000030ef301520ef30c7c04ff00030ef301520ef30c7b04ff00030ef301520ef40c7c04ff00030ef401510ef50c7c04fe00030ef501510ef50c7b04fe00030ef501510ef60c7b04fe00030ef601510ef60c7c04fe00030ef601500ef80c7c04fd00030ef801500ef80c7b04fc00030ef801500ef80c7c04fd00030ef8014f0ef90c7c04fd00030ef9014f0efa0c7c04fc00030efa014f0efa0c7b04fc00030efa014f0efa0c7c04fb00030efa014e0efb0c7c04fb00030efb014e0efc0c7b04fb00030efc014e0efc0c7d04fc00030efc014d0efd0c7c04fb00030efd014d0efd0c7a04f900030efd014d0efe0c7c04fa00030efe014c0efe0c7b04f900030efe014c0eff0c7b04f900030eff014c0f000c7b04f900030f00014c0f000c7c04f900030f00014b⟩

theorem packedK3J2W4393_checked : checkPackedProductPage 6382 3 2 packedK3J2W4393 = true := by
  decide +kernel

private theorem packedK3J2W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4393_checked hwLo hwHi

def packedK3J2W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xee00c7b050800030ee0015c0ee00c7c050900030ee0015b0ee10c7c050900030ee1015b0ee20c7b050800030ee2015b0ee20c7c050800030ee2015a0ee30c7c050800030ee3015a0ee30c7c050700030ee3015a0ee40c7c050700030ee401590ee50c7c050700030ee501590ee50c7b050600030ee501590ee60c7b050600030ee601590ee60c7c050500030ee601580ee80c7b050400030ee801580ee80c7b050400030ee801580ee90c7c050500030ee901570ee90c7c050500030ee901570ee90c7c050400030ee901570eea0c7b050400030eea01570eea0c7c050400030eea01560eeb0c7c050400030eeb01560eeb0c7b050300030eeb0156⟩

theorem packedK3J2W4429_checked : checkPackedProductPage 6382 3 2 packedK3J2W4429 = true := by
  decide +kernel

private theorem packedK3J2W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4429_checked hwLo hwHi

theorem product_rows_k3_j2_covered6382 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 3 2 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J2W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J2W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J2W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J2W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK4J0W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xecb0bf904bc00030ecb01660ecd0bf804bb00030ecd01660ecd0bfa04bc00030ecd01650ecd0bf904bc00030ecd01650ecd0bf904bb00030ecd01650ece0bfa04bb00030ece01640ecf0bf904ba00030ecf01640ecf0bf904ba00030ecf01640ed00bf904ba00030ed001640ed10bfa04ba00030ed101630ed10bf904b900030ed101630ed10bf904b900030ed101630ed20bfa04b900030ed201620ed20bfa04b900030ed201620ed30bf904b700030ed301620ed40bf904b700030ed401620ed50bfa04b800030ed501610ed50bfa04b800030ed501610ed60bf904b700030ed601610ed60bfa04b700030ed601600ed70bf904b600030ed701600ed80bf904b600030ed801600ed80bf904b500030ed801600ed80bfa04b600030ed8015f0ed90bfa04b600030ed9015f0eda0bf904b400030eda015f0eda0bfa04b500030eda015e0edb0bfa04b500030edb015e0edc0bf804b400030edc015e0edc0bf804b300030edc015e0edd0bf904b400030edd015d0edd0bf904b200030edd015d0ede0bf904b200030ede015d0ede0bf904b200030ede015c0edf0bf904b200030edf015c0ee00bf904b200030ee0015c⟩

theorem packedK4J0W4450_checked : checkPackedProductPage 6382 4 0 packedK4J0W4450 = true := by
  decide +kernel

private theorem packedK4J0W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4450_checked hwLo hwHi

def packedK4J0W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xeb70bfa04c700030eb701700eb80bf904c600030eb801700eb80bf904c600030eb801700eb80bfa04c600030eb8016f0eb90bf904c500030eb9016f0eb90bf904c500030eb9016f0eba0bf904c500030eba016f0ebb0bfa04c500030ebb016e0ebb0bfa04c500030ebb016e0ebc0bf904c400030ebc016e0ebd0bfa04c400030ebd016d0ebd0bfa04c400030ebd016d0ebe0bf904c300030ebe016d0ebe0bf904c200030ebe016d0ebe0bfa04c300030ebe016c0ebf0bf904c200030ebf016c0ec00bf904c200030ec0016c0ec10bf904c100030ec1016b0ec10bf904c100030ec1016b0ec10bf904c100030ec1016b0ec20bf804c000030ec2016b0ec30bf904c000030ec3016a0ec30bf904c000030ec3016a0ec50bf804bf00030ec5016a0ec60bf904bf00030ec601690ec60bf904bf00030ec601690ec60bf904bf00030ec601690ec60bf804bd00030ec601690ec70bf904be00030ec701680ec70bf904be00030ec701680ec80bf904be00030ec801680ec80bfa04be00030ec801670ec90bfa04be00030ec901670ec90bf904bd00030ec901670eca0bfa04be00030eca01660eca0bfa04bd00030eca0166⟩

theorem packedK4J0W4486_checked : checkPackedProductPage 6382 4 0 packedK4J0W4486 = true := by
  decide +kernel

private theorem packedK4J0W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4486_checked hwLo hwHi

def packedK4J0W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xea10bf904d100030ea1017b0ea20bfa04d100030ea2017a0ea30bfa04d100030ea3017a0ea30bf904d000030ea3017a0ea40bf804cf00030ea4017a0ea40bfa04d000030ea401790ea50bf904cf00030ea501790ea50bf904cf00030ea501790ea60bfa04cf00030ea601780ea70bf904ce00030ea701780ea80bf904ce00030ea801780ea80bf904ce00030ea801780ea80bfa04ce00030ea801770ea90bf904cd00030ea901770ea90bf904cd00030ea901770eaa0bfa04cd00030eaa01760eab0bfa04cd00030eab01760eac0bf904cc00030eac01760eac0bf804cb00030eac01760ead0bfa04cc00030ead01750ead0bf904cb00030ead01750ead0bf904cb00030ead01750eae0bfa04cb00030eae01740eaf0bf904ca00030eaf01740eaf0bf904ca00030eaf01740eb00bf904ca00030eb001740eb20bf804c800030eb201730eb20bf804c800030eb201730eb20bf804c800030eb201730eb20bfa04c900030eb201720eb30bfa04c900030eb301720eb30bf804c700030eb301720eb40bfa04c800030eb401710eb50bfa04c800030eb501710eb70bf904c600030eb701710eb70bf804c600030eb70171⟩

theorem packedK4J0W4522_checked : checkPackedProductPage 6382 4 0 packedK4J0W4522 = true := by
  decide +kernel

private theorem packedK4J0W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4522_checked hwLo hwHi

def packedK4J0W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xe8d0bf904dc00030e8d01850e8d0bf904db00030e8d01850e8e0bf804d900030e8e01850e8e0bf904da00030e8e01840e8f0bf904da00030e8f01840e900bf704d700030e9001840e900bf904d800030e9001830e900bf904d800030e9001830e910bf904d800030e9101830e920bf804d800030e9201830e920bfa04d900030e9201820e930bf904d900030e9301820e940bf804d700030e9401820e940bfa04d800030e9401810e950bf904d800030e9501810e950bf904d700030e9501810e960bf904d700030e9601810e960bf904d700030e9601800e970bf904d700030e9701800e970bf804d500030e9701800e980bfa04d600030e98017f0e990bf904d500030e99017f0e990bf904d500030e99017f0e9a0bfa04d600030e9a017e0e9c0bf904d400030e9c017e0e9c0bf904d400030e9c017e0e9c0bf804d300030e9c017e0e9c0bfa04d400030e9c017d0e9d0bfa04d400030e9d017d0e9d0bf904d300030e9d017d0e9e0bfa04d300030e9e017c0e9f0bfa04d300030e9f017c0e9f0bfa04d300030e9f017c0ea00bf904d200030ea0017c0ea00bfa04d200030ea0017b0ea10bf904d100030ea1017b⟩

theorem packedK4J0W4558_checked : checkPackedProductPage 6382 4 0 packedK4J0W4558 = true := by
  decide +kernel

private theorem packedK4J0W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4558_checked hwLo hwHi

def packedK4J0W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xe8a0bfa04dd00030e8a01860e8b0bf904dc00030e8b01860e8b0bf904dc00030e8b01860e8c0bfa04dc00030e8c0185⟩

theorem packedK4J0W4594_checked : checkPackedProductPage 6382 4 0 packedK4J0W4594 = true := by
  decide +kernel

private theorem packedK4J0W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4594_checked hwLo hwHi

theorem product_rows_k4_j0_covered6382 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 0 row = true := by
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
  ⟨4450, 36, 3, 0xecb0bf904bc00030ecb01660ecd0bf804bb00030ecd01660ecd0bfa04bc00030ecd01650ecd0bf904bc00030ecd01650ecd0bf904bb00030ecd01650ece0bfa04bb00030ece01640ecf0bf904ba00030ecf01640ecf0bf904ba00030ecf01640ed00bf904ba00030ed001640ed10bfa04ba00030ed101630ed10bf904b900030ed101630ed10bf904b900030ed101630ed20bfa04b900030ed201620ed20bfa04b900030ed201620ed30bf904b700030ed301620ed40bf904b700030ed401620ed50bfa04b800030ed501610ed50bfa04b800030ed501610ed60bf904b700030ed601610ed60bfa04b700030ed601600ed70bf904b600030ed701600ed80bf904b600030ed801600ed80bf904b500030ed801600ed80bfa04b600030ed8015f0ed90bfa04b600030ed9015f0eda0bf904b400030eda015f0eda0bfa04b500030eda015e0edb0bfa04b500030edb015e0edc0bf804b400030edc015e0edc0bf804b300030edc015e0edd0bf904b400030edd015d0edd0bf904b200030edd015d0ede0bf904b200030ede015d0ede0bf904b200030ede015c0edf0bf904b200030edf015c0ee00bf904b200030ee0015c⟩

theorem packedK4J1W4450_checked : checkPackedProductPage 6382 4 1 packedK4J1W4450 = true := by
  decide +kernel

private theorem packedK4J1W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4450_checked hwLo hwHi

def packedK4J1W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xeb70bfa04c700030eb701700eb80bf904c600030eb801700eb80bf904c600030eb801700eb80bfa04c600030eb8016f0eb90bf904c500030eb9016f0eb90bf904c500030eb9016f0eba0bf904c500030eba016f0ebb0bfa04c500030ebb016e0ebb0bfa04c500030ebb016e0ebc0bf904c400030ebc016e0ebd0bfa04c400030ebd016d0ebd0bfa04c400030ebd016d0ebe0bf904c300030ebe016d0ebe0bf904c200030ebe016d0ebe0bfa04c300030ebe016c0ebf0bf904c200030ebf016c0ec00bf904c200030ec0016c0ec10bf904c100030ec1016b0ec10bf904c100030ec1016b0ec10bf904c100030ec1016b0ec20bf804c000030ec2016b0ec30bf904c000030ec3016a0ec30bf904c000030ec3016a0ec50bf804bf00030ec5016a0ec60bf904bf00030ec601690ec60bf904bf00030ec601690ec60bf904bf00030ec601690ec60bf804bd00030ec601690ec70bf904be00030ec701680ec70bf904be00030ec701680ec80bf904be00030ec801680ec80bfa04be00030ec801670ec90bfa04be00030ec901670ec90bf904bd00030ec901670eca0bfa04be00030eca01660eca0bfa04bd00030eca0166⟩

theorem packedK4J1W4486_checked : checkPackedProductPage 6382 4 1 packedK4J1W4486 = true := by
  decide +kernel

private theorem packedK4J1W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4486_checked hwLo hwHi

def packedK4J1W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xea10bf904d100030ea1017b0ea20bfa04d100030ea2017a0ea30bfa04d100030ea3017a0ea30bf904d000030ea3017a0ea40bf804cf00030ea4017a0ea40bfa04d000030ea401790ea50bf904cf00030ea501790ea50bf904cf00030ea501790ea60bfa04cf00030ea601780ea70bf904ce00030ea701780ea80bf904ce00030ea801780ea80bf904ce00030ea801780ea80bfa04ce00030ea801770ea90bf904cd00030ea901770ea90bf904cd00030ea901770eaa0bfa04cd00030eaa01760eab0bfa04cd00030eab01760eac0bf904cc00030eac01760eac0bf804cb00030eac01760ead0bfa04cc00030ead01750ead0bf904cb00030ead01750ead0bf904cb00030ead01750eae0bfa04cb00030eae01740eaf0bf904ca00030eaf01740eaf0bf904ca00030eaf01740eb00bf904ca00030eb001740eb20bf804c800030eb201730eb20bf804c800030eb201730eb20bf804c800030eb201730eb20bfa04c900030eb201720eb30bfa04c900030eb301720eb30bf804c700030eb301720eb40bfa04c800030eb401710eb50bfa04c800030eb501710eb70bf904c600030eb701710eb70bf804c600030eb70171⟩

theorem packedK4J1W4522_checked : checkPackedProductPage 6382 4 1 packedK4J1W4522 = true := by
  decide +kernel

private theorem packedK4J1W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4522_checked hwLo hwHi

def packedK4J1W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xe8d0bf904dc00030e8d01850e8d0bf904db00030e8d01850e8e0bf804d900030e8e01850e8e0bf904da00030e8e01840e8f0bf904da00030e8f01840e900bf704d700030e9001840e900bf904d800030e9001830e900bf904d800030e9001830e910bf904d800030e9101830e920bf804d800030e9201830e920bfa04d900030e9201820e930bf904d900030e9301820e940bf804d700030e9401820e940bfa04d800030e9401810e950bf904d800030e9501810e950bf904d700030e9501810e960bf904d700030e9601810e960bf904d700030e9601800e970bf904d700030e9701800e970bf804d500030e9701800e980bfa04d600030e98017f0e990bf904d500030e99017f0e990bf904d500030e99017f0e9a0bfa04d600030e9a017e0e9c0bf904d400030e9c017e0e9c0bf904d400030e9c017e0e9c0bf804d300030e9c017e0e9c0bfa04d400030e9c017d0e9d0bfa04d400030e9d017d0e9d0bf904d300030e9d017d0e9e0bfa04d300030e9e017c0e9f0bfa04d300030e9f017c0e9f0bfa04d300030e9f017c0ea00bf904d200030ea0017c0ea00bfa04d200030ea0017b0ea10bf904d100030ea1017b⟩

theorem packedK4J1W4558_checked : checkPackedProductPage 6382 4 1 packedK4J1W4558 = true := by
  decide +kernel

private theorem packedK4J1W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4558_checked hwLo hwHi

def packedK4J1W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xe8a0bfa04dd00030e8a01860e8b0bf904dc00030e8b01860e8b0bf904dc00030e8b01860e8c0bfa04dc00030e8c0185⟩

theorem packedK4J1W4594_checked : checkPackedProductPage 6382 4 1 packedK4J1W4594 = true := by
  decide +kernel

private theorem packedK4J1W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4594_checked hwLo hwHi

theorem product_rows_k4_j1_covered6382 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 1 row = true := by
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
  ⟨4450, 36, 3, 0xecb0bf704bb00030ecb01660ecd0bf704ba00030ecd01660ecd0bf804bb00030ecd01650ecd0bf804bb00030ecd01650ecd0bf804ba00030ecd01650ece0bf804ba00030ece01640ecf0bf804b900030ecf01640ecf0bf704b900030ecf01640ed00bf704b900030ed001640ed10bf804b900030ed101630ed10bf804b800030ed101630ed10bf804b800030ed101630ed20bf804b800030ed201620ed20bf804b800030ed201620ed30bf704b600030ed301620ed40bf704b600030ed401620ed50bf804b700030ed501610ed50bf804b700030ed501610ed60bf704b600030ed601610ed60bf804b600030ed601600ed70bf804b500030ed701600ed80bf804b500030ed801600ed80bf704b400030ed801600ed80bf804b500030ed8015f0ed90bf804b500030ed9015f0eda0bf704b300030eda015f0eda0bf804b400030eda015e0edb0bf804b400030edb015e0edc0bf704b300030edc015e0edc0bf704b200030edc015e0edd0bf804b300030edd015d0edd0bf704b100030edd015d0ede0bf704b100030ede015d0ede0bf804b100030ede015c0edf0bf804b100030edf015c0ee00bf804b100030ee0015c⟩

theorem packedK4J2W4450_checked : checkPackedProductPage 6382 4 2 packedK4J2W4450 = true := by
  decide +kernel

private theorem packedK4J2W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4450_checked hwLo hwHi

def packedK4J2W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xeb70bf804c600030eb701700eb80bf804c500030eb801700eb80bf804c500030eb801700eb80bf804c500030eb8016f0eb90bf804c400030eb9016f0eb90bf704c400030eb9016f0eba0bf704c400030eba016f0ebb0bf804c400030ebb016e0ebb0bf804c400030ebb016e0ebc0bf804c300030ebc016e0ebd0bf804c300030ebd016d0ebd0bf804c300030ebd016d0ebe0bf804c200030ebe016d0ebe0bf704c100030ebe016d0ebe0bf804c200030ebe016c0ebf0bf704c100030ebf016c0ec00bf704c100030ec0016c0ec10bf704c000030ec1016b0ec10bf704c000030ec1016b0ec10bf704c000030ec1016b0ec20bf604bf00030ec2016b0ec30bf704bf00030ec3016a0ec30bf704bf00030ec3016a0ec50bf704be00030ec5016a0ec60bf804be00030ec601690ec60bf804be00030ec601690ec60bf804be00030ec601690ec60bf704bc00030ec601690ec70bf804bd00030ec701680ec70bf804bd00030ec701680ec80bf804bd00030ec801680ec80bf804bd00030ec801670ec90bf804bd00030ec901670ec90bf704bc00030ec901670eca0bf904bd00030eca01660eca0bf804bc00030eca0166⟩

theorem packedK4J2W4486_checked : checkPackedProductPage 6382 4 2 packedK4J2W4486 = true := by
  decide +kernel

private theorem packedK4J2W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4486_checked hwLo hwHi

def packedK4J2W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xea10bf704d000030ea1017b0ea20bf804d000030ea2017a0ea30bf804d000030ea3017a0ea30bf704cf00030ea3017a0ea40bf704ce00030ea4017a0ea40bf804cf00030ea401790ea50bf704ce00030ea501790ea50bf704ce00030ea501790ea60bf804ce00030ea601780ea70bf804cd00030ea701780ea80bf804cd00030ea801780ea80bf804cd00030ea801780ea80bf804cd00030ea801770ea90bf804cc00030ea901770ea90bf704cc00030ea901770eaa0bf804cc00030eaa01760eab0bf804cc00030eab01760eac0bf804cb00030eac01760eac0bf704ca00030eac01760ead0bf804cb00030ead01750ead0bf804ca00030ead01750ead0bf704ca00030ead01750eae0bf804ca00030eae01740eaf0bf704c900030eaf01740eaf0bf704c900030eaf01740eb00bf704c900030eb001740eb20bf704c700030eb201730eb20bf704c700030eb201730eb20bf704c700030eb201730eb20bf804c800030eb201720eb30bf804c800030eb301720eb30bf704c600030eb301720eb40bf804c700030eb401710eb50bf804c700030eb501710eb70bf704c500030eb701710eb70bf704c500030eb70171⟩

theorem packedK4J2W4522_checked : checkPackedProductPage 6382 4 2 packedK4J2W4522 = true := by
  decide +kernel

private theorem packedK4J2W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4522_checked hwLo hwHi

def packedK4J2W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xe8d0bf804db00030e8d01850e8d0bf704da00030e8d01850e8e0bf604d800030e8e01850e8e0bf804d900030e8e01840e8f0bf804d900030e8f01840e900bf604d600030e9001840e900bf704d700030e9001830e900bf704d700030e9001830e910bf704d700030e9101830e920bf704d700030e9201830e920bf804d800030e9201820e930bf804d800030e9301820e940bf704d600030e9401820e940bf804d700030e9401810e950bf804d700030e9501810e950bf804d600030e9501810e960bf704d600030e9601810e960bf804d600030e9601800e970bf804d600030e9701800e970bf704d400030e9701800e980bf804d500030e98017f0e990bf804d400030e99017f0e990bf804d400030e99017f0e9a0bf804d500030e9a017e0e9c0bf804d300030e9c017e0e9c0bf804d300030e9c017e0e9c0bf704d200030e9c017e0e9c0bf804d300030e9c017d0e9d0bf804d300030e9d017d0e9d0bf804d200030e9d017d0e9e0bf804d200030e9e017c0e9f0bf804d200030e9f017c0e9f0bf804d200030e9f017c0ea00bf804d100030ea0017c0ea00bf804d100030ea0017b0ea10bf704d000030ea1017b⟩

theorem packedK4J2W4558_checked : checkPackedProductPage 6382 4 2 packedK4J2W4558 = true := by
  decide +kernel

private theorem packedK4J2W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4558_checked hwLo hwHi

def packedK4J2W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xe8a0bf804dc00030e8a01860e8b0bf704db00030e8b01860e8b0bf704db00030e8b01860e8c0bf804db00030e8c0185⟩

theorem packedK4J2W4594_checked : checkPackedProductPage 6382 4 2 packedK4J2W4594 = true := by
  decide +kernel

private theorem packedK4J2W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4594_checked hwLo hwHi

theorem product_rows_k4_j2_covered6382 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 2 row = true := by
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
  ⟨4450, 36, 3, 0xecb0c3b04e800030ecb01660ecd0c3a04e700030ecd01660ecd0c3c04e800030ecd01650ecd0c3c04e800030ecd01650ecd0c3b04e700030ecd01650ece0c3c04e700030ece01640ecf0c3b04e600030ecf01640ecf0c3a04e600030ecf01640ed00c3a04e600030ed001640ed10c3b04e600030ed101630ed10c3b04e500030ed101630ed10c3b04e500030ed101630ed20c3c04e500030ed201620ed20c3c04e500030ed201620ed30c3a04e300030ed301620ed40c3a04e300030ed401620ed50c3c04e400030ed501610ed50c3c04e400030ed501610ed60c3b04e300030ed601610ed60c3c04e300030ed601600ed70c3b04e200030ed701600ed80c3b04e200030ed801600ed80c3a04e100030ed801600ed80c3c04e200030ed8015f0ed90c3b04e200030ed9015f0eda0c3b04e000030eda015f0eda0c3c04e100030eda015e0edb0c3b04e100030edb015e0edc0c3a04e000030edc015e0edc0c3a04df00030edc015e0edd0c3b04e000030edd015d0edd0c3b04de00030edd015d0ede0c3b04de00030ede015d0ede0c3b04de00030ede015c0edf0c3b04de00030edf015c0ee00c3b04de00030ee0015c⟩

theorem packedK4J3W4450_checked : checkPackedProductPage 6382 4 3 packedK4J3W4450 = true := by
  decide +kernel

private theorem packedK4J3W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4450_checked hwLo hwHi

def packedK4J3W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xeb70c3c04f300030eb701700eb80c3b04f200030eb801700eb80c3b04f200030eb801700eb80c3c04f200030eb8016f0eb90c3b04f100030eb9016f0eb90c3b04f100030eb9016f0eba0c3b04f100030eba016f0ebb0c3b04f100030ebb016e0ebb0c3b04f100030ebb016e0ebc0c3b04f000030ebc016e0ebd0c3c04f000030ebd016d0ebd0c3c04f000030ebd016d0ebe0c3b04ef00030ebe016d0ebe0c3a04ee00030ebe016d0ebe0c3c04ef00030ebe016c0ebf0c3b04ee00030ebf016c0ec00c3b04ee00030ec0016c0ec10c3b04ed00030ec1016b0ec10c3b04ed00030ec1016b0ec10c3b04ed00030ec1016b0ec20c3a04ec00030ec2016b0ec30c3b04ec00030ec3016a0ec30c3b04ec00030ec3016a0ec50c3a04eb00030ec5016a0ec60c3b04eb00030ec601690ec60c3b04eb00030ec601690ec60c3b04eb00030ec601690ec60c3904e900030ec601690ec70c3b04ea00030ec701680ec70c3b04ea00030ec701680ec80c3b04ea00030ec801680ec80c3c04ea00030ec801670ec90c3c04ea00030ec901670ec90c3b04e900030ec901670eca0c3c04ea00030eca01660eca0c3b04e900030eca0166⟩

theorem packedK4J3W4486_checked : checkPackedProductPage 6382 4 3 packedK4J3W4486 = true := by
  decide +kernel

private theorem packedK4J3W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4486_checked hwLo hwHi

def packedK4J3W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xea10c3b04fd00030ea1017b0ea20c3c04fd00030ea2017a0ea30c3c04fd00030ea3017a0ea30c3b04fc00030ea3017a0ea40c3a04fb00030ea4017a0ea40c3c04fc00030ea401790ea50c3b04fb00030ea501790ea50c3b04fb00030ea501790ea60c3c04fb00030ea601780ea70c3b04fa00030ea701780ea80c3b04fa00030ea801780ea80c3b04fa00030ea801780ea80c3b04fa00030ea801770ea90c3b04f900030ea901770ea90c3b04f900030ea901770eaa0c3c04f900030eaa01760eab0c3b04f900030eab01760eac0c3b04f800030eac01760eac0c3a04f700030eac01760ead0c3c04f800030ead01750ead0c3b04f700030ead01750ead0c3b04f700030ead01750eae0c3c04f700030eae01740eaf0c3b04f600030eaf01740eaf0c3b04f600030eaf01740eb00c3b04f600030eb001740eb20c3a04f400030eb201730eb20c3a04f400030eb201730eb20c3a04f400030eb201730eb20c3c04f500030eb201720eb30c3c04f500030eb301720eb30c3b04f300030eb301720eb40c3b04f400030eb401710eb50c3b04f400030eb501710eb70c3b04f200030eb701710eb70c3a04f200030eb70171⟩

theorem packedK4J3W4522_checked : checkPackedProductPage 6382 4 3 packedK4J3W4522 = true := by
  decide +kernel

private theorem packedK4J3W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4522_checked hwLo hwHi

def packedK4J3W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xe8d0c3c050800030e8d01850e8d0c3a050700030e8d01850e8e0c38050500030e8e01850e8e0c3a050600030e8e01840e8f0c3a050600030e8f01840e900c39050300030e9001840e900c3a050400030e9001830e900c3a050400030e9001830e910c3a050400030e9101830e920c3a050400030e9201830e920c3b050500030e9201820e930c3b050500030e9301820e940c3a050300030e9401820e940c3c050400030e9401810e950c3c050400030e9501810e950c3b050300030e9501810e960c3b050300030e9601810e960c3c050300030e9601800e970c3b050300030e9701800e970c3a050100030e9701800e980c3c050200030e98017f0e990c3b050100030e99017f0e990c3b050100030e99017f0e9a0c3c050200030e9a017e0e9c0c3b050000030e9c017e0e9c0c3b050000030e9c017e0e9c0c3a04ff00030e9c017e0e9c0c3c050000030e9c017d0e9d0c3c050000030e9d017d0e9d0c3b04ff00030e9d017d0e9e0c3c04ff00030e9e017c0e9f0c3c04ff00030e9f017c0e9f0c3c04ff00030e9f017c0ea00c3b04fe00030ea0017c0ea00c3c04fe00030ea0017b0ea10c3b04fd00030ea1017b⟩

theorem packedK4J3W4558_checked : checkPackedProductPage 6382 4 3 packedK4J3W4558 = true := by
  decide +kernel

private theorem packedK4J3W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4558_checked hwLo hwHi

def packedK4J3W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xe8a0c3b050900030e8a01860e8b0c3b050800030e8b01860e8b0c3b050800030e8b01860e8c0c3c050800030e8c0185⟩

theorem packedK4J3W4594_checked : checkPackedProductPage 6382 4 3 packedK4J3W4594 = true := by
  decide +kernel

private theorem packedK4J3W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4594_checked hwLo hwHi

theorem product_rows_k4_j3_covered6382 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 4 3 row = true := by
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
  ⟨4598, 36, 3, 0xe750bb604ba00030e7501910e760bb804bb00030e7601900e770bb704ba00030e7701900e770bb704ba00030e7701900e780bb704b900030e7801900e7a0bb704b800030e7a018f0e7a0bb704b800030e7a018f0e7a0bb704b800030e7a018f0e7a0bb804b900030e7a018e0e7b0bb804b900030e7b018e0e7c0bb704b800030e7c018e0e7c0bb604b700030e7c018e0e7d0bb804b800030e7d018d0e7d0bb804b800030e7d018d0e7e0bb704b700030e7e018d0e7e0bb804b700030e7e018c0e7f0bb804b700030e7f018c0e7f0bb704b500030e7f018c0e800bb804b600030e80018b0e800bb804b600030e80018b0e810bb704b500030e81018b0e810bb704b500030e81018b0e820bb804b500030e82018a0e830bb804b500030e83018a0e830bb704b300030e83018a0e840bb804b400030e8401890e840bb804b400030e8401890e850bb704b200030e8501890e860bb704b200030e8601890e870bb804b300030e8701880e870bb704b200030e8701880e880bb704b200030e8801880e880bb804b200030e8801870e880bb804b200030e8801870e890bb704b100030e8901870e8a0bb604b000030e8a0187⟩

theorem packedK5J0W4598_checked : checkPackedProductPage 6382 5 0 packedK5J0W4598 = true := by
  decide +kernel

private theorem packedK5J0W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4598_checked hwLo hwHi

def packedK5J0W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xe610bb804c600030e61019b0e610bb704c500030e61019b0e620bb704c500030e62019b0e620bb804c500030e62019a0e630bb704c400030e63019a0e640bb604c300030e64019a0e640bb804c400030e6401990e650bb804c400030e6501990e650bb704c300030e6501990e660bb704c300030e6601990e670bb804c300030e6701980e680bb704c100030e6801980e680bb604c100030e6801980e690bb804c200030e6901970e690bb804c200030e6901970e690bb704c100030e6901970e6a0bb804c200030e6a01960e6a0bb804c100030e6a01960e6b0bb704c000030e6b01960e6c0bb604c000030e6c01960e6c0bb704c000030e6c01950e6d0bb704bf00030e6d01950e6d0bb704bf00030e6d01950e6e0bb804bf00030e6e01940e700bb704be00030e7001940e700bb704bd00030e7001940e700bb704bd00030e7001940e710bb804be00030e7101930e710bb704bd00030e7101930e720bb604bc00030e7201930e730bb704bc00030e7301920e730bb704bc00030e7301920e730bb704bc00030e7301920e740bb604bb00030e7401920e740bb804bc00030e7401910e750bb804bc00030e750191⟩

theorem packedK5J0W4634_checked : checkPackedProductPage 6382 5 0 packedK5J0W4634 = true := by
  decide +kernel

private theorem packedK5J0W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4634_checked hwLo hwHi

def packedK5J0W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xe4c0bb704d000030e4c01a60e4c0bb804d000030e4c01a50e4d0bb704cf00030e4d01a50e4e0bb704cf00030e4e01a50e4f0bb704ce00030e4f01a40e4f0bb704ce00030e4f01a40e4f0bb704ce00030e4f01a40e500bb804ce00030e5001a30e510bb804ce00030e5101a30e520bb604cc00030e5201a30e520bb604cc00030e5201a30e520bb804cd00030e5201a20e530bb804cd00030e5301a20e540bb604cb00030e5401a20e540bb704cc00030e5401a10e540bb704cc00030e5401a10e550bb704cb00030e5501a10e560bb704cb00030e5601a10e560bb804cb00030e5601a00e570bb804cb00030e5701a00e570bb704ca00030e5701a00e580bb804ca00030e58019f0e590bb704c900030e59019f0e590bb704c900030e59019f0e5b0bb604c800030e5b019f0e5b0bb804c900030e5b019e0e5b0bb704c800030e5b019e0e5b0bb704c800030e5b019e0e5c0bb804c800030e5c019d0e5e0bb704c700030e5e019d0e5e0bb704c700030e5e019d0e5e0bb504c500030e5e019d0e5e0bb704c600030e5e019c0e600bb704c600030e60019c0e610bb604c500030e61019c0e610bb804c600030e61019b⟩

theorem packedK5J0W4670_checked : checkPackedProductPage 6382 5 0 packedK5J0W4670 = true := by
  decide +kernel

private theorem packedK5J0W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4670_checked hwLo hwHi

def packedK5J0W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xe370bb704da00030e3701b00e380bb704da00030e3801b00e390bb804da00030e3901af0e390bb704d900030e3901af0e390bb704d900030e3901af0e3a0bb804da00030e3a01ae0e3a0bb704d800030e3a01ae0e3b0bb704d800030e3b01ae0e3c0bb704d800030e3c01ae0e3c0bb804d800030e3c01ad0e3e0bb604d600030e3e01ad0e3e0bb604d600030e3e01ad0e3e0bb804d700030e3e01ac0e3f0bb804d700030e3f01ac0e3f0bb804d700030e3f01ac0e400bb704d500030e4001ac0e400bb804d600030e4001ab0e420bb704d500030e4201ab0e420bb704d500030e4201ab0e420bb804d500030e4201aa0e420bb704d400030e4201aa0e430bb704d400030e4301aa0e440bb704d400030e4401aa0e440bb804d400030e4401a90e450bb804d400030e4501a90e450bb604d300030e4501a90e460bb704d300030e4601a80e470bb704d300030e4701a80e470bb704d200030e4701a80e480bb604d100030e4801a80e480bb804d200030e4801a70e490bb704d200030e4901a70e490bb704d100030e4901a70e4a0bb804d100030e4a01a60e4b0bb804d100030e4b01a60e4b0bb704d000030e4b01a6⟩

theorem packedK5J0W4706_checked : checkPackedProductPage 6382 5 0 packedK5J0W4706 = true := by
  decide +kernel

private theorem packedK5J0W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4706_checked hwLo hwHi

def packedK5J0W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xe230bb804e500030e2301ba0e230bb704e400030e2301ba0e240bb704e400030e2401ba0e240bb804e500030e2401b90e250bb704e300030e2501b90e250bb604e300030e2501b90e260bb604e200030e2601b90e260bb704e300030e2601b80e270bb704e200030e2701b80e270bb704e200030e2701b80e280bb804e200030e2801b70e290bb704e100030e2901b70e2a0bb704e100030e2a01b70e2a0bb704e000030e2a01b70e2a0bb804e100030e2a01b60e2b0bb804e100030e2b01b60e2b0bb704e000030e2b01b60e2c0bb804e100030e2c01b50e2d0bb704df00030e2d01b50e2d0bb704df00030e2d01b50e2e0bb704df00030e2e01b50e2e0bb804df00030e2e01b40e2f0bb704de00030e2f01b40e300bb704de00030e3001b40e300bb804de00030e3001b30e310bb804de00030e3101b30e320bb704dc00030e3201b30e320bb604dc00030e3201b30e320bb704dd00030e3201b20e330bb704dd00030e3301b20e340bb704dc00030e3401b20e340bb804dc00030e3401b10e350bb704db00030e3501b10e350bb704db00030e3501b10e360bb804db00030e3601b00e360bb804db00030e3601b0⟩

theorem packedK5J0W4742_checked : checkPackedProductPage 6382 5 0 packedK5J0W4742 = true := by
  decide +kernel

private theorem packedK5J0W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4742_checked hwLo hwHi

def packedK5J0W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xe0e0bb704ef00030e0e01c50e0e0bb804ef00030e0e01c40e0f0bb804ef00030e0f01c40e100bb704ed00030e1001c40e100bb604ed00030e1001c40e100bb804ee00030e1001c30e110bb704ed00030e1101c30e140bb504ea00030e1401c30e150bb604eb00030e1501c20e150bb604eb00030e1501c20e150bb604eb00030e1501c20e160bb604ea00030e1601c20e160bb604eb00030e1601c10e160bb604eb00030e1601c10e160bb604ea00030e1601c10e170bb704eb00030e1701c00e170bb704eb00030e1701c00e170bb704ea00030e1701c00e180bb704ea00030e1801c00e180bb804ea00030e1801bf0e190bb704e900030e1901bf0e1a0bb704e900030e1a01bf0e1a0bb804e900030e1a01be0e1b0bb804e900030e1b01be0e1b0bb704e800030e1b01be0e1c0bb604e700030e1c01be0e1c0bb704e800030e1c01bd0e1d0bb704e800030e1d01bd0e1f0bb604e600030e1f01bd0e1f0bb804e700030e1f01bc0e1f0bb804e700030e1f01bc0e200bb704e600030e2001bc0e200bb804e600030e2001bb0e210bb804e600030e2101bb0e210bb704e500030e2101bb0e220bb704e400030e2201bb⟩

theorem packedK5J0W4778_checked : checkPackedProductPage 6382 5 0 packedK5J0W4778 = true := by
  decide +kernel

private theorem packedK5J0W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4778_checked hwLo hwHi

def packedK5J0W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xdf90bb804fa00030df901cf0df90bb704f900030df901cf0dfa0bb704f800030dfa01cf0dfa0bb804f900030dfa01ce0dfb0bb704f900030dfb01ce0dfb0bb704f800030dfb01ce0dfc0bb804f800030dfc01cd0dfd0bb804f800030dfd01cd0dfd0bb704f700030dfd01cd0dfe0bb604f600030dfe01cd0dfe0bb804f700030dfe01cc0dff0bb804f700030dff01cc0e000bb704f600030e0001cc0e000bb704f500030e0001cb0e010bb704f500030e0101cb0e020bb704f500030e0201cb0e020bb604f500030e0201cb0e030bb704f400030e0301ca0e030bb704f400030e0301ca0e040bb704f400030e0401ca0e050bb804f400030e0501c90e050bb804f400030e0501c90e060bb604f200030e0601c90e070bb804f300030e0701c80e070bb804f300030e0701c80e070bb704f200030e0701c80e080bb604f100030e0801c80e080bb804f200030e0801c70e090bb804f200030e0901c70e0a0bb704f000030e0a01c70e0a0bb804f100030e0a01c60e0b0bb804f100030e0b01c60e0b0bb704f000030e0b01c60e0c0bb704f000030e0c01c60e0d0bb804f000030e0d01c50e0d0bb804f000030e0d01c5⟩

theorem packedK5J0W4814_checked : checkPackedProductPage 6382 5 0 packedK5J0W4814 = true := by
  decide +kernel

private theorem packedK5J0W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4814_checked hwLo hwHi

def packedK5J0W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xde50bb7050300030de501da0de50bb8050400030de501d90de50bb7050300030de501d90de60bb7050300030de601d90de60bb7050200030de601d80de70bb7050200030de701d80de80bb7050200030de801d80de80bb504ff00030de801d80de90bb7050000030de901d70de90bb6050000030de901d70dea0bb6050000030dea01d70dea0bb7050100030dea01d60dec0bb7050000030dec01d60dec0bb704ff00030dec01d60dec0bb8050000030dec01d50dec0bb8050000030dec01d50ded0bb8050000030ded01d50def0bb604fe00030def01d50def0bb704ff00030def01d40def0bb704ff00030def01d40df00bb704fe00030df001d40df00bb804ff00030df001d30df00bb804fe00030df001d30df10bb704fd00030df101d30df30bb604fc00030df301d30df30bb704fc00030df301d20df40bb704fc00030df401d20df40bb704fc00030df401d20df40bb804fc00030df401d10df40bb804fc00030df401d10df50bb704fb00030df501d10df60bb604fa00030df601d10df60bb704fb00030df601d00df70bb704fb00030df701d00df70bb704fa00030df701d00df80bb804fa00030df801cf⟩

theorem packedK5J0W4850_checked : checkPackedProductPage 6382 5 0 packedK5J0W4850 = true := by
  decide +kernel

private theorem packedK5J0W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4850_checked hwLo hwHi

def packedK5J0W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xdd00bb7050e00030dd001e40dd00bb7050e00030dd001e40dd00bb7050e00030dd001e30dd10bb6050b00030dd101e30dd20bb6050b00030dd201e30dd20bb6050b00030dd201e30dd20bb7050c00030dd201e20dd40bb7050b00030dd401e20dd40bb6050b00030dd401e20dd40bb8050c00030dd401e10dd50bb8050c00030dd501e10dd60bb6050a00030dd601e10dd60bb8050b00030dd601e00dd60bb8050b00030dd601e00dd70bb7050a00030dd701e00dd80bb6050900030dd801e00dd80bb8050a00030dd801df0dda0bb7050900030dda01df0dda0bb7050900030dda01df0dda0bb7050800030dda01de0ddb0bb7050800030ddb01de0ddb0bb7050800030ddb01de0ddc0bb7050800030ddc01de0ddc0bb8050800030ddc01dd0ddd0bb8050800030ddd01dd0ddd0bb7050700030ddd01dd0dde0bb8050800030dde01dc0dde0bb8050700030dde01dc0ddf0bb7050600030ddf01dc0de00bb7050600030de001dc0de00bb8050600030de001db0de10bb7050500030de101db0de20bb7050500030de201db0de20bb8050500030de201da0de30bb8050500030de301da0de50bb7050300030de501da⟩

theorem packedK5J0W4886_checked : checkPackedProductPage 6382 5 0 packedK5J0W4886 = true := by
  decide +kernel

private theorem packedK5J0W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4886_checked hwLo hwHi

def packedK5J0W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xdc80bb9051300030dc801e70dc80bb8051300030dc801e70dc90bb8051200030dc901e70dca0bb7051100030dca01e70dca0bb7051100030dca01e70dca0bb8051100030dca01e60dcb0bb8051100030dcb01e60dcb0bb7051000030dcb01e60dcc0bb8051000030dcc01e50dcd0bb8051000030dcd01e50dcd0bb7050f00030dcd01e50dce0bb7050f00030dce01e50dcf0bb7050e00030dcf01e4⟩

theorem packedK5J0W4922_checked : checkPackedProductPage 6382 5 0 packedK5J0W4922 = true := by
  decide +kernel

private theorem packedK5J0W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4922_checked hwLo hwHi

theorem product_rows_k5_j0_covered6382 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 0 row = true := by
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
  ⟨4598, 36, 3, 0xe750bb804bb00030e7501910e760bb904bc00030e7601900e770bb904bb00030e7701900e770bb904bb00030e7701900e780bb804ba00030e7801900e7a0bb804b900030e7a018f0e7a0bb804b900030e7a018f0e7a0bb804b900030e7a018f0e7a0bb904ba00030e7a018e0e7b0bb904ba00030e7b018e0e7c0bb904b900030e7c018e0e7c0bb804b800030e7c018e0e7d0bb904b900030e7d018d0e7d0bb904b900030e7d018d0e7e0bb904b800030e7e018d0e7e0bb904b800030e7e018c0e7f0bb904b800030e7f018c0e7f0bb804b600030e7f018c0e800bba04b700030e80018b0e800bb904b700030e80018b0e810bb904b600030e81018b0e810bb804b600030e81018b0e820bb904b600030e82018a0e830bb904b600030e83018a0e830bb804b400030e83018a0e840bb904b500030e8401890e840bb904b500030e8401890e850bb804b300030e8501890e860bb804b300030e8601890e870bb904b400030e8701880e870bb904b300030e8701880e880bb804b300030e8801880e880bb904b300030e8801870e880bb904b300030e8801870e890bb804b200030e8901870e8a0bb804b100030e8a0187⟩

theorem packedK5J1W4598_checked : checkPackedProductPage 6382 5 1 packedK5J1W4598 = true := by
  decide +kernel

private theorem packedK5J1W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4598_checked hwLo hwHi

def packedK5J1W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xe610bb904c700030e61019b0e610bb804c600030e61019b0e620bb804c600030e62019b0e620bb904c600030e62019a0e630bb904c500030e63019a0e640bb804c400030e64019a0e640bb904c500030e6401990e650bb904c500030e6501990e650bb804c400030e6501990e660bb804c400030e6601990e670bb904c400030e6701980e680bb804c200030e6801980e680bb804c200030e6801980e690bb904c300030e6901970e690bb904c300030e6901970e690bb904c200030e6901970e6a0bba04c300030e6a01960e6a0bb904c200030e6a01960e6b0bb904c100030e6b01960e6c0bb804c100030e6c01960e6c0bb904c100030e6c01950e6d0bb804c000030e6d01950e6d0bb804c000030e6d01950e6e0bb904c000030e6e01940e700bb904bf00030e7001940e700bb804be00030e7001940e700bb804be00030e7001940e710bb904bf00030e7101930e710bb904be00030e7101930e720bb804bd00030e7201930e730bb904bd00030e7301920e730bb904bd00030e7301920e730bb904bd00030e7301920e740bb804bc00030e7401920e740bb904bd00030e7401910e750bb904bd00030e750191⟩

theorem packedK5J1W4634_checked : checkPackedProductPage 6382 5 1 packedK5J1W4634 = true := by
  decide +kernel

private theorem packedK5J1W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4634_checked hwLo hwHi

def packedK5J1W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xe4c0bb804d100030e4c01a60e4c0bb904d100030e4c01a50e4d0bb904d000030e4d01a50e4e0bb904d000030e4e01a50e4f0bb904cf00030e4f01a40e4f0bb904cf00030e4f01a40e4f0bb904cf00030e4f01a40e500bb904cf00030e5001a30e510bb904cf00030e5101a30e520bb804cd00030e5201a30e520bb804cd00030e5201a30e520bb904ce00030e5201a20e530bb904ce00030e5301a20e540bb704cc00030e5401a20e540bb904cd00030e5401a10e540bb904cd00030e5401a10e550bb804cc00030e5501a10e560bb804cc00030e5601a10e560bb904cc00030e5601a00e570bb904cc00030e5701a00e570bb904cb00030e5701a00e580bb904cb00030e58019f0e590bb904ca00030e59019f0e590bb904ca00030e59019f0e5b0bb804c900030e5b019f0e5b0bb904ca00030e5b019e0e5b0bb904c900030e5b019e0e5b0bb804c900030e5b019e0e5c0bb904c900030e5c019d0e5e0bb804c800030e5e019d0e5e0bb804c800030e5e019d0e5e0bb704c600030e5e019d0e5e0bb904c700030e5e019c0e600bb904c700030e60019c0e610bb804c600030e61019c0e610bb904c700030e61019b⟩

theorem packedK5J1W4670_checked : checkPackedProductPage 6382 5 1 packedK5J1W4670 = true := by
  decide +kernel

private theorem packedK5J1W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4670_checked hwLo hwHi

def packedK5J1W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xe370bb904db00030e3701b00e380bb804db00030e3801b00e390bb904db00030e3901af0e390bb904da00030e3901af0e390bb904da00030e3901af0e3a0bba04db00030e3a01ae0e3a0bb904d900030e3a01ae0e3b0bb904d900030e3b01ae0e3c0bb904d900030e3c01ae0e3c0bb904d900030e3c01ad0e3e0bb804d700030e3e01ad0e3e0bb804d700030e3e01ad0e3e0bb904d800030e3e01ac0e3f0bb904d800030e3f01ac0e3f0bb904d800030e3f01ac0e400bb804d600030e4001ac0e400bb904d700030e4001ab0e420bb904d600030e4201ab0e420bb904d600030e4201ab0e420bb904d600030e4201aa0e420bb904d500030e4201aa0e430bb904d500030e4301aa0e440bb904d500030e4401aa0e440bb904d500030e4401a90e450bb904d500030e4501a90e450bb804d400030e4501a90e460bb904d400030e4601a80e470bb904d400030e4701a80e470bb804d300030e4701a80e480bb804d200030e4801a80e480bb904d300030e4801a70e490bb904d300030e4901a70e490bb804d200030e4901a70e4a0bb904d200030e4a01a60e4b0bb904d200030e4b01a60e4b0bb804d100030e4b01a6⟩

theorem packedK5J1W4706_checked : checkPackedProductPage 6382 5 1 packedK5J1W4706 = true := by
  decide +kernel

private theorem packedK5J1W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4706_checked hwLo hwHi

def packedK5J1W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xe230bb904e600030e2301ba0e230bb904e500030e2301ba0e240bb904e500030e2401ba0e240bba04e600030e2401b90e250bb904e400030e2501b90e250bb704e400030e2501b90e260bb704e300030e2601b90e260bb804e400030e2601b80e270bb804e300030e2701b80e270bb804e300030e2701b80e280bb904e300030e2801b70e290bb904e200030e2901b70e2a0bb904e200030e2a01b70e2a0bb804e100030e2a01b70e2a0bb904e200030e2a01b60e2b0bb904e200030e2b01b60e2b0bb904e100030e2b01b60e2c0bba04e200030e2c01b50e2d0bb804e000030e2d01b50e2d0bb804e000030e2d01b50e2e0bb804e000030e2e01b50e2e0bb904e000030e2e01b40e2f0bb904df00030e2f01b40e300bb904df00030e3001b40e300bb904df00030e3001b30e310bb904df00030e3101b30e320bb804dd00030e3201b30e320bb704dd00030e3201b30e320bb804de00030e3201b20e330bb804de00030e3301b20e340bb804dd00030e3401b20e340bb904dd00030e3401b10e350bb904dc00030e3501b10e350bb904dc00030e3501b10e360bba04dc00030e3601b00e360bb904dc00030e3601b0⟩

theorem packedK5J1W4742_checked : checkPackedProductPage 6382 5 1 packedK5J1W4742 = true := by
  decide +kernel

private theorem packedK5J1W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4742_checked hwLo hwHi

def packedK5J1W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xe0e0bb904f000030e0e01c50e0e0bb904f000030e0e01c40e0f0bb904f000030e0f01c40e100bb804ee00030e1001c40e100bb804ee00030e1001c40e100bb904ef00030e1001c30e110bb904ee00030e1101c30e140bb604eb00030e1401c30e150bb804ec00030e1501c20e150bb804ec00030e1501c20e150bb804ec00030e1501c20e160bb704eb00030e1601c20e160bb804ec00030e1601c10e160bb804ec00030e1601c10e160bb704eb00030e1601c10e170bb904ec00030e1701c00e170bb904ec00030e1701c00e170bb804eb00030e1701c00e180bb804eb00030e1801c00e180bb904eb00030e1801bf0e190bb804ea00030e1901bf0e1a0bb804ea00030e1a01bf0e1a0bb904ea00030e1a01be0e1b0bb904ea00030e1b01be0e1b0bb804e900030e1b01be0e1c0bb804e800030e1c01be0e1c0bb904e900030e1c01bd0e1d0bb904e900030e1d01bd0e1f0bb804e700030e1f01bd0e1f0bb904e800030e1f01bc0e1f0bb904e800030e1f01bc0e200bb804e700030e2001bc0e200bb904e700030e2001bb0e210bb904e700030e2101bb0e210bb904e600030e2101bb0e220bb804e500030e2201bb⟩

theorem packedK5J1W4778_checked : checkPackedProductPage 6382 5 1 packedK5J1W4778 = true := by
  decide +kernel

private theorem packedK5J1W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4778_checked hwLo hwHi

def packedK5J1W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xdf90bb904fb00030df901cf0df90bb904fa00030df901cf0dfa0bb804f900030dfa01cf0dfa0bb904fa00030dfa01ce0dfb0bb904fa00030dfb01ce0dfb0bb804f900030dfb01ce0dfc0bb904f900030dfc01cd0dfd0bb904f900030dfd01cd0dfd0bb804f800030dfd01cd0dfe0bb804f700030dfe01cd0dfe0bb904f800030dfe01cc0dff0bb904f800030dff01cc0e000bb904f700030e0001cc0e000bb904f600030e0001cb0e010bb904f600030e0101cb0e020bb904f600030e0201cb0e020bb704f600030e0201cb0e030bb804f500030e0301ca0e030bb804f500030e0301ca0e040bb804f500030e0401ca0e050bb904f500030e0501c90e050bb904f500030e0501c90e060bb804f300030e0601c90e070bb904f400030e0701c80e070bb904f400030e0701c80e070bb904f300030e0701c80e080bb804f200030e0801c80e080bb904f300030e0801c70e090bb904f300030e0901c70e0a0bb804f100030e0a01c70e0a0bb904f200030e0a01c60e0b0bb904f200030e0b01c60e0b0bb904f100030e0b01c60e0c0bb804f100030e0c01c60e0d0bb904f100030e0d01c50e0d0bb904f100030e0d01c5⟩

theorem packedK5J1W4814_checked : checkPackedProductPage 6382 5 1 packedK5J1W4814 = true := by
  decide +kernel

private theorem packedK5J1W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4814_checked hwLo hwHi

def packedK5J1W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xde50bb8050400030de501da0de50bb9050500030de501d90de50bb9050400030de501d90de60bb8050400030de601d90de60bb9050300030de601d80de70bb9050300030de701d80de80bb9050300030de801d80de80bb7050000030de801d80de90bb8050100030de901d70de90bb7050100030de901d70dea0bb7050100030dea01d70dea0bb9050200030dea01d60dec0bb8050100030dec01d60dec0bb8050000030dec01d60dec0bb9050100030dec01d50dec0bb9050100030dec01d50ded0bb9050100030ded01d50def0bb704ff00030def01d50def0bb9050000030def01d40def0bb9050000030def01d40df00bb804ff00030df001d40df00bba050000030df001d30df00bb904ff00030df001d30df10bb804fe00030df101d30df30bb804fd00030df301d30df30bb904fd00030df301d20df40bb904fd00030df401d20df40bb804fd00030df401d20df40bb904fd00030df401d10df40bb904fd00030df401d10df50bb904fc00030df501d10df60bb704fb00030df601d10df60bb904fc00030df601d00df70bb904fc00030df701d00df70bb804fb00030df701d00df80bb904fb00030df801cf⟩

theorem packedK5J1W4850_checked : checkPackedProductPage 6382 5 1 packedK5J1W4850 = true := by
  decide +kernel

private theorem packedK5J1W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4850_checked hwLo hwHi

def packedK5J1W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xdd00bb8050f00030dd001e40dd00bb8050f00030dd001e40dd00bb8050f00030dd001e30dd10bb7050c00030dd101e30dd20bb7050c00030dd201e30dd20bb7050c00030dd201e30dd20bb9050d00030dd201e20dd40bb8050c00030dd401e20dd40bb8050c00030dd401e20dd40bb9050d00030dd401e10dd50bb9050d00030dd501e10dd60bb8050b00030dd601e10dd60bb9050c00030dd601e00dd60bb9050c00030dd601e00dd70bb9050b00030dd701e00dd80bb8050a00030dd801e00dd80bb9050b00030dd801df0dda0bb9050a00030dda01df0dda0bb8050a00030dda01df0dda0bb9050900030dda01de0ddb0bb9050900030ddb01de0ddb0bb9050900030ddb01de0ddc0bb8050900030ddc01de0ddc0bb9050900030ddc01dd0ddd0bb9050900030ddd01dd0ddd0bb8050800030ddd01dd0dde0bba050900030dde01dc0dde0bb9050800030dde01dc0ddf0bb9050700030ddf01dc0de00bb8050700030de001dc0de00bb9050700030de001db0de10bb9050600030de101db0de20bb8050600030de201db0de20bb9050600030de201da0de30bb9050600030de301da0de50bb8050400030de501da⟩

theorem packedK5J1W4886_checked : checkPackedProductPage 6382 5 1 packedK5J1W4886 = true := by
  decide +kernel

private theorem packedK5J1W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4886_checked hwLo hwHi

def packedK5J1W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xdc80bba051400030dc801e70dc80bba051400030dc801e70dc90bb9051300030dc901e70dca0bb9051200030dca01e70dca0bb8051200030dca01e70dca0bb9051200030dca01e60dcb0bb9051200030dcb01e60dcb0bb8051100030dcb01e60dcc0bb9051100030dcc01e50dcd0bb9051100030dcd01e50dcd0bb9051000030dcd01e50dce0bb8051000030dce01e50dcf0bb8050f00030dcf01e4⟩

theorem packedK5J1W4922_checked : checkPackedProductPage 6382 5 1 packedK5J1W4922 = true := by
  decide +kernel

private theorem packedK5J1W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4922_checked hwLo hwHi

theorem product_rows_k5_j1_covered6382 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 1 row = true := by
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
  ⟨4598, 36, 3, 0xe750bb804bb00030e7501910e760bb904bc00030e7601900e770bb904bb00030e7701900e770bb904bb00030e7701900e780bb804ba00030e7801900e7a0bb804b900030e7a018f0e7a0bb804b900030e7a018f0e7a0bb804b900030e7a018f0e7a0bb904ba00030e7a018e0e7b0bb904ba00030e7b018e0e7c0bb904b900030e7c018e0e7c0bb804b800030e7c018e0e7d0bb904b900030e7d018d0e7d0bb904b900030e7d018d0e7e0bb904b800030e7e018d0e7e0bb904b800030e7e018c0e7f0bb904b800030e7f018c0e7f0bb804b600030e7f018c0e800bba04b700030e80018b0e800bb904b700030e80018b0e810bb904b600030e81018b0e810bb804b600030e81018b0e820bb904b600030e82018a0e830bb904b600030e83018a0e830bb804b400030e83018a0e840bb904b500030e8401890e840bb904b500030e8401890e850bb804b300030e8501890e860bb804b300030e8601890e870bb904b400030e8701880e870bb904b300030e8701880e880bb804b300030e8801880e880bb904b300030e8801870e880bb904b300030e8801870e890bb804b200030e8901870e8a0bb804b100030e8a0187⟩

theorem packedK5J2W4598_checked : checkPackedProductPage 6382 5 2 packedK5J2W4598 = true := by
  decide +kernel

private theorem packedK5J2W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4598_checked hwLo hwHi

def packedK5J2W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xe610bb904c700030e61019b0e610bb804c600030e61019b0e620bb804c600030e62019b0e620bb904c600030e62019a0e630bb904c500030e63019a0e640bb804c400030e64019a0e640bb904c500030e6401990e650bb904c500030e6501990e650bb804c400030e6501990e660bb804c400030e6601990e670bb904c400030e6701980e680bb804c200030e6801980e680bb804c200030e6801980e690bb904c300030e6901970e690bb904c300030e6901970e690bb904c200030e6901970e6a0bba04c300030e6a01960e6a0bb904c200030e6a01960e6b0bb904c100030e6b01960e6c0bb804c100030e6c01960e6c0bb904c100030e6c01950e6d0bb804c000030e6d01950e6d0bb804c000030e6d01950e6e0bb904c000030e6e01940e700bb904bf00030e7001940e700bb804be00030e7001940e700bb804be00030e7001940e710bb904bf00030e7101930e710bb904be00030e7101930e720bb804bd00030e7201930e730bb904bd00030e7301920e730bb904bd00030e7301920e730bb904bd00030e7301920e740bb804bc00030e7401920e740bb904bd00030e7401910e750bb904bd00030e750191⟩

theorem packedK5J2W4634_checked : checkPackedProductPage 6382 5 2 packedK5J2W4634 = true := by
  decide +kernel

private theorem packedK5J2W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4634_checked hwLo hwHi

def packedK5J2W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xe4c0bb804d100030e4c01a60e4c0bb904d100030e4c01a50e4d0bb904d000030e4d01a50e4e0bb904d000030e4e01a50e4f0bb904cf00030e4f01a40e4f0bb904cf00030e4f01a40e4f0bb904cf00030e4f01a40e500bb904cf00030e5001a30e510bb904cf00030e5101a30e520bb804cd00030e5201a30e520bb804cd00030e5201a30e520bb904ce00030e5201a20e530bb904ce00030e5301a20e540bb704cc00030e5401a20e540bb904cd00030e5401a10e540bb904cd00030e5401a10e550bb804cc00030e5501a10e560bb804cc00030e5601a10e560bb904cc00030e5601a00e570bb904cc00030e5701a00e570bb904cb00030e5701a00e580bb904cb00030e58019f0e590bb904ca00030e59019f0e590bb904ca00030e59019f0e5b0bb804c900030e5b019f0e5b0bb904ca00030e5b019e0e5b0bb904c900030e5b019e0e5b0bb804c900030e5b019e0e5c0bb904c900030e5c019d0e5e0bb804c800030e5e019d0e5e0bb804c800030e5e019d0e5e0bb704c600030e5e019d0e5e0bb904c700030e5e019c0e600bb904c700030e60019c0e610bb804c600030e61019c0e610bb904c700030e61019b⟩

theorem packedK5J2W4670_checked : checkPackedProductPage 6382 5 2 packedK5J2W4670 = true := by
  decide +kernel

private theorem packedK5J2W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4670_checked hwLo hwHi

def packedK5J2W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xe370bb904db00030e3701b00e380bb804db00030e3801b00e390bb904db00030e3901af0e390bb904da00030e3901af0e390bb904da00030e3901af0e3a0bba04db00030e3a01ae0e3a0bb904d900030e3a01ae0e3b0bb904d900030e3b01ae0e3c0bb904d900030e3c01ae0e3c0bb904d900030e3c01ad0e3e0bb804d700030e3e01ad0e3e0bb804d700030e3e01ad0e3e0bb904d800030e3e01ac0e3f0bb904d800030e3f01ac0e3f0bb904d800030e3f01ac0e400bb804d600030e4001ac0e400bb904d700030e4001ab0e420bb904d600030e4201ab0e420bb904d600030e4201ab0e420bb904d600030e4201aa0e420bb904d500030e4201aa0e430bb904d500030e4301aa0e440bb904d500030e4401aa0e440bb904d500030e4401a90e450bb904d500030e4501a90e450bb804d400030e4501a90e460bb904d400030e4601a80e470bb904d400030e4701a80e470bb804d300030e4701a80e480bb804d200030e4801a80e480bb904d300030e4801a70e490bb904d300030e4901a70e490bb804d200030e4901a70e4a0bb904d200030e4a01a60e4b0bb904d200030e4b01a60e4b0bb804d100030e4b01a6⟩

theorem packedK5J2W4706_checked : checkPackedProductPage 6382 5 2 packedK5J2W4706 = true := by
  decide +kernel

private theorem packedK5J2W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4706_checked hwLo hwHi

def packedK5J2W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xe230bb904e600030e2301ba0e230bb904e500030e2301ba0e240bb904e500030e2401ba0e240bba04e600030e2401b90e250bb904e400030e2501b90e250bb704e400030e2501b90e260bb704e300030e2601b90e260bb804e400030e2601b80e270bb804e300030e2701b80e270bb804e300030e2701b80e280bb904e300030e2801b70e290bb904e200030e2901b70e2a0bb904e200030e2a01b70e2a0bb804e100030e2a01b70e2a0bb904e200030e2a01b60e2b0bb904e200030e2b01b60e2b0bb904e100030e2b01b60e2c0bba04e200030e2c01b50e2d0bb804e000030e2d01b50e2d0bb804e000030e2d01b50e2e0bb804e000030e2e01b50e2e0bb904e000030e2e01b40e2f0bb904df00030e2f01b40e300bb904df00030e3001b40e300bb904df00030e3001b30e310bb904df00030e3101b30e320bb804dd00030e3201b30e320bb704dd00030e3201b30e320bb804de00030e3201b20e330bb804de00030e3301b20e340bb804dd00030e3401b20e340bb904dd00030e3401b10e350bb904dc00030e3501b10e350bb904dc00030e3501b10e360bba04dc00030e3601b00e360bb904dc00030e3601b0⟩

theorem packedK5J2W4742_checked : checkPackedProductPage 6382 5 2 packedK5J2W4742 = true := by
  decide +kernel

private theorem packedK5J2W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4742_checked hwLo hwHi

def packedK5J2W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xe0e0bb904f000030e0e01c50e0e0bb904f000030e0e01c40e0f0bb904f000030e0f01c40e100bb804ee00030e1001c40e100bb804ee00030e1001c40e100bb904ef00030e1001c30e110bb904ee00030e1101c30e140bb604eb00030e1401c30e150bb804ec00030e1501c20e150bb804ec00030e1501c20e150bb804ec00030e1501c20e160bb704eb00030e1601c20e160bb804ec00030e1601c10e160bb804ec00030e1601c10e160bb704eb00030e1601c10e170bb904ec00030e1701c00e170bb904ec00030e1701c00e170bb804eb00030e1701c00e180bb804eb00030e1801c00e180bb904eb00030e1801bf0e190bb804ea00030e1901bf0e1a0bb804ea00030e1a01bf0e1a0bb904ea00030e1a01be0e1b0bb904ea00030e1b01be0e1b0bb804e900030e1b01be0e1c0bb804e800030e1c01be0e1c0bb904e900030e1c01bd0e1d0bb904e900030e1d01bd0e1f0bb804e700030e1f01bd0e1f0bb904e800030e1f01bc0e1f0bb904e800030e1f01bc0e200bb804e700030e2001bc0e200bb904e700030e2001bb0e210bb904e700030e2101bb0e210bb904e600030e2101bb0e220bb804e500030e2201bb⟩

theorem packedK5J2W4778_checked : checkPackedProductPage 6382 5 2 packedK5J2W4778 = true := by
  decide +kernel

private theorem packedK5J2W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4778_checked hwLo hwHi

def packedK5J2W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xdf90bb904fb00030df901cf0df90bb904fa00030df901cf0dfa0bb804f900030dfa01cf0dfa0bb904fa00030dfa01ce0dfb0bb904fa00030dfb01ce0dfb0bb804f900030dfb01ce0dfc0bb904f900030dfc01cd0dfd0bb904f900030dfd01cd0dfd0bb804f800030dfd01cd0dfe0bb804f700030dfe01cd0dfe0bb904f800030dfe01cc0dff0bb904f800030dff01cc0e000bb904f700030e0001cc0e000bb904f600030e0001cb0e010bb904f600030e0101cb0e020bb904f600030e0201cb0e020bb704f600030e0201cb0e030bb804f500030e0301ca0e030bb804f500030e0301ca0e040bb804f500030e0401ca0e050bb904f500030e0501c90e050bb904f500030e0501c90e060bb804f300030e0601c90e070bb904f400030e0701c80e070bb904f400030e0701c80e070bb904f300030e0701c80e080bb804f200030e0801c80e080bb904f300030e0801c70e090bb904f300030e0901c70e0a0bb804f100030e0a01c70e0a0bb904f200030e0a01c60e0b0bb904f200030e0b01c60e0b0bb904f100030e0b01c60e0c0bb804f100030e0c01c60e0d0bb904f100030e0d01c50e0d0bb904f100030e0d01c5⟩

theorem packedK5J2W4814_checked : checkPackedProductPage 6382 5 2 packedK5J2W4814 = true := by
  decide +kernel

private theorem packedK5J2W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4814_checked hwLo hwHi

def packedK5J2W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xde50bb8050400030de501da0de50bb9050500030de501d90de50bb9050400030de501d90de60bb8050400030de601d90de60bb9050300030de601d80de70bb9050300030de701d80de80bb9050300030de801d80de80bb7050000030de801d80de90bb8050100030de901d70de90bb7050100030de901d70dea0bb7050100030dea01d70dea0bb9050200030dea01d60dec0bb8050100030dec01d60dec0bb8050000030dec01d60dec0bb9050100030dec01d50dec0bb9050100030dec01d50ded0bb9050100030ded01d50def0bb704ff00030def01d50def0bb9050000030def01d40def0bb9050000030def01d40df00bb804ff00030df001d40df00bba050000030df001d30df00bb904ff00030df001d30df10bb804fe00030df101d30df30bb804fd00030df301d30df30bb904fd00030df301d20df40bb904fd00030df401d20df40bb804fd00030df401d20df40bb904fd00030df401d10df40bb904fd00030df401d10df50bb904fc00030df501d10df60bb704fb00030df601d10df60bb904fc00030df601d00df70bb904fc00030df701d00df70bb804fb00030df701d00df80bb904fb00030df801cf⟩

theorem packedK5J2W4850_checked : checkPackedProductPage 6382 5 2 packedK5J2W4850 = true := by
  decide +kernel

private theorem packedK5J2W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4850_checked hwLo hwHi

def packedK5J2W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xdd00bb8050f00030dd001e40dd00bb8050f00030dd001e40dd00bb8050f00030dd001e30dd10bb7050c00030dd101e30dd20bb7050c00030dd201e30dd20bb7050c00030dd201e30dd20bb9050d00030dd201e20dd40bb8050c00030dd401e20dd40bb8050c00030dd401e20dd40bb9050d00030dd401e10dd50bb9050d00030dd501e10dd60bb8050b00030dd601e10dd60bb9050c00030dd601e00dd60bb9050c00030dd601e00dd70bb9050b00030dd701e00dd80bb8050a00030dd801e00dd80bb9050b00030dd801df0dda0bb9050a00030dda01df0dda0bb8050a00030dda01df0dda0bb9050900030dda01de0ddb0bb9050900030ddb01de0ddb0bb9050900030ddb01de0ddc0bb8050900030ddc01de0ddc0bb9050900030ddc01dd0ddd0bb9050900030ddd01dd0ddd0bb8050800030ddd01dd0dde0bba050900030dde01dc0dde0bb9050800030dde01dc0ddf0bb9050700030ddf01dc0de00bb8050700030de001dc0de00bb9050700030de001db0de10bb9050600030de101db0de20bb8050600030de201db0de20bb9050600030de201da0de30bb9050600030de301da0de50bb8050400030de501da⟩

theorem packedK5J2W4886_checked : checkPackedProductPage 6382 5 2 packedK5J2W4886 = true := by
  decide +kernel

private theorem packedK5J2W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4886_checked hwLo hwHi

def packedK5J2W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xdc80bba051400030dc801e70dc80bba051400030dc801e70dc90bb9051300030dc901e70dca0bb9051200030dca01e70dca0bb8051200030dca01e70dca0bb9051200030dca01e60dcb0bb9051200030dcb01e60dcb0bb8051100030dcb01e60dcc0bb9051100030dcc01e50dcd0bb9051100030dcd01e50dcd0bb9051000030dcd01e50dce0bb8051000030dce01e50dcf0bb8050f00030dcf01e4⟩

theorem packedK5J2W4922_checked : checkPackedProductPage 6382 5 2 packedK5J2W4922 = true := by
  decide +kernel

private theorem packedK5J2W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4922_checked hwLo hwHi

theorem product_rows_k5_j2_covered6382 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 2 row = true := by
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
  ⟨4598, 36, 3, 0xe750bb604ba00030e7501910e760bb804bb00030e7601900e770bb704ba00030e7701900e770bb704ba00030e7701900e780bb704b900030e7801900e7a0bb704b800030e7a018f0e7a0bb704b800030e7a018f0e7a0bb704b800030e7a018f0e7a0bb804b900030e7a018e0e7b0bb804b900030e7b018e0e7c0bb704b800030e7c018e0e7c0bb604b700030e7c018e0e7d0bb804b800030e7d018d0e7d0bb804b800030e7d018d0e7e0bb704b700030e7e018d0e7e0bb804b700030e7e018c0e7f0bb804b700030e7f018c0e7f0bb704b500030e7f018c0e800bb804b600030e80018b0e800bb804b600030e80018b0e810bb704b500030e81018b0e810bb704b500030e81018b0e820bb804b500030e82018a0e830bb804b500030e83018a0e830bb704b300030e83018a0e840bb804b400030e8401890e840bb804b400030e8401890e850bb704b200030e8501890e860bb704b200030e8601890e870bb804b300030e8701880e870bb704b200030e8701880e880bb704b200030e8801880e880bb804b200030e8801870e880bb804b200030e8801870e890bb704b100030e8901870e8a0bb604b000030e8a0187⟩

theorem packedK5J3W4598_checked : checkPackedProductPage 6382 5 3 packedK5J3W4598 = true := by
  decide +kernel

private theorem packedK5J3W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4598_checked hwLo hwHi

def packedK5J3W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xe610bb804c600030e61019b0e610bb704c500030e61019b0e620bb704c500030e62019b0e620bb804c500030e62019a0e630bb704c400030e63019a0e640bb604c300030e64019a0e640bb804c400030e6401990e650bb804c400030e6501990e650bb704c300030e6501990e660bb704c300030e6601990e670bb804c300030e6701980e680bb704c100030e6801980e680bb604c100030e6801980e690bb804c200030e6901970e690bb804c200030e6901970e690bb704c100030e6901970e6a0bb804c200030e6a01960e6a0bb804c100030e6a01960e6b0bb704c000030e6b01960e6c0bb604c000030e6c01960e6c0bb704c000030e6c01950e6d0bb704bf00030e6d01950e6d0bb704bf00030e6d01950e6e0bb804bf00030e6e01940e700bb704be00030e7001940e700bb704bd00030e7001940e700bb704bd00030e7001940e710bb804be00030e7101930e710bb704bd00030e7101930e720bb604bc00030e7201930e730bb704bc00030e7301920e730bb704bc00030e7301920e730bb704bc00030e7301920e740bb604bb00030e7401920e740bb804bc00030e7401910e750bb804bc00030e750191⟩

theorem packedK5J3W4634_checked : checkPackedProductPage 6382 5 3 packedK5J3W4634 = true := by
  decide +kernel

private theorem packedK5J3W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4634_checked hwLo hwHi

def packedK5J3W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xe4c0bb704d000030e4c01a60e4c0bb804d000030e4c01a50e4d0bb704cf00030e4d01a50e4e0bb704cf00030e4e01a50e4f0bb704ce00030e4f01a40e4f0bb704ce00030e4f01a40e4f0bb704ce00030e4f01a40e500bb804ce00030e5001a30e510bb804ce00030e5101a30e520bb604cc00030e5201a30e520bb604cc00030e5201a30e520bb804cd00030e5201a20e530bb804cd00030e5301a20e540bb604cb00030e5401a20e540bb704cc00030e5401a10e540bb704cc00030e5401a10e550bb704cb00030e5501a10e560bb704cb00030e5601a10e560bb804cb00030e5601a00e570bb804cb00030e5701a00e570bb704ca00030e5701a00e580bb804ca00030e58019f0e590bb704c900030e59019f0e590bb704c900030e59019f0e5b0bb604c800030e5b019f0e5b0bb804c900030e5b019e0e5b0bb704c800030e5b019e0e5b0bb704c800030e5b019e0e5c0bb804c800030e5c019d0e5e0bb704c700030e5e019d0e5e0bb704c700030e5e019d0e5e0bb504c500030e5e019d0e5e0bb704c600030e5e019c0e600bb704c600030e60019c0e610bb604c500030e61019c0e610bb804c600030e61019b⟩

theorem packedK5J3W4670_checked : checkPackedProductPage 6382 5 3 packedK5J3W4670 = true := by
  decide +kernel

private theorem packedK5J3W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4670_checked hwLo hwHi

def packedK5J3W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xe370bb704da00030e3701b00e380bb704da00030e3801b00e390bb804da00030e3901af0e390bb704d900030e3901af0e390bb704d900030e3901af0e3a0bb804da00030e3a01ae0e3a0bb704d800030e3a01ae0e3b0bb704d800030e3b01ae0e3c0bb704d800030e3c01ae0e3c0bb804d800030e3c01ad0e3e0bb604d600030e3e01ad0e3e0bb604d600030e3e01ad0e3e0bb804d700030e3e01ac0e3f0bb804d700030e3f01ac0e3f0bb804d700030e3f01ac0e400bb704d500030e4001ac0e400bb804d600030e4001ab0e420bb704d500030e4201ab0e420bb704d500030e4201ab0e420bb804d500030e4201aa0e420bb704d400030e4201aa0e430bb704d400030e4301aa0e440bb704d400030e4401aa0e440bb804d400030e4401a90e450bb804d400030e4501a90e450bb604d300030e4501a90e460bb704d300030e4601a80e470bb704d300030e4701a80e470bb704d200030e4701a80e480bb604d100030e4801a80e480bb804d200030e4801a70e490bb704d200030e4901a70e490bb704d100030e4901a70e4a0bb804d100030e4a01a60e4b0bb804d100030e4b01a60e4b0bb704d000030e4b01a6⟩

theorem packedK5J3W4706_checked : checkPackedProductPage 6382 5 3 packedK5J3W4706 = true := by
  decide +kernel

private theorem packedK5J3W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4706_checked hwLo hwHi

def packedK5J3W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xe230bb804e500030e2301ba0e230bb704e400030e2301ba0e240bb704e400030e2401ba0e240bb804e500030e2401b90e250bb704e300030e2501b90e250bb604e300030e2501b90e260bb604e200030e2601b90e260bb704e300030e2601b80e270bb704e200030e2701b80e270bb704e200030e2701b80e280bb804e200030e2801b70e290bb704e100030e2901b70e2a0bb704e100030e2a01b70e2a0bb704e000030e2a01b70e2a0bb804e100030e2a01b60e2b0bb804e100030e2b01b60e2b0bb704e000030e2b01b60e2c0bb804e100030e2c01b50e2d0bb704df00030e2d01b50e2d0bb704df00030e2d01b50e2e0bb704df00030e2e01b50e2e0bb804df00030e2e01b40e2f0bb704de00030e2f01b40e300bb704de00030e3001b40e300bb804de00030e3001b30e310bb804de00030e3101b30e320bb704dc00030e3201b30e320bb604dc00030e3201b30e320bb704dd00030e3201b20e330bb704dd00030e3301b20e340bb704dc00030e3401b20e340bb804dc00030e3401b10e350bb704db00030e3501b10e350bb704db00030e3501b10e360bb804db00030e3601b00e360bb804db00030e3601b0⟩

theorem packedK5J3W4742_checked : checkPackedProductPage 6382 5 3 packedK5J3W4742 = true := by
  decide +kernel

private theorem packedK5J3W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4742_checked hwLo hwHi

def packedK5J3W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xe0e0bb704ef00030e0e01c50e0e0bb804ef00030e0e01c40e0f0bb804ef00030e0f01c40e100bb704ed00030e1001c40e100bb604ed00030e1001c40e100bb804ee00030e1001c30e110bb704ed00030e1101c30e140bb504ea00030e1401c30e150bb604eb00030e1501c20e150bb604eb00030e1501c20e150bb604eb00030e1501c20e160bb604ea00030e1601c20e160bb604eb00030e1601c10e160bb604eb00030e1601c10e160bb604ea00030e1601c10e170bb704eb00030e1701c00e170bb704eb00030e1701c00e170bb704ea00030e1701c00e180bb704ea00030e1801c00e180bb804ea00030e1801bf0e190bb704e900030e1901bf0e1a0bb704e900030e1a01bf0e1a0bb804e900030e1a01be0e1b0bb804e900030e1b01be0e1b0bb704e800030e1b01be0e1c0bb604e700030e1c01be0e1c0bb704e800030e1c01bd0e1d0bb704e800030e1d01bd0e1f0bb604e600030e1f01bd0e1f0bb804e700030e1f01bc0e1f0bb804e700030e1f01bc0e200bb704e600030e2001bc0e200bb804e600030e2001bb0e210bb804e600030e2101bb0e210bb704e500030e2101bb0e220bb704e400030e2201bb⟩

theorem packedK5J3W4778_checked : checkPackedProductPage 6382 5 3 packedK5J3W4778 = true := by
  decide +kernel

private theorem packedK5J3W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4778_checked hwLo hwHi

def packedK5J3W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xdf90bb804fa00030df901cf0df90bb704f900030df901cf0dfa0bb704f800030dfa01cf0dfa0bb804f900030dfa01ce0dfb0bb704f900030dfb01ce0dfb0bb704f800030dfb01ce0dfc0bb804f800030dfc01cd0dfd0bb804f800030dfd01cd0dfd0bb704f700030dfd01cd0dfe0bb604f600030dfe01cd0dfe0bb804f700030dfe01cc0dff0bb804f700030dff01cc0e000bb704f600030e0001cc0e000bb704f500030e0001cb0e010bb704f500030e0101cb0e020bb704f500030e0201cb0e020bb604f500030e0201cb0e030bb704f400030e0301ca0e030bb704f400030e0301ca0e040bb704f400030e0401ca0e050bb804f400030e0501c90e050bb804f400030e0501c90e060bb604f200030e0601c90e070bb804f300030e0701c80e070bb804f300030e0701c80e070bb704f200030e0701c80e080bb604f100030e0801c80e080bb804f200030e0801c70e090bb804f200030e0901c70e0a0bb704f000030e0a01c70e0a0bb804f100030e0a01c60e0b0bb804f100030e0b01c60e0b0bb704f000030e0b01c60e0c0bb704f000030e0c01c60e0d0bb804f000030e0d01c50e0d0bb804f000030e0d01c5⟩

theorem packedK5J3W4814_checked : checkPackedProductPage 6382 5 3 packedK5J3W4814 = true := by
  decide +kernel

private theorem packedK5J3W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4814_checked hwLo hwHi

def packedK5J3W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xde50bb7050300030de501da0de50bb8050400030de501d90de50bb7050300030de501d90de60bb7050300030de601d90de60bb7050200030de601d80de70bb7050200030de701d80de80bb7050200030de801d80de80bb504ff00030de801d80de90bb7050000030de901d70de90bb6050000030de901d70dea0bb6050000030dea01d70dea0bb7050100030dea01d60dec0bb7050000030dec01d60dec0bb704ff00030dec01d60dec0bb8050000030dec01d50dec0bb8050000030dec01d50ded0bb8050000030ded01d50def0bb604fe00030def01d50def0bb704ff00030def01d40def0bb704ff00030def01d40df00bb704fe00030df001d40df00bb804ff00030df001d30df00bb804fe00030df001d30df10bb704fd00030df101d30df30bb604fc00030df301d30df30bb704fc00030df301d20df40bb704fc00030df401d20df40bb704fc00030df401d20df40bb804fc00030df401d10df40bb804fc00030df401d10df50bb704fb00030df501d10df60bb604fa00030df601d10df60bb704fb00030df601d00df70bb704fb00030df701d00df70bb704fa00030df701d00df80bb804fa00030df801cf⟩

theorem packedK5J3W4850_checked : checkPackedProductPage 6382 5 3 packedK5J3W4850 = true := by
  decide +kernel

private theorem packedK5J3W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4850_checked hwLo hwHi

def packedK5J3W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xdd00bb7050e00030dd001e40dd00bb7050e00030dd001e40dd00bb7050e00030dd001e30dd10bb6050b00030dd101e30dd20bb6050b00030dd201e30dd20bb6050b00030dd201e30dd20bb7050c00030dd201e20dd40bb7050b00030dd401e20dd40bb6050b00030dd401e20dd40bb8050c00030dd401e10dd50bb8050c00030dd501e10dd60bb6050a00030dd601e10dd60bb8050b00030dd601e00dd60bb8050b00030dd601e00dd70bb7050a00030dd701e00dd80bb6050900030dd801e00dd80bb8050a00030dd801df0dda0bb7050900030dda01df0dda0bb7050900030dda01df0dda0bb7050800030dda01de0ddb0bb7050800030ddb01de0ddb0bb7050800030ddb01de0ddc0bb7050800030ddc01de0ddc0bb8050800030ddc01dd0ddd0bb8050800030ddd01dd0ddd0bb7050700030ddd01dd0dde0bb8050800030dde01dc0dde0bb8050700030dde01dc0ddf0bb7050600030ddf01dc0de00bb7050600030de001dc0de00bb8050600030de001db0de10bb7050500030de101db0de20bb7050500030de201db0de20bb8050500030de201da0de30bb8050500030de301da0de50bb7050300030de501da⟩

theorem packedK5J3W4886_checked : checkPackedProductPage 6382 5 3 packedK5J3W4886 = true := by
  decide +kernel

private theorem packedK5J3W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4886_checked hwLo hwHi

def packedK5J3W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xdc80bb9051300030dc801e70dc80bb8051300030dc801e70dc90bb8051200030dc901e70dca0bb7051100030dca01e70dca0bb7051100030dca01e70dca0bb8051100030dca01e60dcb0bb8051100030dcb01e60dcb0bb7051000030dcb01e60dcc0bb8051000030dcc01e50dcd0bb8051000030dcd01e50dcd0bb7050f00030dcd01e50dce0bb7050f00030dce01e50dcf0bb7050e00030dcf01e4⟩

theorem packedK5J3W4922_checked : checkPackedProductPage 6382 5 3 packedK5J3W4922 = true := by
  decide +kernel

private theorem packedK5J3W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4922_checked hwLo hwHi

theorem product_rows_k5_j3_covered6382 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 3 row = true := by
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
  ⟨4598, 36, 3, 0xe750bfa04e700030e7501910e760bfb04e800030e7601900e770bfb04e700030e7701900e770bfb04e700030e7701900e780bfa04e600030e7801900e7a0bfa04e500030e7a018f0e7a0bfa04e500030e7a018f0e7a0bfa04e500030e7a018f0e7a0bfb04e600030e7a018e0e7b0bfb04e600030e7b018e0e7c0bfb04e500030e7c018e0e7c0bfa04e400030e7c018e0e7d0bfb04e500030e7d018d0e7d0bfb04e500030e7d018d0e7e0bfb04e400030e7e018d0e7e0bfb04e400030e7e018c0e7f0bfb04e400030e7f018c0e7f0bfa04e200030e7f018c0e800bfb04e300030e80018b0e800bfb04e300030e80018b0e810bfb04e200030e81018b0e810bfb04e200030e81018b0e820bfb04e200030e82018a0e830bfb04e200030e83018a0e830bfa04e000030e83018a0e840bfb04e100030e8401890e840bfb04e100030e8401890e850bfa04df00030e8501890e860bfa04df00030e8601890e870bfb04e000030e8701880e870bfb04df00030e8701880e880bfa04df00030e8801880e880bfb04df00030e8801870e880bfb04df00030e8801870e890bfa04de00030e8901870e8a0bfa04dd00030e8a0187⟩

theorem packedK5J4W4598_checked : checkPackedProductPage 6382 5 4 packedK5J4W4598 = true := by
  decide +kernel

private theorem packedK5J4W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4598_checked hwLo hwHi

def packedK5J4W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xe610bfb04f300030e61019b0e610bfb04f200030e61019b0e620bfb04f200030e62019b0e620bfb04f200030e62019a0e630bfb04f100030e63019a0e640bfa04f000030e64019a0e640bfb04f100030e6401990e650bfb04f100030e6501990e650bfa04f000030e6501990e660bfa04f000030e6601990e670bfb04f000030e6701980e680bfa04ee00030e6801980e680bfa04ee00030e6801980e690bfb04ef00030e6901970e690bfb04ef00030e6901970e690bfa04ee00030e6901970e6a0bfc04ef00030e6a01960e6a0bfb04ee00030e6a01960e6b0bfb04ed00030e6b01960e6c0bfa04ed00030e6c01960e6c0bfb04ed00030e6c01950e6d0bfb04ec00030e6d01950e6d0bfa04ec00030e6d01950e6e0bfb04ec00030e6e01940e700bfa04eb00030e7001940e700bfa04ea00030e7001940e700bfa04ea00030e7001940e710bfb04eb00030e7101930e710bfb04ea00030e7101930e720bfa04e900030e7201930e730bfb04e900030e7301920e730bfa04e900030e7301920e730bfa04e900030e7301920e740bfa04e800030e7401920e740bfb04e900030e7401910e750bfb04e900030e750191⟩

theorem packedK5J4W4634_checked : checkPackedProductPage 6382 5 4 packedK5J4W4634 = true := by
  decide +kernel

private theorem packedK5J4W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4634_checked hwLo hwHi

def packedK5J4W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xe4c0bfa04fd00030e4c01a60e4c0bfb04fd00030e4c01a50e4d0bfb04fc00030e4d01a50e4e0bfa04fc00030e4e01a50e4f0bfa04fb00030e4f01a40e4f0bfa04fb00030e4f01a40e4f0bfa04fb00030e4f01a40e500bfb04fb00030e5001a30e510bfb04fb00030e5101a30e520bfa04f900030e5201a30e520bfa04f900030e5201a30e520bfb04fa00030e5201a20e530bfb04fa00030e5301a20e540bfa04f800030e5401a20e540bfb04f900030e5401a10e540bfb04f900030e5401a10e550bfb04f800030e5501a10e560bfb04f800030e5601a10e560bfb04f800030e5601a00e570bfb04f800030e5701a00e570bfb04f700030e5701a00e580bfb04f700030e58019f0e590bfb04f600030e59019f0e590bfb04f600030e59019f0e5b0bfa04f500030e5b019f0e5b0bfb04f600030e5b019e0e5b0bfb04f500030e5b019e0e5b0bfb04f500030e5b019e0e5c0bfb04f500030e5c019d0e5e0bfb04f400030e5e019d0e5e0bfa04f400030e5e019d0e5e0bf904f200030e5e019d0e5e0bfb04f300030e5e019c0e600bfb04f300030e60019c0e610bfa04f200030e61019c0e610bfb04f300030e61019b⟩

theorem packedK5J4W4670_checked : checkPackedProductPage 6382 5 4 packedK5J4W4670 = true := by
  decide +kernel

private theorem packedK5J4W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4670_checked hwLo hwHi

def packedK5J4W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xe370bfa050700030e3701b00e380bfa050700030e3801b00e390bfb050700030e3901af0e390bfb050600030e3901af0e390bfb050600030e3901af0e3a0bfc050700030e3a01ae0e3a0bfb050500030e3a01ae0e3b0bfb050500030e3b01ae0e3c0bfb050500030e3c01ae0e3c0bfb050500030e3c01ad0e3e0bfa050300030e3e01ad0e3e0bfa050300030e3e01ad0e3e0bfb050400030e3e01ac0e3f0bfb050400030e3f01ac0e3f0bfb050400030e3f01ac0e400bfa050200030e4001ac0e400bfb050300030e4001ab0e420bfa050200030e4201ab0e420bfa050200030e4201ab0e420bfb050200030e4201aa0e420bfb050100030e4201aa0e430bfb050100030e4301aa0e440bfb050100030e4401aa0e440bfb050100030e4401a90e450bfb050100030e4501a90e450bfa050000030e4501a90e460bfb050000030e4601a80e470bfb050000030e4701a80e470bfb04ff00030e4701a80e480bf904fe00030e4801a80e480bfb04ff00030e4801a70e490bfb04ff00030e4901a70e490bfa04fe00030e4901a70e4a0bfb04fe00030e4a01a60e4b0bfb04fe00030e4b01a60e4b0bfa04fd00030e4b01a6⟩

theorem packedK5J4W4706_checked : checkPackedProductPage 6382 5 4 packedK5J4W4706 = true := by
  decide +kernel

private theorem packedK5J4W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4706_checked hwLo hwHi

def packedK5J4W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xe230bfb051200030e2301ba0e230bfb051100030e2301ba0e240bfb051100030e2401ba0e240bfc051200030e2401b90e250bfb051000030e2501b90e250bfb051000030e2501b90e260bfa050f00030e2601b90e260bfb051000030e2601b80e270bfb050f00030e2701b80e270bfa050f00030e2701b80e280bfb050f00030e2801b70e290bfa050e00030e2901b70e2a0bfa050e00030e2a01b70e2a0bfa050d00030e2a01b70e2a0bfb050e00030e2a01b60e2b0bfb050e00030e2b01b60e2b0bfb050d00030e2b01b60e2c0bfc050e00030e2c01b50e2d0bfb050c00030e2d01b50e2d0bf9050c00030e2d01b50e2e0bf9050c00030e2e01b50e2e0bfa050c00030e2e01b40e2f0bfa050b00030e2f01b40e300bfa050b00030e3001b40e300bfb050b00030e3001b30e310bfb050b00030e3101b30e320bfa050900030e3201b30e320bfa050900030e3201b30e320bfb050a00030e3201b20e330bfb050a00030e3301b20e340bfb050900030e3401b20e340bfb050900030e3401b10e350bfb050800030e3501b10e350bfb050800030e3501b10e360bfb050800030e3601b00e360bfb050800030e3601b0⟩

theorem packedK5J4W4742_checked : checkPackedProductPage 6382 5 4 packedK5J4W4742 = true := by
  decide +kernel

private theorem packedK5J4W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4742_checked hwLo hwHi

def packedK5J4W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xe0e0bfb051c00030e0e01c50e0e0bfb051c00030e0e01c40e0f0bfb051c00030e0f01c40e100bfa051a00030e1001c40e100bfa051a00030e1001c40e100bfb051b00030e1001c30e110bfa051a00030e1101c30e140bf9051700030e1401c30e150bfa051800030e1501c20e150bfa051800030e1501c20e150bfa051800030e1501c20e160bf9051700030e1601c20e160bfb051800030e1601c10e160bfb051800030e1601c10e160bfa051700030e1601c10e170bfb051800030e1701c00e170bfb051800030e1701c00e170bfa051700030e1701c00e180bfa051700030e1801c00e180bfb051700030e1801bf0e190bfb051600030e1901bf0e1a0bfb051600030e1a01bf0e1a0bfb051600030e1a01be0e1b0bfb051600030e1b01be0e1b0bfb051500030e1b01be0e1c0bfa051400030e1c01be0e1c0bfb051500030e1c01bd0e1d0bfb051500030e1d01bd0e1f0bfa051300030e1f01bd0e1f0bfb051400030e1f01bc0e1f0bfb051400030e1f01bc0e200bfb051300030e2001bc0e200bfb051300030e2001bb0e210bfb051300030e2101bb0e210bfb051200030e2101bb0e220bfa051100030e2201bb⟩

theorem packedK5J4W4778_checked : checkPackedProductPage 6382 5 4 packedK5J4W4778 = true := by
  decide +kernel

private theorem packedK5J4W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4778_checked hwLo hwHi

def packedK5J4W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xdf90bfb052700030df901cf0df90bfa052600030df901cf0dfa0bfa052500030dfa01cf0dfa0bfb052600030dfa01ce0dfb0bfb052600030dfb01ce0dfb0bfb052500030dfb01ce0dfc0bfb052500030dfc01cd0dfd0bfb052500030dfd01cd0dfd0bfb052400030dfd01cd0dfe0bfa052300030dfe01cd0dfe0bfb052400030dfe01cc0dff0bfb052400030dff01cc0e000bfa052300030e0001cc0e000bfb052200030e0001cb0e010bfb052200030e0101cb0e020bfb052200030e0201cb0e020bfa052200030e0201cb0e030bfb052100030e0301ca0e030bfb052100030e0301ca0e040bfb052100030e0401ca0e050bfb052100030e0501c90e050bfa052100030e0501c90e060bfa051f00030e0601c90e070bfb052000030e0701c80e070bfb052000030e0701c80e070bfb051f00030e0701c80e080bfa051e00030e0801c80e080bfb051f00030e0801c70e090bfb051f00030e0901c70e0a0bfa051d00030e0a01c70e0a0bfb051e00030e0a01c60e0b0bfb051e00030e0b01c60e0b0bfa051d00030e0b01c60e0c0bfa051d00030e0c01c60e0d0bfb051d00030e0d01c50e0d0bfb051d00030e0d01c5⟩

theorem packedK5J4W4814_checked : checkPackedProductPage 6382 5 4 packedK5J4W4814 = true := by
  decide +kernel

private theorem packedK5J4W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4814_checked hwLo hwHi

def packedK5J4W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xde50bfa053000030de501da0de50bfb053100030de501d90de50bfa053000030de501d90de60bfa053000030de601d90de60bfb052f00030de601d80de70bfb052f00030de701d80de80bfa052f00030de801d80de80bf9052c00030de801d80de90bfa052d00030de901d70de90bfa052d00030de901d70dea0bfa052d00030dea01d70dea0bfb052e00030dea01d60dec0bfb052d00030dec01d60dec0bfa052c00030dec01d60dec0bfb052d00030dec01d50dec0bfb052d00030dec01d50ded0bfb052d00030ded01d50def0bfa052b00030def01d50def0bfb052c00030def01d40def0bfb052c00030def01d40df00bfb052b00030df001d40df00bfc052c00030df001d30df00bfb052b00030df001d30df10bfa052a00030df101d30df30bfa052900030df301d30df30bfb052900030df301d20df40bfb052900030df401d20df40bfb052900030df401d20df40bfb052900030df401d10df40bfb052900030df401d10df50bfa052800030df501d10df60bfa052700030df601d10df60bfb052800030df601d00df70bfb052800030df701d00df70bfb052700030df701d00df80bfb052700030df801cf⟩

theorem packedK5J4W4850_checked : checkPackedProductPage 6382 5 4 packedK5J4W4850 = true := by
  decide +kernel

private theorem packedK5J4W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4850_checked hwLo hwHi

def packedK5J4W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xdd00bfb053b00030dd001e40dd00bfa053b00030dd001e40dd00bfb053b00030dd001e30dd10bfa053800030dd101e30dd20bfa053800030dd201e30dd20bfa053800030dd201e30dd20bfb053900030dd201e20dd40bfa053800030dd401e20dd40bfa053800030dd401e20dd40bfb053900030dd401e10dd50bfb053900030dd501e10dd60bfa053700030dd601e10dd60bfb053800030dd601e00dd60bfb053800030dd601e00dd70bfb053700030dd701e00dd80bfa053600030dd801e00dd80bfb053700030dd801df0dda0bfb053600030dda01df0dda0bfa053600030dda01df0dda0bfa053500030dda01de0ddb0bfa053500030ddb01de0ddb0bfa053500030ddb01de0ddc0bfa053500030ddc01de0ddc0bfb053500030ddc01dd0ddd0bfb053500030ddd01dd0ddd0bfa053400030ddd01dd0dde0bfb053500030dde01dc0dde0bfb053400030dde01dc0ddf0bfa053300030ddf01dc0de00bfa053300030de001dc0de00bfb053300030de001db0de10bfb053200030de101db0de20bfa053200030de201db0de20bfb053200030de201da0de30bfb053200030de301da0de50bfa053000030de501da⟩

theorem packedK5J4W4886_checked : checkPackedProductPage 6382 5 4 packedK5J4W4886 = true := by
  decide +kernel

private theorem packedK5J4W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4886_checked hwLo hwHi

def packedK5J4W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xdc80bfc054000030dc801e70dc80bfc054000030dc801e70dc90bfb053f00030dc901e70dca0bfb053e00030dca01e70dca0bfb053e00030dca01e70dca0bfb053e00030dca01e60dcb0bfb053e00030dcb01e60dcb0bfa053d00030dcb01e60dcc0bfb053d00030dcc01e50dcd0bfb053d00030dcd01e50dcd0bfb053c00030dcd01e50dce0bfa053c00030dce01e50dcf0bfb053b00030dcf01e4⟩

theorem packedK5J4W4922_checked : checkPackedProductPage 6382 5 4 packedK5J4W4922 = true := by
  decide +kernel

private theorem packedK5J4W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4922_checked hwLo hwHi

theorem product_rows_k5_j4_covered6382 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6382 5 4 row = true := by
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

end OMA.Erdos1052Z11ProductTerminalRows6382
