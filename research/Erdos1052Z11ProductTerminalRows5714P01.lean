import Erdos1052Z11PackedProductTerminalPages

namespace OMA.Erdos1052Z11ProductTerminalRows5714

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11PackedProductTerminalPages

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

def packedK1J0W4067 : PackedProductTerminalPage :=
  ⟨4067, 36, 3, 0xd0d0bae04fa00030d0d00f70d0d0bae04fa00030d0d00f70d0e0bae04fa00030d0e00f70d0f0baf04f900030d0f00f60d0f0baf04f900030d0f00f60d100bae04f800030d1000f60d100baf04f900030d1000f50d110baf04f900030d1100f50d110bae04f800030d1100f50d120bae04f600030d1200f50d130baf04f700030d1300f40d130bae04f700030d1300f40d140bae04f700030d1400f40d140bb004f800030d1400f30d150baf04f600030d1500f30d160baf04f600030d1600f30d160bae04f400030d1600f30d160baf04f500030d1600f20d170baf04f500030d1700f20d180bae04f500030d1800f20d180baf04f500030d1800f10d190baf04f500030d1900f10d190bae04f300030d1900f10d1a0bae04f300030d1a00f10d1b0baf04f400030d1b00f00d1b0bae04f300030d1b00f00d1c0bae04f300030d1c00f00d1c0baf04f300030d1c00ef0d1d0baf04f200030d1d00ef0d1e0baf04f200030d1e00ef0d1e0bae04f100030d1e00ef0d1f0baf04f200030d1f00ee0d1f0baf04f100030d1f00ee0d1f0bae04f100030d1f00ee0d200baf04f200030d2000ed0d210baf04f100030d2100ed⟩

theorem packedK1J0W4067_checked : checkPackedProductPage 5714 1 0 packedK1J0W4067 = true := by
  decide +kernel

private theorem packedK1J0W4067_covered {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4103) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4067_checked hwLo hwHi

def packedK1J0W4103 : PackedProductTerminalPage :=
  ⟨4103, 36, 3, 0xcf90bad050300030cf901020cfa0baf050400030cfa01010cfa0baf050400030cfa01010cfa0bae050300030cfa01010cfb0baf050300030cfb01000cfb0baf050300030cfb01000cfb0baf050300030cfb01000cfc0bae050200030cfc01000cfd0baf050300030cfd00ff0cfd0baf050300030cfd00ff0cfe0bae050100030cfe00ff0cfe0baf050200030cfe00fe0cff0baf050200030cff00fe0cff0baf050100030cff00fe0d020bad04ff00030d0200fe0d020baf050000030d0200fd0d020baf050000030d0200fd0d020bae04ff00030d0200fd0d030baf050000030d0300fc0d030baf050000030d0300fc0d030baf04ff00030d0300fc0d040bae04fe00030d0400fc0d050baf04ff00030d0500fb0d050baf04fe00030d0500fb0d050baf04fe00030d0500fb0d060baf04fe00030d0600fa0d070baf04fe00030d0700fa0d070bae04fd00030d0700fa0d080bae04fc00030d0800fa0d080baf04fd00030d0800f90d090bae04fc00030d0900f90d0a0bae04fc00030d0a00f90d0a0baf04fc00030d0a00f80d0b0baf04fc00030d0b00f80d0c0bae04fb00030d0c00f80d0c0baf04fb00030d0c00f7⟩

theorem packedK1J0W4103_checked : checkPackedProductPage 5714 1 0 packedK1J0W4103 = true := by
  decide +kernel

private theorem packedK1J0W4103_covered {w : ℕ} (hwLo : 4103 ≤ w) (hwHi : w < 4139) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4103_checked hwLo hwHi

def packedK1J0W4139 : PackedProductTerminalPage :=
  ⟨4139, 36, 3, 0xce40bae050f00030ce4010c0ce40bae050e00030ce4010c0ce50baf050f00030ce5010b0ce50baf050f00030ce5010b0ce50baf050e00030ce5010b0ce60baf050e00030ce6010b0ce60baf050e00030ce6010a0ce70bae050b00030ce7010a0ce70bad050b00030ce7010a0ce80baf050c00030ce801090ce90bae050c00030ce901090cea0bae050c00030cea01090cea0bae050c00030cea01090cec0baf050b00030cec01080cec0bae050a00030cec01080cec0bae050a00030cec01080cec0baf050b00030cec01070ced0baf050b00030ced01070cee0baf050a00030cee01070cee0bae050a00030cee01070cee0baf050a00030cee01060cef0baf050a00030cef01060cf00bae050900030cf001060cf00baf050900030cf001050cf10baf050900030cf101050cf10baf050800030cf101050cf20bad050500030cf201050cf20bae050600030cf201040cf30bae050600030cf301040cf40bae050600030cf401040cf40baf050700030cf401030cf50baf050600030cf501030cf50bae050600030cf501030cf60baf050600030cf601020cf70baf050600030cf701020cf90bae050300030cf90102⟩

theorem packedK1J0W4139_checked : checkPackedProductPage 5714 1 0 packedK1J0W4139 = true := by
  decide +kernel

private theorem packedK1J0W4139_covered {w : ℕ} (hwLo : 4139 ≤ w) (hwHi : w < 4175) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4139_checked hwLo hwHi

def packedK1J0W4175 : PackedProductTerminalPage :=
  ⟨4175, 21, 3, 0xcd70baf051600030cd701120cd70bae051500030cd701120cd80bae051500030cd801120cd80baf051500030cd801110cd90baf051400030cd901110cda0bae051400030cda01110cdb0baf051400030cdb01100cdb0baf051400030cdb01100cdb0bae051300030cdb01100cdc0bb0051400030cdc010f0cdc0baf051300030cdc010f0cdd0bae051200030cdd010f0cdf0bae051100030cdf010f0cdf0baf051200030cdf010e0cdf0baf051100030cdf010e0cdf0bae051100030cdf010e0ce10baf051100030ce1010d0ce10baf051000030ce1010d0ce10baf051000030ce1010d0ce20baf051000030ce2010d0ce20baf051000030ce2010c⟩

theorem packedK1J0W4175_checked : checkPackedProductPage 5714 1 0 packedK1J0W4175 = true := by
  decide +kernel

private theorem packedK1J0W4175_covered {w : ℕ} (hwLo : 4175 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4175_checked hwLo hwHi

theorem product_rows_k1_j0_covered5714 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 1 0 row = true := by
  by_cases hBefore4103 : w < 4103
  · exact packedK1J0W4067_covered hwLo hBefore4103
  by_cases hBefore4139 : w < 4139
  · exact packedK1J0W4103_covered (Nat.le_of_not_gt hBefore4103) hBefore4139
  by_cases hBefore4175 : w < 4175
  · exact packedK1J0W4139_covered (Nat.le_of_not_gt hBefore4139) hBefore4175
  exact packedK1J0W4175_covered (Nat.le_of_not_gt hBefore4175) hwHi

def packedK2J0W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xcc20b2b04c800030cc2011c0cc30b2b04c800030cc3011c0cc30b2b04c800030cc3011c0cc40b2b04c700030cc4011c0cc40b2b04c700030cc4011b0cc50b2b04c600030cc5011b0cc50b2b04c600030cc5011b0cc60b2a04c700030cc6011a0cc70b2a04c600030cc7011a0cc70b2a04c500030cc7011a0cc80b2a04c500030cc8011a0cc80b2b04c500030cc801190cc90b2b04c400030cc901190cc90b2b04c400030cc901190cca0b2c04c500030cca01180ccb0b2b04c400030ccb01180ccb0b2b04c300030ccb01180ccd0b2a04c200030ccd01180ccd0b2b04c300030ccd01170ccd0b2b04c200030ccd01170cce0b2a04c200030cce01170ccf0b2b04c200030ccf01160ccf0b2b04c100030ccf01160cd00b2a04c000030cd001160cd00b2a04c000030cd001160cd00b2b04c000030cd001150cd10b2b04c000030cd101150cd20b2a04bf00030cd201150cd30b2b04c000030cd301140cd30b2b04bf00030cd301140cd30b2b04bf00030cd301140cd40b2a04be00030cd401140cd40b2b04bf00030cd401130cd50b2b04be00030cd501130cd50b2b04be00030cd501130cd60b2c04bf00030cd60112⟩

theorem packedK2J0W4196_checked : checkPackedProductPage 5714 2 0 packedK2J0W4196 = true := by
  decide +kernel

private theorem packedK2J0W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4196_checked hwLo hwHi

def packedK2J0W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xcad0b2a04d200030cad01270cae0b2a04d200030cae01270caf0b2b04d200030caf01260caf0b2a04d100030caf01260cb00b2a04d100030cb001260cb00b2b04d100030cb001250cb10b2b04d100030cb101250cb10b2a04cf00030cb101250cb20b2a04cf00030cb201250cb20b2b04d000030cb201240cb30b2b04d000030cb301240cb30b2a04cf00030cb301240cb40b2b04cf00030cb401230cb50b2b04cf00030cb501230cb50b2a04ce00030cb501230cb60b2a04ce00030cb601230cb70b2b04ce00030cb701220cb70b2a04cd00030cb701220cb90b2a04cc00030cb901220cb90b2b04cd00030cb901210cb90b2b04cc00030cb901210cba0b2b04cc00030cba01210cba0b2a04cc00030cba01210cbb0b2b04cb00030cbb01200cbb0b2b04cb00030cbb01200cbb0b2b04cb00030cbb01200cbc0b2c04cc00030cbc011f0cbd0b2b04ca00030cbd011f0cbe0b2a04c900030cbe011f0cbf0b2a04c900030cbf011f0cbf0b2b04c900030cbf011e0cbf0b2b04c900030cbf011e0cc00b2b04c900030cc0011e0cc10b2b04c900030cc1011d0cc10b2b04c900030cc1011d0cc10b2b04c800030cc1011d⟩

theorem packedK2J0W4232_checked : checkPackedProductPage 5714 2 0 packedK2J0W4232 = true := by
  decide +kernel

private theorem packedK2J0W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4232_checked hwLo hwHi

def packedK2J0W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xc990b2b04dd00030c9901310c990b2a04dc00030c9901310c9a0b2a04dc00030c9a01310c9a0b2b04dc00030c9a01300c9b0b2b04dc00030c9b01300c9d0b2a04da00030c9d01300c9d0b2a04da00030c9d01300c9d0b2b04da00030c9d012f0c9e0b2a04da00030c9e012f0c9e0b2a04d900030c9e012f0c9e0b2b04da00030c9e012e0c9f0b2a04d900030c9f012e0c9f0b2a04d900030c9f012e0ca10b2a04d800030ca1012e0ca10b2b04d900030ca1012d0ca10b2a04d800030ca1012d0ca20b2a04d800030ca2012d0ca30b2b04d800030ca3012c0ca30b2b04d800030ca3012c0ca30b2b04d700030ca3012c0ca40b2a04d700030ca4012c0ca40b2b04d700030ca4012b0ca50b2b04d700030ca5012b0ca60b2a04d600030ca6012b0ca60b2b04d600030ca6012a0ca70b2b04d600030ca7012a0ca80b2b04d500030ca8012a0ca80b2a04d500030ca8012a0ca80b2b04d500030ca801290ca90b2a04d400030ca901290ca90b2a04d400030ca901290caa0b2b04d400030caa01280cab0b2b04d400030cab01280cab0b2b04d300030cab01280cad0b2b04d300030cad01270cad0b2b04d200030cad0127⟩

theorem packedK2J0W4268_checked : checkPackedProductPage 5714 2 0 packedK2J0W4268 = true := by
  decide +kernel

private theorem packedK2J0W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4268_checked hwLo hwHi

def packedK2J0W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xc8f0b2b04e200030c8f01360c8f0b2b04e200030c8f01360c8f0b2a04e100030c8f01360c900b2b04e100030c9001350c910b2b04e000030c9101350c910b2a04e000030c9101350c920b2b04e000030c9201340c920b2b04e000030c9201340c930b2b04df00030c9301340c940b2b04df00030c9401340c940b2b04df00030c9401330c950b2b04df00030c9501330c960b2a04dd00030c9601330c960b2b04de00030c9601320c960b2b04de00030c9601320c970b2a04dd00030c9701320c980b2a04dd00030c980132⟩

theorem packedK2J0W4304_checked : checkPackedProductPage 5714 2 0 packedK2J0W4304 = true := by
  decide +kernel

private theorem packedK2J0W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4304_checked hwLo hwHi

theorem product_rows_k2_j0_covered5714 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 0 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J0W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J0W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J0W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J0W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK2J1W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xcc20b6e04f500030cc2011c0cc30b6e04f500030cc3011c0cc30b6e04f500030cc3011c0cc40b6e04f400030cc4011c0cc40b6f04f400030cc4011b0cc50b6e04f300030cc5011b0cc50b6e04f300030cc5011b0cc60b6f04f400030cc6011a0cc70b6f04f300030cc7011a0cc70b6e04f200030cc7011a0cc80b6e04f200030cc8011a0cc80b6e04f200030cc801190cc90b6e04f100030cc901190cc90b6e04f100030cc901190cca0b6f04f200030cca01180ccb0b6f04f100030ccb01180ccb0b6e04f000030ccb01180ccd0b6e04ef00030ccd01180ccd0b6f04f000030ccd01170ccd0b6e04ef00030ccd01170cce0b6d04ef00030cce01170ccf0b6e04ef00030ccf01160ccf0b6e04ee00030ccf01160cd00b6d04ed00030cd001160cd00b6d04ed00030cd001160cd00b6e04ed00030cd001150cd10b6e04ed00030cd101150cd20b6d04ec00030cd201150cd30b6f04ed00030cd301140cd30b6e04ec00030cd301140cd30b6e04ec00030cd301140cd40b6d04eb00030cd401140cd40b6f04ec00030cd401130cd50b6e04eb00030cd501130cd50b6e04eb00030cd501130cd60b6f04ec00030cd60112⟩

theorem packedK2J1W4196_checked : checkPackedProductPage 5714 2 1 packedK2J1W4196 = true := by
  decide +kernel

private theorem packedK2J1W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4196_checked hwLo hwHi

def packedK2J1W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xcad0b6e04ff00030cad01270cae0b6e04ff00030cae01270caf0b6f04ff00030caf01260caf0b6e04fe00030caf01260cb00b6e04fe00030cb001260cb00b6f04fe00030cb001250cb10b6f04fe00030cb101250cb10b6e04fc00030cb101250cb20b6e04fc00030cb201250cb20b6f04fd00030cb201240cb30b6f04fd00030cb301240cb30b6e04fc00030cb301240cb40b6f04fc00030cb401230cb50b6f04fc00030cb501230cb50b6e04fb00030cb501230cb60b6e04fb00030cb601230cb70b6f04fb00030cb701220cb70b6e04fa00030cb701220cb90b6e04f900030cb901220cb90b6f04fa00030cb901210cb90b6e04f900030cb901210cba0b6e04f900030cba01210cba0b6e04f900030cba01210cbb0b6e04f800030cbb01200cbb0b6e04f800030cbb01200cbb0b6e04f800030cbb01200cbc0b6f04f900030cbc011f0cbd0b6e04f700030cbd011f0cbe0b6e04f600030cbe011f0cbf0b6d04f600030cbf011f0cbf0b6e04f600030cbf011e0cbf0b6e04f600030cbf011e0cc00b6e04f600030cc0011e0cc10b6f04f600030cc1011d0cc10b6f04f600030cc1011d0cc10b6d04f500030cc1011d⟩

theorem packedK2J1W4232_checked : checkPackedProductPage 5714 2 1 packedK2J1W4232 = true := by
  decide +kernel

private theorem packedK2J1W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4232_checked hwLo hwHi

def packedK2J1W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xc990b6f050a00030c9901310c990b6e050900030c9901310c9a0b6e050900030c9a01310c9a0b6f050900030c9a01300c9b0b6f050900030c9b01300c9d0b6e050700030c9d01300c9d0b6d050700030c9d01300c9d0b6e050700030c9d012f0c9e0b6e050700030c9e012f0c9e0b6e050600030c9e012f0c9e0b6e050700030c9e012e0c9f0b6e050600030c9f012e0c9f0b6e050600030c9f012e0ca10b6d050500030ca1012e0ca10b6f050600030ca1012d0ca10b6e050500030ca1012d0ca20b6e050500030ca2012d0ca30b6f050500030ca3012c0ca30b6e050500030ca3012c0ca30b6e050400030ca3012c0ca40b6e050400030ca4012c0ca40b6f050400030ca4012b0ca50b6e050400030ca5012b0ca60b6e050300030ca6012b0ca60b6f050300030ca6012a0ca70b6f050300030ca7012a0ca80b6d050200030ca8012a0ca80b6d050200030ca8012a0ca80b6e050200030ca801290ca90b6e050100030ca901290ca90b6e050100030ca901290caa0b6f050100030caa01280cab0b6f050100030cab01280cab0b6e050000030cab01280cad0b6f050000030cad01270cad0b6e04ff00030cad0127⟩

theorem packedK2J1W4268_checked : checkPackedProductPage 5714 2 1 packedK2J1W4268 = true := by
  decide +kernel

private theorem packedK2J1W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4268_checked hwLo hwHi

def packedK2J1W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xc8f0b6f050f00030c8f01360c8f0b6f050f00030c8f01360c8f0b6e050e00030c8f01360c900b6f050e00030c9001350c910b6e050d00030c9101350c910b6e050d00030c9101350c920b6f050d00030c9201340c920b6f050d00030c9201340c930b6e050c00030c9301340c940b6e050c00030c9401340c940b6f050c00030c9401330c950b6f050c00030c9501330c960b6e050a00030c9601330c960b6f050b00030c9601320c960b6f050b00030c9601320c970b6e050a00030c9701320c980b6e050a00030c980132⟩

theorem packedK2J1W4304_checked : checkPackedProductPage 5714 2 1 packedK2J1W4304 = true := by
  decide +kernel

private theorem packedK2J1W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4304_checked hwLo hwHi

theorem product_rows_k2_j1_covered5714 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 2 1 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J1W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J1W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J1W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J1W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK3J0W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xc7a0aea04c000030c7a01410c7a0aec04c100030c7a01400c7b0aeb04c100030c7b01400c7b0aeb04c100030c7b01400c7c0aec04c100030c7c013f0c7c0aec04c100030c7c013f0c7d0aec04c000030c7d013f0c7e0aeb04bf00030c7e013f0c7f0aec04c000030c7f013e0c7f0aec04bf00030c7f013e0c800aec04bf00030c80013e0c800aec04bf00030c80013d0c810aec04bf00030c81013d0c810aeb04be00030c81013d0c820aeb04bd00030c82013d0c820aec04be00030c82013c0c830aeb04bd00030c83013c0c840aeb04bd00030c84013c0c840aec04be00030c84013b0c850aec04bd00030c85013b0c850aeb04bc00030c85013b0c860aeb04bc00030c86013b0c860aec04bc00030c86013a0c870aec04bb00030c87013a0c870aeb04bb00030c87013a0c880aec04bb00030c8801390c890aec04bb00030c8901390c890aec04ba00030c8901390c8a0aeb04ba00030c8a01390c8b0aec04ba00030c8b01380c8b0aec04ba00030c8b01380c8b0aeb04b900030c8b01380c8c0aed04ba00030c8c01370c8d0aec04b900030c8d01370c8d0aeb04b800030c8d01370c8e0aeb04b700030c8e0137⟩

theorem packedK3J0W4321_checked : checkPackedProductPage 5714 3 0 packedK3J0W4321 = true := by
  decide +kernel

private theorem packedK3J0W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4321_checked hwLo hwHi

def packedK3J0W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xc650aec04cc00030c65014b0c660aec04cc00030c66014b0c660aec04cc00030c66014a0c660aec04cb00030c66014a0c670aec04cb00030c67014a0c680aeb04ca00030c68014a0c690aec04cb00030c6901490c690aec04cb00030c6901490c6a0aeb04c900030c6a01490c6b0aec04ca00030c6b01480c6b0aec04ca00030c6b01480c6b0aec04c900030c6b01480c6d0aea04c700030c6d01480c6e0aec04c800030c6e01470c6e0aec04c800030c6e01470c6e0aec04c800030c6e01470c6f0aec04c800030c6f01460c6f0aec04c700030c6f01460c6f0aec04c700030c6f01460c700aeb04c700030c7001460c700aec04c700030c7001450c720aeb04c500030c7201450c720aeb04c500030c7201450c730aec04c600030c7301440c730aec04c600030c7301440c730aeb04c500030c7301440c740aeb04c500030c7401440c750aeb04c200030c7501430c750aeb04c200030c7501430c760aeb04c200030c7601430c760aec04c300030c7601420c770aec04c300030c7701420c780aec04c300030c7801420c780aec04c400030c7801410c790aeb04c300030c7901410c790aeb04c200030c790141⟩

theorem packedK3J0W4357_checked : checkPackedProductPage 5714 3 0 packedK3J0W4357 = true := by
  decide +kernel

private theorem packedK3J0W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4357_checked hwLo hwHi

def packedK3J0W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xc500aec04d800030c5001550c500aec04d700030c5001550c510aec04d600030c5101550c520aeb04d600030c5201550c520aeb04d500030c5201540c550aeb04d400030c5501540c550aea04d300030c5501540c560aec04d400030c5601530c560aec04d400030c5601530c560aeb04d400030c5601530c560aeb04d300030c5601530c570aec04d400030c5701520c570aeb04d300030c5701520c580aeb04d300030c5801520c580aec04d300030c5801510c590aec04d200030c5901510c5a0aec04d200030c5a01510c5a0aeb04d100030c5a01510c5a0aec04d200030c5a01500c5b0aec04d200030c5b01500c5c0aeb04d100030c5c01500c5c0aec04d100030c5c014f0c5d0aec04d100030c5d014f0c5d0aeb04d000030c5d014f0c5e0aeb04d000030c5e014f0c5f0aec04cf00030c5f014e0c5f0aec04cf00030c5f014e0c600aec04cf00030c60014e0c600aec04cf00030c60014d0c610aeb04cd00030c61014d0c620aeb04cd00030c62014d0c620aec04ce00030c62014c0c620aec04cd00030c62014c0c630aec04cd00030c63014c0c640aeb04cd00030c64014c0c640aec04cd00030c64014b⟩

theorem packedK3J0W4393_checked : checkPackedProductPage 5714 3 0 packedK3J0W4393 = true := by
  decide +kernel

private theorem packedK3J0W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4393_checked hwLo hwHi

def packedK3J0W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xc440aeb04dd00030c44015c0c450aec04dc00030c45015b0c450aeb04dc00030c45015b0c460aeb04dc00030c46015b0c460aed04dd00030c46015a0c470aec04dc00030c47015a0c470aec04db00030c47015a0c480aec04db00030c4801590c480aec04db00030c4801590c490aeb04da00030c4901590c4a0aeb04da00030c4a01590c4a0aec04d900030c4a01580c4b0aec04d900030c4b01580c4b0aec04d900030c4b01580c4c0aed04da00030c4c01570c4d0aec04d900030c4d01570c4d0aec04d800030c4d01570c4e0aec04d800030c4e01570c4e0aec04d800030c4e01560c4f0aec04d800030c4f01560c500aec04d700030c500156⟩

theorem packedK3J0W4429_checked : checkPackedProductPage 5714 3 0 packedK3J0W4429 = true := by
  decide +kernel

private theorem packedK3J0W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4429_checked hwLo hwHi

theorem product_rows_k3_j0_covered5714 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 0 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J0W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J0W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J0W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J0W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J1W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xc7a0ae904bf00030c7a01410c7a0aea04c000030c7a01400c7b0aea04c000030c7b01400c7b0aea04c000030c7b01400c7c0aeb04c000030c7c013f0c7c0aeb04c000030c7c013f0c7d0aea04bf00030c7d013f0c7e0aea04be00030c7e013f0c7f0aeb04bf00030c7f013e0c7f0aea04be00030c7f013e0c800aea04be00030c80013e0c800aeb04be00030c80013d0c810aeb04be00030c81013d0c810aea04bd00030c81013d0c820ae904bc00030c82013d0c820aeb04bd00030c82013c0c830aea04bc00030c83013c0c840aea04bc00030c84013c0c840aeb04bd00030c84013b0c850aea04bc00030c85013b0c850aea04bb00030c85013b0c860aea04bb00030c86013b0c860aeb04bb00030c86013a0c870aea04ba00030c87013a0c870aea04ba00030c87013a0c880aeb04ba00030c8801390c890aeb04ba00030c8901390c890aea04b900030c8901390c8a0aea04b900030c8a01390c8b0aeb04b900030c8b01380c8b0aeb04b900030c8b01380c8b0aea04b800030c8b01380c8c0aeb04b900030c8c01370c8d0aea04b800030c8d01370c8d0aea04b700030c8d01370c8e0ae904b600030c8e0137⟩

theorem packedK3J1W4321_checked : checkPackedProductPage 5714 3 1 packedK3J1W4321 = true := by
  decide +kernel

private theorem packedK3J1W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4321_checked hwLo hwHi

def packedK3J1W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xc650aea04cb00030c65014b0c660aea04cb00030c66014b0c660aeb04cb00030c66014a0c660aea04ca00030c66014a0c670aea04ca00030c67014a0c680aea04c900030c68014a0c690aeb04ca00030c6901490c690aeb04ca00030c6901490c6a0aea04c800030c6a01490c6b0aeb04c900030c6b01480c6b0aeb04c900030c6b01480c6b0aea04c800030c6b01480c6d0ae904c600030c6d01480c6e0aea04c700030c6e01470c6e0aea04c700030c6e01470c6e0aea04c700030c6e01470c6f0aeb04c700030c6f01460c6f0aea04c600030c6f01460c6f0aea04c600030c6f01460c700aea04c600030c7001460c700aeb04c600030c7001450c720aea04c400030c7201450c720aea04c400030c7201450c730aeb04c500030c7301440c730aea04c500030c7301440c730aea04c400030c7301440c740aea04c400030c7401440c750ae904c100030c7501430c750ae904c100030c7501430c760ae904c100030c7601430c760aea04c200030c7601420c770aea04c200030c7701420c780aea04c200030c7801420c780aea04c300030c7801410c790aea04c200030c7901410c790aea04c100030c790141⟩

theorem packedK3J1W4357_checked : checkPackedProductPage 5714 3 1 packedK3J1W4357 = true := by
  decide +kernel

private theorem packedK3J1W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4357_checked hwLo hwHi

def packedK3J1W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xc500aeb04d700030c5001550c500aeb04d600030c5001550c510aea04d500030c5101550c520aea04d500030c5201550c520aea04d400030c5201540c550ae904d300030c5501540c550ae904d200030c5501540c560aea04d300030c5601530c560aea04d300030c5601530c560aea04d300030c5601530c560aea04d200030c5601530c570aeb04d300030c5701520c570aea04d200030c5701520c580aea04d200030c5801520c580aeb04d200030c5801510c590aea04d100030c5901510c5a0aea04d100030c5a01510c5a0ae904d000030c5a01510c5a0aea04d100030c5a01500c5b0aea04d100030c5b01500c5c0aea04d000030c5c01500c5c0aeb04d000030c5c014f0c5d0aeb04d000030c5d014f0c5d0aea04cf00030c5d014f0c5e0aea04cf00030c5e014f0c5f0aea04ce00030c5f014e0c5f0aea04ce00030c5f014e0c600aea04ce00030c60014e0c600aeb04ce00030c60014d0c610aea04cc00030c61014d0c620aea04cc00030c62014d0c620aeb04cd00030c62014c0c620aea04cc00030c62014c0c630aea04cc00030c63014c0c640aea04cc00030c64014c0c640aeb04cc00030c64014b⟩

theorem packedK3J1W4393_checked : checkPackedProductPage 5714 3 1 packedK3J1W4393 = true := by
  decide +kernel

private theorem packedK3J1W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4393_checked hwLo hwHi

def packedK3J1W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xc440aea04dc00030c44015c0c450aea04db00030c45015b0c450aea04db00030c45015b0c460aea04db00030c46015b0c460aeb04dc00030c46015a0c470aeb04db00030c47015a0c470aea04da00030c47015a0c480aeb04da00030c4801590c480aeb04da00030c4801590c490aea04d900030c4901590c4a0aea04d900030c4a01590c4a0aea04d800030c4a01580c4b0aea04d800030c4b01580c4b0aea04d800030c4b01580c4c0aeb04d900030c4c01570c4d0aeb04d800030c4d01570c4d0aea04d700030c4d01570c4e0aea04d700030c4e01570c4e0aeb04d700030c4e01560c4f0aeb04d700030c4f01560c500aea04d600030c500156⟩

theorem packedK3J1W4429_checked : checkPackedProductPage 5714 3 1 packedK3J1W4429 = true := by
  decide +kernel

private theorem packedK3J1W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4429_checked hwLo hwHi

theorem product_rows_k3_j1_covered5714 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 1 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J1W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J1W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J1W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J1W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J2W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xc7a0b2c04ec00030c7a01410c7a0b2e04ed00030c7a01400c7b0b2e04ed00030c7b01400c7b0b2e04ed00030c7b01400c7c0b2e04ed00030c7c013f0c7c0b2e04ed00030c7c013f0c7d0b2e04ec00030c7d013f0c7e0b2d04eb00030c7e013f0c7f0b2e04ec00030c7f013e0c7f0b2e04eb00030c7f013e0c800b2d04eb00030c80013e0c800b2e04eb00030c80013d0c810b2e04eb00030c81013d0c810b2e04ea00030c81013d0c820b2d04e900030c82013d0c820b2e04ea00030c82013c0c830b2e04e900030c83013c0c840b2d04e900030c84013c0c840b2e04ea00030c84013b0c850b2e04e900030c85013b0c850b2d04e800030c85013b0c860b2d04e800030c86013b0c860b2e04e800030c86013a0c870b2d04e700030c87013a0c870b2d04e700030c87013a0c880b2e04e700030c8801390c890b2e04e700030c8901390c890b2e04e600030c8901390c8a0b2d04e600030c8a01390c8b0b2e04e600030c8b01380c8b0b2e04e600030c8b01380c8b0b2d04e500030c8b01380c8c0b2e04e600030c8c01370c8d0b2e04e500030c8d01370c8d0b2e04e400030c8d01370c8e0b2d04e300030c8e0137⟩

theorem packedK3J2W4321_checked : checkPackedProductPage 5714 3 2 packedK3J2W4321 = true := by
  decide +kernel

private theorem packedK3J2W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4321_checked hwLo hwHi

def packedK3J2W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xc650b2e04f800030c65014b0c660b2e04f800030c66014b0c660b2e04f800030c66014a0c660b2e04f700030c66014a0c670b2d04f700030c67014a0c680b2c04f600030c68014a0c690b2e04f700030c6901490c690b2e04f700030c6901490c6a0b2d04f500030c6a01490c6b0b2e04f600030c6b01480c6b0b2e04f600030c6b01480c6b0b2e04f500030c6b01480c6d0b2c04f300030c6d01480c6e0b2e04f400030c6e01470c6e0b2e04f400030c6e01470c6e0b2e04f400030c6e01470c6f0b2e04f400030c6f01460c6f0b2e04f300030c6f01460c6f0b2e04f300030c6f01460c700b2d04f300030c7001460c700b2e04f300030c7001450c720b2d04f100030c7201450c720b2d04f100030c7201450c730b2e04f200030c7301440c730b2e04f200030c7301440c730b2e04f100030c7301440c740b2d04f100030c7401440c750b2d04ee00030c7501430c750b2c04ee00030c7501430c760b2c04ee00030c7601430c760b2e04ef00030c7601420c770b2e04ef00030c7701420c780b2d04ef00030c7801420c780b2f04f000030c7801410c790b2e04ef00030c7901410c790b2e04ee00030c790141⟩

theorem packedK3J2W4357_checked : checkPackedProductPage 5714 3 2 packedK3J2W4357 = true := by
  decide +kernel

private theorem packedK3J2W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4357_checked hwLo hwHi

def packedK3J2W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xc500b2f050400030c5001550c500b2e050300030c5001550c510b2e050200030c5101550c520b2e050200030c5201550c520b2e050100030c5201540c550b2d050000030c5501540c550b2c04ff00030c5501540c560b2e050000030c5601530c560b2e050000030c5601530c560b2e050000030c5601530c560b2d04ff00030c5601530c570b2e050000030c5701520c570b2e04ff00030c5701520c580b2d04ff00030c5801520c580b2e04ff00030c5801510c590b2e04fe00030c5901510c5a0b2e04fe00030c5a01510c5a0b2d04fd00030c5a01510c5a0b2e04fe00030c5a01500c5b0b2e04fe00030c5b01500c5c0b2d04fd00030c5c01500c5c0b2e04fd00030c5c014f0c5d0b2e04fd00030c5d014f0c5d0b2d04fc00030c5d014f0c5e0b2d04fc00030c5e014f0c5f0b2e04fb00030c5f014e0c5f0b2e04fb00030c5f014e0c600b2d04fb00030c60014e0c600b2e04fb00030c60014d0c610b2d04f900030c61014d0c620b2c04f900030c62014d0c620b2e04fa00030c62014c0c620b2d04f900030c62014c0c630b2d04f900030c63014c0c640b2d04f900030c64014c0c640b2e04f900030c64014b⟩

theorem packedK3J2W4393_checked : checkPackedProductPage 5714 3 2 packedK3J2W4393 = true := by
  decide +kernel

private theorem packedK3J2W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4393_checked hwLo hwHi

def packedK3J2W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xc440b2d050900030c44015c0c450b2d050800030c45015b0c450b2d050800030c45015b0c460b2d050800030c46015b0c460b2f050900030c46015a0c470b2e050800030c47015a0c470b2d050700030c47015a0c480b2e050700030c4801590c480b2e050700030c4801590c490b2d050600030c4901590c4a0b2d050600030c4a01590c4a0b2e050500030c4a01580c4b0b2e050500030c4b01580c4b0b2e050500030c4b01580c4c0b2f050600030c4c01570c4d0b2e050500030c4d01570c4d0b2d050400030c4d01570c4e0b2d050400030c4e01570c4e0b2e050400030c4e01560c4f0b2e050400030c4f01560c500b2e050300030c500156⟩

theorem packedK3J2W4429_checked : checkPackedProductPage 5714 3 2 packedK3J2W4429 = true := by
  decide +kernel

private theorem packedK3J2W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4429_checked hwLo hwHi

theorem product_rows_k3_j2_covered5714 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 3 2 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J2W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J2W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J2W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J2W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK4J0W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xc2f0aab04bc00030c2f01660c320aaa04ba00030c3201660c320aab04bb00030c3201650c320aab04ba00030c3201650c330aab04ba00030c3301650c330aac04bb00030c3301640c330aab04ba00030c3301640c330aab04ba00030c3301640c340aab04ba00030c3401640c350aac04ba00030c3501630c350aab04b900030c3501630c360aab04b900030c3601630c360aab04b900030c3601620c370aab04b900030c3701620c370aaa04b700030c3701620c380aaa04b700030c3801620c380aac04b800030c3801610c3a0aab04b700030c3a01610c3a0aab04b700030c3a01610c3a0aac04b700030c3a01600c3b0aab04b600030c3b01600c3c0aaa04b500030c3c01600c3c0aaa04b500030c3c01600c3d0aac04b600030c3d015f0c3d0aab04b600030c3d015f0c3e0aaa04b400030c3e015f0c3e0aab04b500030c3e015e0c3f0aab04b500030c3f015e0c3f0aab04b400030c3f015e0c400aaa04b300030c40015e0c400aac04b400030c40015d0c410aaa04b200030c41015d0c420aaa04b200030c42015d0c420aab04b200030c42015c0c430aab04b200030c43015c0c440aab04b200030c44015c⟩

theorem packedK4J0W4450_checked : checkPackedProductPage 5714 4 0 packedK4J0W4450 = true := by
  decide +kernel

private theorem packedK4J0W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4450_checked hwLo hwHi

def packedK4J0W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc1a0aab04c700030c1a01700c1b0aab04c700030c1b01700c1b0aaa04c600030c1b01700c1d0aab04c600030c1d016f0c1d0aab04c500030c1d016f0c1d0aab04c500030c1d016f0c1e0aab04c500030c1e016f0c1e0aac04c500030c1e016e0c1f0aab04c400030c1f016e0c200aab04c400030c20016e0c210aac04c400030c21016d0c210aac04c400030c21016d0c210aab04c300030c21016d0c220aab04c200030c22016d0c230aac04c300030c23016c0c230aab04c200030c23016c0c250aaa04c000030c25016c0c250aab04c100030c25016b0c250aab04c100030c25016b0c250aab04c100030c25016b0c260aab04c100030c26016b0c260aac04c100030c26016a0c270aab04c000030c27016a0c280aab04c000030c28016a0c290aac04c000030c2901690c290aab04bf00030c2901690c2a0aab04bf00030c2a01690c2a0aab04bf00030c2a01690c2b0aab04be00030c2b01680c2b0aab04be00030c2b01680c2c0aab04be00030c2c01680c2c0aac04be00030c2c01670c2d0aac04be00030c2d01670c2d0aaa04bd00030c2d01670c2f0aab04bd00030c2f01660c2f0aab04bd00030c2f0166⟩

theorem packedK4J0W4486_checked : checkPackedProductPage 5714 4 0 packedK4J0W4486 = true := by
  decide +kernel

private theorem packedK4J0W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4486_checked hwLo hwHi

def packedK4J0W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc050aab04d100030c05017b0c060aac04d100030c06017a0c060aac04d100030c06017a0c070aab04d000030c07017a0c080aab04cf00030c08017a0c080aac04d000030c0801790c090aab04cf00030c0901790c090aab04cf00030c0901790c0a0aac04cf00030c0a01780c0b0aac04cf00030c0b01780c0b0aab04ce00030c0b01780c0c0aaa04cd00030c0c01780c0d0aac04ce00030c0d01770c0d0aac04ce00030c0d01770c0d0aab04cd00030c0d01770c0e0aac04cd00030c0e01760c0f0aac04cd00030c0f01760c0f0aab04cc00030c0f01760c100aab04cc00030c1001760c100aac04cc00030c1001750c110aab04cb00030c1101750c120aab04cb00030c1201750c130aab04ca00030c1301740c140aab04ca00030c1401740c140aab04ca00030c1401740c140aab04ca00030c1401740c150aac04ca00030c1501730c160aab04c800030c1601730c160aaa04c800030c1601730c170aac04c900030c1701720c170aac04c900030c1701720c170aaa04c700030c1701720c180aac04c800030c1801710c190aac04c800030c1901710c1a0aab04c700030c1a01710c1a0aa904c600030c1a0171⟩

theorem packedK4J0W4522_checked : checkPackedProductPage 5714 4 0 packedK4J0W4522 = true := by
  decide +kernel

private theorem packedK4J0W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4522_checked hwLo hwHi

def packedK4J0W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xbf00aac04dc00030bf001850bf10aab04db00030bf101850bf20aaa04d900030bf201850bf20aab04da00030bf201840bf30aab04da00030bf301840bf30aab04da00030bf301840bf40aab04d800030bf401830bf50aab04d800030bf501830bf50aab04d800030bf501830bf60aaa04d800030bf601830bf60aac04d900030bf601820bf70aab04d800030bf701820bf80aab04d700030bf801820bf90aac04d800030bf901810bf90aac04d800030bf901810bfa0aab04d700030bfa01810bfb0aab04d600030bfb01810bfb0aac04d700030bfb01800bfb0aac04d700030bfb01800bfb0aab04d500030bfb01800bfc0aac04d600030bfc017f0bfd0aab04d500030bfd017f0bfe0aab04d500030bfe017f0bfe0aac04d600030bfe017e0bfe0aac04d500030bfe017e0bff0aab04d400030bff017e0c000aab04d400030c00017e0c000aac04d400030c00017d0c010aac04d400030c01017d0c020aab04d300030c02017d0c020aac04d300030c02017c0c030aac04d300030c03017c0c030aab04d200030c03017c0c040aaa04d100030c04017c0c050aac04d200030c05017b0c050aab04d100030c05017b⟩

theorem packedK4J0W4558_checked : checkPackedProductPage 5714 4 0 packedK4J0W4558 = true := by
  decide +kernel

private theorem packedK4J0W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4558_checked hwLo hwHi

def packedK4J0W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xbee0aac04dd00030bee01860bef0aab04dc00030bef01860bef0aab04dc00030bef01860bf00aac04dc00030bf00185⟩

theorem packedK4J0W4594_checked : checkPackedProductPage 5714 4 0 packedK4J0W4594 = true := by
  decide +kernel

private theorem packedK4J0W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4594_checked hwLo hwHi

theorem product_rows_k4_j0_covered5714 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 0 row = true := by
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
  ⟨4450, 36, 3, 0xc2f0aab04bc00030c2f01660c320aaa04ba00030c3201660c320aab04bb00030c3201650c320aab04ba00030c3201650c330aab04ba00030c3301650c330aac04bb00030c3301640c330aab04ba00030c3301640c330aab04ba00030c3301640c340aab04ba00030c3401640c350aac04ba00030c3501630c350aab04b900030c3501630c360aab04b900030c3601630c360aab04b900030c3601620c370aab04b900030c3701620c370aaa04b700030c3701620c380aaa04b700030c3801620c380aac04b800030c3801610c3a0aab04b700030c3a01610c3a0aab04b700030c3a01610c3a0aac04b700030c3a01600c3b0aab04b600030c3b01600c3c0aaa04b500030c3c01600c3c0aaa04b500030c3c01600c3d0aac04b600030c3d015f0c3d0aab04b600030c3d015f0c3e0aaa04b400030c3e015f0c3e0aab04b500030c3e015e0c3f0aab04b500030c3f015e0c3f0aab04b400030c3f015e0c400aaa04b300030c40015e0c400aac04b400030c40015d0c410aaa04b200030c41015d0c420aaa04b200030c42015d0c420aab04b200030c42015c0c430aab04b200030c43015c0c440aab04b200030c44015c⟩

theorem packedK4J1W4450_checked : checkPackedProductPage 5714 4 1 packedK4J1W4450 = true := by
  decide +kernel

private theorem packedK4J1W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4450_checked hwLo hwHi

def packedK4J1W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc1a0aab04c700030c1a01700c1b0aab04c700030c1b01700c1b0aaa04c600030c1b01700c1d0aab04c600030c1d016f0c1d0aab04c500030c1d016f0c1d0aab04c500030c1d016f0c1e0aab04c500030c1e016f0c1e0aac04c500030c1e016e0c1f0aab04c400030c1f016e0c200aab04c400030c20016e0c210aac04c400030c21016d0c210aac04c400030c21016d0c210aab04c300030c21016d0c220aab04c200030c22016d0c230aac04c300030c23016c0c230aab04c200030c23016c0c250aaa04c000030c25016c0c250aab04c100030c25016b0c250aab04c100030c25016b0c250aab04c100030c25016b0c260aab04c100030c26016b0c260aac04c100030c26016a0c270aab04c000030c27016a0c280aab04c000030c28016a0c290aac04c000030c2901690c290aab04bf00030c2901690c2a0aab04bf00030c2a01690c2a0aab04bf00030c2a01690c2b0aab04be00030c2b01680c2b0aab04be00030c2b01680c2c0aab04be00030c2c01680c2c0aac04be00030c2c01670c2d0aac04be00030c2d01670c2d0aaa04bd00030c2d01670c2f0aab04bd00030c2f01660c2f0aab04bd00030c2f0166⟩

theorem packedK4J1W4486_checked : checkPackedProductPage 5714 4 1 packedK4J1W4486 = true := by
  decide +kernel

private theorem packedK4J1W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4486_checked hwLo hwHi

def packedK4J1W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc050aab04d100030c05017b0c060aac04d100030c06017a0c060aac04d100030c06017a0c070aab04d000030c07017a0c080aab04cf00030c08017a0c080aac04d000030c0801790c090aab04cf00030c0901790c090aab04cf00030c0901790c0a0aac04cf00030c0a01780c0b0aac04cf00030c0b01780c0b0aab04ce00030c0b01780c0c0aaa04cd00030c0c01780c0d0aac04ce00030c0d01770c0d0aac04ce00030c0d01770c0d0aab04cd00030c0d01770c0e0aac04cd00030c0e01760c0f0aac04cd00030c0f01760c0f0aab04cc00030c0f01760c100aab04cc00030c1001760c100aac04cc00030c1001750c110aab04cb00030c1101750c120aab04cb00030c1201750c130aab04ca00030c1301740c140aab04ca00030c1401740c140aab04ca00030c1401740c140aab04ca00030c1401740c150aac04ca00030c1501730c160aab04c800030c1601730c160aaa04c800030c1601730c170aac04c900030c1701720c170aac04c900030c1701720c170aaa04c700030c1701720c180aac04c800030c1801710c190aac04c800030c1901710c1a0aab04c700030c1a01710c1a0aa904c600030c1a0171⟩

theorem packedK4J1W4522_checked : checkPackedProductPage 5714 4 1 packedK4J1W4522 = true := by
  decide +kernel

private theorem packedK4J1W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4522_checked hwLo hwHi

def packedK4J1W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xbf00aac04dc00030bf001850bf10aab04db00030bf101850bf20aaa04d900030bf201850bf20aab04da00030bf201840bf30aab04da00030bf301840bf30aab04da00030bf301840bf40aab04d800030bf401830bf50aab04d800030bf501830bf50aab04d800030bf501830bf60aaa04d800030bf601830bf60aac04d900030bf601820bf70aab04d800030bf701820bf80aab04d700030bf801820bf90aac04d800030bf901810bf90aac04d800030bf901810bfa0aab04d700030bfa01810bfb0aab04d600030bfb01810bfb0aac04d700030bfb01800bfb0aac04d700030bfb01800bfb0aab04d500030bfb01800bfc0aac04d600030bfc017f0bfd0aab04d500030bfd017f0bfe0aab04d500030bfe017f0bfe0aac04d600030bfe017e0bfe0aac04d500030bfe017e0bff0aab04d400030bff017e0c000aab04d400030c00017e0c000aac04d400030c00017d0c010aac04d400030c01017d0c020aab04d300030c02017d0c020aac04d300030c02017c0c030aac04d300030c03017c0c030aab04d200030c03017c0c040aaa04d100030c04017c0c050aac04d200030c05017b0c050aab04d100030c05017b⟩

theorem packedK4J1W4558_checked : checkPackedProductPage 5714 4 1 packedK4J1W4558 = true := by
  decide +kernel

private theorem packedK4J1W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4558_checked hwLo hwHi

def packedK4J1W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xbee0aac04dd00030bee01860bef0aab04dc00030bef01860bef0aab04dc00030bef01860bf00aac04dc00030bf00185⟩

theorem packedK4J1W4594_checked : checkPackedProductPage 5714 4 1 packedK4J1W4594 = true := by
  decide +kernel

private theorem packedK4J1W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4594_checked hwLo hwHi

theorem product_rows_k4_j1_covered5714 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 1 row = true := by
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
  ⟨4450, 36, 3, 0xc2f0aaa04bb00030c2f01660c320aa804b900030c3201660c320aaa04ba00030c3201650c320aa904b900030c3201650c330aa904b900030c3301650c330aaa04ba00030c3301640c330aa904b900030c3301640c330aa904b900030c3301640c340aa904b900030c3401640c350aaa04b900030c3501630c350aaa04b800030c3501630c360aaa04b800030c3601630c360aaa04b800030c3601620c370aaa04b800030c3701620c370aa904b600030c3701620c380aa904b600030c3801620c380aaa04b700030c3801610c3a0aaa04b600030c3a01610c3a0aa904b600030c3a01610c3a0aaa04b600030c3a01600c3b0aaa04b500030c3b01600c3c0aa904b400030c3c01600c3c0aa904b400030c3c01600c3d0aaa04b500030c3d015f0c3d0aa904b500030c3d015f0c3e0aa904b300030c3e015f0c3e0aaa04b400030c3e015e0c3f0aaa04b400030c3f015e0c3f0aa904b300030c3f015e0c400aa904b200030c40015e0c400aaa04b300030c40015d0c410aa904b100030c41015d0c420aa904b100030c42015d0c420aaa04b100030c42015c0c430aaa04b100030c43015c0c440aaa04b100030c44015c⟩

theorem packedK4J2W4450_checked : checkPackedProductPage 5714 4 2 packedK4J2W4450 = true := by
  decide +kernel

private theorem packedK4J2W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4450_checked hwLo hwHi

def packedK4J2W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc1a0aa904c600030c1a01700c1b0aa904c600030c1b01700c1b0aa904c500030c1b01700c1d0aaa04c500030c1d016f0c1d0aaa04c400030c1d016f0c1d0aa904c400030c1d016f0c1e0aa904c400030c1e016f0c1e0aaa04c400030c1e016e0c1f0aa904c300030c1f016e0c200aa904c300030c20016e0c210aaa04c300030c21016d0c210aaa04c300030c21016d0c210aaa04c200030c21016d0c220aa904c100030c22016d0c230aaa04c200030c23016c0c230aaa04c100030c23016c0c250aa904bf00030c25016c0c250aaa04c000030c25016b0c250aaa04c000030c25016b0c250aa904c000030c25016b0c260aa904c000030c26016b0c260aaa04c000030c26016a0c270aa904bf00030c27016a0c280aa904bf00030c28016a0c290aaa04bf00030c2901690c290aaa04be00030c2901690c2a0aa904be00030c2a01690c2a0aa904be00030c2a01690c2b0aaa04bd00030c2b01680c2b0aaa04bd00030c2b01680c2c0aaa04bd00030c2c01680c2c0aaa04bd00030c2c01670c2d0aaa04bd00030c2d01670c2d0aa904bc00030c2d01670c2f0aaa04bc00030c2f01660c2f0aaa04bc00030c2f0166⟩

theorem packedK4J2W4486_checked : checkPackedProductPage 5714 4 2 packedK4J2W4486 = true := by
  decide +kernel

private theorem packedK4J2W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4486_checked hwLo hwHi

def packedK4J2W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc050aaa04d000030c05017b0c060aaa04d000030c06017a0c060aaa04d000030c06017a0c070aaa04cf00030c07017a0c080aa904ce00030c08017a0c080aaa04cf00030c0801790c090aa904ce00030c0901790c090aa904ce00030c0901790c0a0aaa04ce00030c0a01780c0b0aaa04ce00030c0b01780c0b0aaa04cd00030c0b01780c0c0aa904cc00030c0c01780c0d0aaa04cd00030c0d01770c0d0aaa04cd00030c0d01770c0d0aa904cc00030c0d01770c0e0aaa04cc00030c0e01760c0f0aaa04cc00030c0f01760c0f0aaa04cb00030c0f01760c100aaa04cb00030c1001760c100aaa04cb00030c1001750c110aaa04ca00030c1101750c120aa904ca00030c1201750c130aaa04c900030c1301740c140aaa04c900030c1401740c140aaa04c900030c1401740c140aaa04c900030c1401740c150aaa04c900030c1501730c160aa904c700030c1601730c160aa904c700030c1601730c170aaa04c800030c1701720c170aaa04c800030c1701720c170aa904c600030c1701720c180aaa04c700030c1801710c190aaa04c700030c1901710c1a0aaa04c600030c1a01710c1a0aa804c500030c1a0171⟩

theorem packedK4J2W4522_checked : checkPackedProductPage 5714 4 2 packedK4J2W4522 = true := by
  decide +kernel

private theorem packedK4J2W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4522_checked hwLo hwHi

def packedK4J2W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xbf00aaa04db00030bf001850bf10aaa04da00030bf101850bf20aa804d800030bf201850bf20aaa04d900030bf201840bf30aaa04d900030bf301840bf30aa904d900030bf301840bf40aa904d700030bf401830bf50aa904d700030bf501830bf50aa904d700030bf501830bf60aa904d700030bf601830bf60aaa04d800030bf601820bf70aaa04d700030bf701820bf80aa904d600030bf801820bf90aaa04d700030bf901810bf90aaa04d700030bf901810bfa0aaa04d600030bfa01810bfb0aa904d500030bfb01810bfb0aaa04d600030bfb01800bfb0aaa04d600030bfb01800bfb0aa904d400030bfb01800bfc0aaa04d500030bfc017f0bfd0aaa04d400030bfd017f0bfe0aaa04d400030bfe017f0bfe0aab04d500030bfe017e0bfe0aaa04d400030bfe017e0bff0aaa04d300030bff017e0c000aa904d300030c00017e0c000aaa04d300030c00017d0c010aaa04d300030c01017d0c020aaa04d200030c02017d0c020aaa04d200030c02017c0c030aaa04d200030c03017c0c030aaa04d100030c03017c0c040aa904d000030c04017c0c050aaa04d100030c05017b0c050aaa04d000030c05017b⟩

theorem packedK4J2W4558_checked : checkPackedProductPage 5714 4 2 packedK4J2W4558 = true := by
  decide +kernel

private theorem packedK4J2W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4558_checked hwLo hwHi

def packedK4J2W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xbee0aaa04dc00030bee01860bef0aaa04db00030bef01860bef0aa904db00030bef01860bf00aaa04db00030bf00185⟩

theorem packedK4J2W4594_checked : checkPackedProductPage 5714 4 2 packedK4J2W4594 = true := by
  decide +kernel

private theorem packedK4J2W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4594_checked hwLo hwHi

theorem product_rows_k4_j2_covered5714 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 2 row = true := by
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
  ⟨4450, 36, 3, 0xc2f0aed04e800030c2f01660c320aec04e600030c3201660c320aed04e700030c3201650c320aed04e600030c3201650c330aec04e600030c3301650c330aee04e700030c3301640c330aed04e600030c3301640c330aed04e600030c3301640c340aed04e600030c3401640c350aed04e600030c3501630c350aed04e500030c3501630c360aed04e500030c3601630c360aee04e500030c3601620c370aee04e500030c3701620c370aec04e300030c3701620c380aec04e300030c3801620c380aee04e400030c3801610c3a0aed04e300030c3a01610c3a0aed04e300030c3a01610c3a0aee04e300030c3a01600c3b0aed04e200030c3b01600c3c0aed04e100030c3c01600c3c0aec04e100030c3c01600c3d0aed04e200030c3d015f0c3d0aed04e200030c3d015f0c3e0aed04e000030c3e015f0c3e0aee04e100030c3e015e0c3f0aee04e100030c3f015e0c3f0aed04e000030c3f015e0c400aec04df00030c40015e0c400aed04e000030c40015d0c410aed04de00030c41015d0c420aed04de00030c42015d0c420aed04de00030c42015c0c430aed04de00030c43015c0c440aed04de00030c44015c⟩

theorem packedK4J3W4450_checked : checkPackedProductPage 5714 4 3 packedK4J3W4450 = true := by
  decide +kernel

private theorem packedK4J3W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4450_checked hwLo hwHi

def packedK4J3W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xc1a0aee04f300030c1a01700c1b0aee04f300030c1b01700c1b0aed04f200030c1b01700c1d0aee04f200030c1d016f0c1d0aed04f100030c1d016f0c1d0aed04f100030c1d016f0c1e0aed04f100030c1e016f0c1e0aee04f100030c1e016e0c1f0aed04f000030c1f016e0c200aed04f000030c20016e0c210aee04f000030c21016d0c210aee04f000030c21016d0c210aed04ef00030c21016d0c220aed04ee00030c22016d0c230aee04ef00030c23016c0c230aed04ee00030c23016c0c250aec04ec00030c25016c0c250aed04ed00030c25016b0c250aed04ed00030c25016b0c250aed04ed00030c25016b0c260aed04ed00030c26016b0c260aee04ed00030c26016a0c270aed04ec00030c27016a0c280aed04ec00030c28016a0c290aee04ec00030c2901690c290aed04eb00030c2901690c2a0aed04eb00030c2a01690c2a0aed04eb00030c2a01690c2b0aed04ea00030c2b01680c2b0aed04ea00030c2b01680c2c0aed04ea00030c2c01680c2c0aee04ea00030c2c01670c2d0aee04ea00030c2d01670c2d0aed04e900030c2d01670c2f0aee04e900030c2f01660c2f0aee04e900030c2f0166⟩

theorem packedK4J3W4486_checked : checkPackedProductPage 5714 4 3 packedK4J3W4486 = true := by
  decide +kernel

private theorem packedK4J3W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4486_checked hwLo hwHi

def packedK4J3W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xc050aed04fd00030c05017b0c060aee04fd00030c06017a0c060aee04fd00030c06017a0c070aed04fc00030c07017a0c080aed04fb00030c08017a0c080aee04fc00030c0801790c090aed04fb00030c0901790c090aed04fb00030c0901790c0a0aed04fb00030c0a01780c0b0aed04fb00030c0b01780c0b0aed04fa00030c0b01780c0c0aec04f900030c0c01780c0d0aee04fa00030c0d01770c0d0aee04fa00030c0d01770c0d0aed04f900030c0d01770c0e0aee04f900030c0e01760c0f0aee04f900030c0f01760c0f0aed04f800030c0f01760c100aed04f800030c1001760c100aee04f800030c1001750c110aed04f700030c1101750c120aed04f700030c1201750c130aed04f600030c1301740c140aed04f600030c1401740c140aed04f600030c1401740c140aec04f600030c1401740c150aed04f600030c1501730c160aed04f400030c1601730c160aed04f400030c1601730c170aee04f500030c1701720c170aee04f500030c1701720c170aec04f300030c1701720c180aed04f400030c1801710c190aed04f400030c1901710c1a0aed04f300030c1a01710c1a0aec04f200030c1a0171⟩

theorem packedK4J3W4522_checked : checkPackedProductPage 5714 4 3 packedK4J3W4522 = true := by
  decide +kernel

private theorem packedK4J3W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4522_checked hwLo hwHi

def packedK4J3W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xbf00aee050800030bf001850bf10aed050700030bf101850bf20aec050500030bf201850bf20aed050600030bf201840bf30aed050600030bf301840bf30aec050600030bf301840bf40aed050400030bf401830bf50aed050400030bf501830bf50aed050400030bf501830bf60aec050400030bf601830bf60aee050500030bf601820bf70aed050400030bf701820bf80aec050300030bf801820bf90aee050400030bf901810bf90aee050400030bf901810bfa0aed050300030bfa01810bfb0aec050200030bfb01810bfb0aee050300030bfb01800bfb0aee050300030bfb01800bfb0aed050100030bfb01800bfc0aee050200030bfc017f0bfd0aed050100030bfd017f0bfe0aed050100030bfe017f0bfe0aee050200030bfe017e0bfe0aee050100030bfe017e0bff0aed050000030bff017e0c000aed050000030c00017e0c000aee050000030c00017d0c010aee050000030c01017d0c020aed04ff00030c02017d0c020aed04ff00030c02017c0c030aed04ff00030c03017c0c030aed04fe00030c03017c0c040aec04fd00030c04017c0c050aee04fe00030c05017b0c050aed04fd00030c05017b⟩

theorem packedK4J3W4558_checked : checkPackedProductPage 5714 4 3 packedK4J3W4558 = true := by
  decide +kernel

private theorem packedK4J3W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4558_checked hwLo hwHi

def packedK4J3W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xbee0aed050900030bee01860bef0aed050800030bef01860bef0aed050800030bef01860bf00aee050800030bf00185⟩

theorem packedK4J3W4594_checked : checkPackedProductPage 5714 4 3 packedK4J3W4594 = true := by
  decide +kernel

private theorem packedK4J3W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4594_checked hwLo hwHi

theorem product_rows_k4_j3_covered5714 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 4 3 row = true := by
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
  ⟨4598, 36, 3, 0xbd90a6804ba00030bd901910bda0a6a04bb00030bda01900bdb0a6a04bb00030bdb01900bdb0a6904ba00030bdb01900bdc0a6804b900030bdc01900bdc0a6a04ba00030bdc018f0bde0a6904b800030bde018f0bde0a6904b800030bde018f0bde0a6a04b900030bde018e0bdf0a6a04b900030bdf018e0be00a6904b800030be0018e0be00a6904b800030be0018e0be10a6904b700030be1018d0be20a6904b700030be2018d0be20a6904b700030be2018d0be20a6a04b700030be2018c0be30a6904b700030be3018c0be30a6904b500030be3018c0be40a6a04b600030be4018b0be50a6904b500030be5018b0be50a6904b500030be5018b0be60a6904b500030be6018b0be60a6a04b500030be6018a0be80a6904b300030be8018a0be80a6904b300030be8018a0be80a6a04b400030be801890be90a6904b400030be901890be90a6904b400030be901890bea0a6904b200030bea01890bea0a6a04b300030bea01880bec0a6904b200030bec01880bec0a6904b200030bec01880bec0a6a04b200030bec01870bed0a6a04b200030bed01870bed0a6904b100030bed01870bee0a6804b000030bee0187⟩

theorem packedK5J0W4598_checked : checkPackedProductPage 5714 5 0 packedK5J0W4598 = true := by
  decide +kernel

private theorem packedK5J0W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4598_checked hwLo hwHi

def packedK5J0W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xbc50a6a04c600030bc5019b0bc50a6904c500030bc5019b0bc60a6804c400030bc6019b0bc70a6a04c500030bc7019a0bc70a6904c400030bc7019a0bc80a6804c300030bc8019a0bc80a6a04c400030bc801990bca0a6904c300030bca01990bca0a6904c300030bca01990bca0a6804c200030bca01990bca0a6a04c300030bca01980bcb0a6904c200030bcb01980bcb0a6904c200030bcb01980bcc0a6a04c200030bcc01970bcd0a6a04c200030bcd01970bce0a6904c100030bce01970bce0a6a04c100030bce01960bd00a6904c000030bd001960bd00a6804bf00030bd001960bd10a6804bf00030bd101960bd10a6904c000030bd101950bd10a6904bf00030bd101950bd10a6904bf00030bd101950bd30a6904be00030bd301940bd40a6904be00030bd401940bd40a6904bd00030bd401940bd40a6804bd00030bd401940bd50a6904bd00030bd501930bd50a6904bd00030bd501930bd60a6804bc00030bd601930bd60a6a04bd00030bd601920bd70a6904bc00030bd701920bd70a6804bc00030bd701920bd80a6804bb00030bd801920bd80a6904bc00030bd801910bd90a6904bc00030bd90191⟩

theorem packedK5J0W4634_checked : checkPackedProductPage 5714 5 0 packedK5J0W4634 = true := by
  decide +kernel

private theorem packedK5J0W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4634_checked hwLo hwHi

def packedK5J0W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xbb00a6904d000030bb001a60bb00a6a04d000030bb001a50bb10a6904cf00030bb101a50bb20a6904cf00030bb201a50bb20a6a04cf00030bb201a40bb30a6904ce00030bb301a40bb40a6904ce00030bb401a40bb40a6a04ce00030bb401a30bb50a6a04ce00030bb501a30bb60a6804cc00030bb601a30bb60a6804cc00030bb601a30bb60a6a04cd00030bb601a20bb70a6a04cd00030bb701a20bb80a6804cb00030bb801a20bb80a6904cc00030bb801a10bb90a6904cc00030bb901a10bb90a6904cb00030bb901a10bba0a6904cb00030bba01a10bba0a6a04cb00030bba01a00bbb0a6a04cb00030bbb01a00bbb0a6904ca00030bbb01a00bbc0a6a04ca00030bbc019f0bbd0a6904c900030bbd019f0bbd0a6904c900030bbd019f0bbe0a6904c900030bbe019f0bbf0a6904c900030bbf019e0bbf0a6904c800030bbf019e0bc10a6804c600030bc1019e0bc10a6904c700030bc1019d0bc10a6904c700030bc1019d0bc20a6804c700030bc2019d0bc20a6804c500030bc2019d0bc20a6904c600030bc2019c0bc30a6904c600030bc3019c0bc40a6904c600030bc4019c0bc40a6a04c600030bc4019b⟩

theorem packedK5J0W4670_checked : checkPackedProductPage 5714 5 0 packedK5J0W4670 = true := by
  decide +kernel

private theorem packedK5J0W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4670_checked hwLo hwHi

def packedK5J0W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb9c0a6904da00030b9c01b00b9c0a6904da00030b9c01b00b9d0a6a04da00030b9d01af0b9d0a6904d900030b9d01af0b9d0a6904d900030b9d01af0b9e0a6a04da00030b9e01ae0b9e0a6904d800030b9e01ae0b9f0a6904d800030b9f01ae0ba00a6904d800030ba001ae0ba00a6a04d800030ba001ad0ba10a6a04d800030ba101ad0ba10a6804d600030ba101ad0ba20a6a04d700030ba201ac0ba30a6a04d700030ba301ac0ba30a6904d600030ba301ac0ba40a6804d500030ba401ac0ba40a6a04d600030ba401ab0ba50a6904d500030ba501ab0ba50a6904d500030ba501ab0ba60a6a04d500030ba601aa0ba70a6904d400030ba701aa0ba80a6904d400030ba801aa0ba80a6904d400030ba801aa0ba80a6a04d400030ba801a90ba90a6904d400030ba901a90ba90a6904d300030ba901a90baa0a6a04d300030baa01a80bab0a6a04d300030bab01a80bab0a6904d200030bab01a80bac0a6804d100030bac01a80bad0a6a04d200030bad01a70bad0a6a04d200030bad01a70bad0a6904d100030bad01a70bae0a6a04d100030bae01a60baf0a6a04d100030baf01a60baf0a6904d000030baf01a6⟩

theorem packedK5J0W4706_checked : checkPackedProductPage 5714 5 0 packedK5J0W4706 = true := by
  decide +kernel

private theorem packedK5J0W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4706_checked hwLo hwHi

def packedK5J0W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb860a6a04e500030b8601ba0b870a6904e400030b8701ba0b870a6904e400030b8701ba0b890a6904e300030b8901b90b890a6904e300030b8901b90b890a6904e300030b8901b90b8a0a6804e200030b8a01b90b8a0a6904e300030b8a01b80b8b0a6904e200030b8b01b80b8c0a6904e200030b8c01b80b8d0a6a04e200030b8d01b70b8d0a6904e100030b8d01b70b8d0a6904e100030b8d01b70b8e0a6904e100030b8e01b70b8e0a6a04e100030b8e01b60b900a6904e000030b9001b60b900a6704df00030b9001b60b910a6904e000030b9101b50b910a6804df00030b9101b50b910a6804df00030b9101b50b920a6804df00030b9201b50b930a6904de00030b9301b40b940a6904de00030b9401b40b940a6904de00030b9401b40b940a6a04de00030b9401b30b950a6904dc00030b9501b30b960a6804dc00030b9601b30b960a6804dc00030b9601b30b960a6a04dd00030b9601b20b970a6904dc00030b9701b20b980a6904dc00030b9801b20b990a6a04dc00030b9901b10b990a6904db00030b9901b10b9b0a6804d900030b9b01b10b9b0a6904da00030b9b01b00b9c0a6904da00030b9c01b0⟩

theorem packedK5J0W4742_checked : checkPackedProductPage 5714 5 0 packedK5J0W4742 = true := by
  decide +kernel

private theorem packedK5J0W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4742_checked hwLo hwHi

def packedK5J0W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xb710a6904ef00030b7101c50b720a6a04ef00030b7201c40b720a6a04ef00030b7201c40b730a6904ee00030b7301c40b740a6804ed00030b7401c40b740a6a04ee00030b7401c30b770a6804ec00030b7701c30b770a6804ec00030b7701c30b770a6a04ed00030b7701c20b780a6904eb00030b7801c20b780a6804eb00030b7801c20b780a6804eb00030b7801c20b780a6a04ec00030b7801c10b790a6904eb00030b7901c10b7a0a6904eb00030b7a01c10b7a0a6a04eb00030b7a01c00b7b0a6a04eb00030b7b01c00b7b0a6804ea00030b7b01c00b7c0a6804ea00030b7c01c00b7c0a6904ea00030b7c01bf0b7d0a6904e900030b7d01bf0b7d0a6904e900030b7d01bf0b7e0a6a04e900030b7e01be0b7f0a6a04e900030b7f01be0b7f0a6904e800030b7f01be0b800a6804e700030b8001be0b800a6a04e800030b8001bd0b810a6a04e800030b8101bd0b810a6904e700030b8101bd0b820a6a04e700030b8201bc0b830a6a04e700030b8301bc0b830a6904e600030b8301bc0b840a6a04e600030b8401bb0b850a6a04e600030b8501bb0b850a6904e500030b8501bb0b860a6804e400030b8601bb⟩

theorem packedK5J0W4778_checked : checkPackedProductPage 5714 5 0 packedK5J0W4778 = true := by
  decide +kernel

private theorem packedK5J0W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4778_checked hwLo hwHi

def packedK5J0W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xb5d0a6904fa00030b5d01cf0b5d0a6904f900030b5d01cf0b5e0a6904f800030b5e01cf0b5e0a6a04f900030b5e01ce0b5f0a6a04f900030b5f01ce0b600a6904f800030b6001ce0b600a6a04f800030b6001cd0b610a6904f800030b6101cd0b610a6904f700030b6101cd0b620a6804f600030b6201cd0b620a6a04f700030b6201cc0b630a6a04f700030b6301cc0b640a6904f600030b6401cc0b650a6904f500030b6501cb0b650a6904f500030b6501cb0b660a6904f500030b6601cb0b670a6804f400030b6701cb0b670a6904f400030b6701ca0b670a6904f400030b6701ca0b670a6904f400030b6701ca0b680a6a04f400030b6801c90b690a6a04f400030b6901c90b690a6904f300030b6901c90b6a0a6a04f300030b6a01c80b6a0a6a04f300030b6a01c80b6b0a6904f200030b6b01c80b6c0a6804f100030b6c01c80b6d0a6a04f200030b6d01c70b6d0a6a04f200030b6d01c70b6e0a6904f100030b6e01c70b6e0a6a04f200030b6e01c60b6e0a6904f100030b6e01c60b6f0a6904f000030b6f01c60b700a6904f000030b7001c60b700a6a04f000030b7001c50b710a6a04f000030b7101c5⟩

theorem packedK5J0W4814_checked : checkPackedProductPage 5714 5 0 packedK5J0W4814 = true := by
  decide +kernel

private theorem packedK5J0W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4814_checked hwLo hwHi

def packedK5J0W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xb480a69050400030b4801da0b490a69050400030b4901d90b490a69050300030b4901d90b4a0a69050300030b4a01d90b4a0a69050200030b4a01d80b4b0a68050200030b4b01d80b4b0a68050200030b4b01d80b4c0a6704ff00030b4c01d80b4d0a69050000030b4d01d70b4d0a69050000030b4d01d70b4e0a68050000030b4e01d70b4e0a6a050100030b4e01d60b4f0a69050000030b4f01d60b500a6904ff00030b5001d60b500a6a050000030b5001d50b510a6904ff00030b5101d50b510a6904ff00030b5101d50b520a6904ff00030b5201d50b520a6a04ff00030b5201d40b530a6a04ff00030b5301d40b530a6904fe00030b5301d40b540a6b04ff00030b5401d30b550a6904fd00030b5501d30b550a6904fd00030b5501d30b570a6804fc00030b5701d30b570a6904fc00030b5701d20b570a6904fc00030b5701d20b570a6904fc00030b5701d20b580a6a04fc00030b5801d10b580a6a04fc00030b5801d10b590a6904fb00030b5901d10b5a0a6904fa00030b5a01d10b5a0a6a04fb00030b5a01d00b5b0a6904fa00030b5b01d00b5b0a6904fa00030b5b01d00b5c0a6a04fa00030b5c01cf⟩

theorem packedK5J0W4850_checked : checkPackedProductPage 5714 5 0 packedK5J0W4850 = true := by
  decide +kernel

private theorem packedK5J0W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4850_checked hwLo hwHi

def packedK5J0W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xb330a69050e00030b3301e40b330a69050e00030b3301e40b340a6a050e00030b3401e30b350a6a050e00030b3501e30b360a68050b00030b3601e30b360a68050b00030b3601e30b360a69050c00030b3601e20b370a69050c00030b3701e20b380a68050b00030b3801e20b390a6a050c00030b3901e10b390a69050c00030b3901e10b390a69050b00030b3901e10b3a0a6a050c00030b3a01e00b3b0a6a050b00030b3b01e00b3b0a69050a00030b3b01e00b3c0a69050900030b3c01e00b3d0a69050900030b3d01df0b3d0a69050900030b3d01df0b3d0a69050900030b3d01df0b3e0a69050800030b3e01de0b3f0a69050800030b3f01de0b3f0a69050800030b3f01de0b400a69050800030b4001de0b400a6a050800030b4001dd0b410a69050700030b4101dd0b420a69050700030b4201dd0b420a6a050800030b4201dc0b430a6a050700030b4301dc0b430a69050600030b4301dc0b440a69050600030b4401dc0b440a6a050600030b4401db0b450a69050500030b4501db0b450a69050500030b4501db0b460a6a050500030b4601da0b470a6a050500030b4701da0b470a69050400030b4701da⟩

theorem packedK5J0W4886_checked : checkPackedProductPage 5714 5 0 packedK5J0W4886 = true := by
  decide +kernel

private theorem packedK5J0W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4886_checked hwLo hwHi

def packedK5J0W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xb2c0a6b051300030b2c01e70b2d0a6a051200030b2d01e70b2d0a6a051200030b2d01e70b2d0a69051100030b2d01e70b2e0a69051100030b2e01e70b2e0a6a051100030b2e01e60b2f0a69051000030b2f01e60b2f0a69051000030b2f01e60b300a6a051100030b3001e50b310a6a051000030b3101e50b310a69050f00030b3101e50b320a69050f00030b3201e50b330a69050e00030b3301e4⟩

theorem packedK5J0W4922_checked : checkPackedProductPage 5714 5 0 packedK5J0W4922 = true := by
  decide +kernel

private theorem packedK5J0W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4922_checked hwLo hwHi

theorem product_rows_k5_j0_covered5714 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 0 row = true := by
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
  ⟨4598, 36, 3, 0xbd90a6a04bb00030bd901910bda0a6b04bc00030bda01900bdb0a6b04bc00030bdb01900bdb0a6b04bb00030bdb01900bdc0a6a04ba00030bdc01900bdc0a6b04bb00030bdc018f0bde0a6a04b900030bde018f0bde0a6a04b900030bde018f0bde0a6b04ba00030bde018e0bdf0a6b04ba00030bdf018e0be00a6b04b900030be0018e0be00a6a04b900030be0018e0be10a6b04b800030be1018d0be20a6b04b800030be2018d0be20a6b04b800030be2018d0be20a6b04b800030be2018c0be30a6b04b800030be3018c0be30a6a04b600030be3018c0be40a6b04b700030be4018b0be50a6b04b600030be5018b0be50a6b04b600030be5018b0be60a6a04b600030be6018b0be60a6b04b600030be6018a0be80a6a04b400030be8018a0be80a6a04b400030be8018a0be80a6b04b500030be801890be90a6b04b500030be901890be90a6b04b500030be901890bea0a6a04b300030bea01890bea0a6b04b400030bea01880bec0a6b04b300030bec01880bec0a6b04b300030bec01880bec0a6b04b300030bec01870bed0a6b04b300030bed01870bed0a6b04b200030bed01870bee0a6a04b100030bee0187⟩

theorem packedK5J1W4598_checked : checkPackedProductPage 5714 5 1 packedK5J1W4598 = true := by
  decide +kernel

private theorem packedK5J1W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4598_checked hwLo hwHi

def packedK5J1W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xbc50a6b04c700030bc5019b0bc50a6b04c600030bc5019b0bc60a6a04c500030bc6019b0bc70a6b04c600030bc7019a0bc70a6a04c500030bc7019a0bc80a6a04c400030bc8019a0bc80a6b04c500030bc801990bca0a6b04c400030bca01990bca0a6b04c400030bca01990bca0a6a04c300030bca01990bca0a6b04c400030bca01980bcb0a6b04c300030bcb01980bcb0a6a04c300030bcb01980bcc0a6b04c300030bcc01970bcd0a6b04c300030bcd01970bce0a6b04c200030bce01970bce0a6b04c200030bce01960bd00a6b04c100030bd001960bd00a6904c000030bd001960bd10a6904c000030bd101960bd10a6b04c100030bd101950bd10a6a04c000030bd101950bd10a6a04c000030bd101950bd30a6b04bf00030bd301940bd40a6b04bf00030bd401940bd40a6a04be00030bd401940bd40a6a04be00030bd401940bd50a6a04be00030bd501930bd50a6a04be00030bd501930bd60a6a04bd00030bd601930bd60a6b04be00030bd601920bd70a6b04bd00030bd701920bd70a6a04bd00030bd701920bd80a6904bc00030bd801920bd80a6b04bd00030bd801910bd90a6b04bd00030bd90191⟩

theorem packedK5J1W4634_checked : checkPackedProductPage 5714 5 1 packedK5J1W4634 = true := by
  decide +kernel

private theorem packedK5J1W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4634_checked hwLo hwHi

def packedK5J1W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xbb00a6a04d100030bb001a60bb00a6b04d100030bb001a50bb10a6b04d000030bb101a50bb20a6b04d000030bb201a50bb20a6b04d000030bb201a40bb30a6b04cf00030bb301a40bb40a6a04cf00030bb401a40bb40a6b04cf00030bb401a30bb50a6b04cf00030bb501a30bb60a6a04cd00030bb601a30bb60a6a04cd00030bb601a30bb60a6b04ce00030bb601a20bb70a6b04ce00030bb701a20bb80a6904cc00030bb801a20bb80a6b04cd00030bb801a10bb90a6b04cd00030bb901a10bb90a6a04cc00030bb901a10bba0a6a04cc00030bba01a10bba0a6b04cc00030bba01a00bbb0a6b04cc00030bbb01a00bbb0a6b04cb00030bbb01a00bbc0a6b04cb00030bbc019f0bbd0a6b04ca00030bbd019f0bbd0a6b04ca00030bbd019f0bbe0a6a04ca00030bbe019f0bbf0a6b04ca00030bbf019e0bbf0a6a04c900030bbf019e0bc10a6904c700030bc1019e0bc10a6b04c800030bc1019d0bc10a6b04c800030bc1019d0bc20a6a04c800030bc2019d0bc20a6904c600030bc2019d0bc20a6a04c700030bc2019c0bc30a6a04c700030bc3019c0bc40a6a04c700030bc4019c0bc40a6b04c700030bc4019b⟩

theorem packedK5J1W4670_checked : checkPackedProductPage 5714 5 1 packedK5J1W4670 = true := by
  decide +kernel

private theorem packedK5J1W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4670_checked hwLo hwHi

def packedK5J1W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb9c0a6b04db00030b9c01b00b9c0a6a04db00030b9c01b00b9d0a6b04db00030b9d01af0b9d0a6b04da00030b9d01af0b9d0a6b04da00030b9d01af0b9e0a6c04db00030b9e01ae0b9e0a6b04d900030b9e01ae0b9f0a6b04d900030b9f01ae0ba00a6b04d900030ba001ae0ba00a6b04d900030ba001ad0ba10a6b04d900030ba101ad0ba10a6a04d700030ba101ad0ba20a6b04d800030ba201ac0ba30a6b04d800030ba301ac0ba30a6b04d700030ba301ac0ba40a6a04d600030ba401ac0ba40a6b04d700030ba401ab0ba50a6b04d600030ba501ab0ba50a6b04d600030ba501ab0ba60a6b04d600030ba601aa0ba70a6b04d500030ba701aa0ba80a6a04d500030ba801aa0ba80a6a04d500030ba801aa0ba80a6b04d500030ba801a90ba90a6a04d500030ba901a90ba90a6a04d400030ba901a90baa0a6b04d400030baa01a80bab0a6b04d400030bab01a80bab0a6b04d300030bab01a80bac0a6a04d200030bac01a80bad0a6b04d300030bad01a70bad0a6b04d300030bad01a70bad0a6a04d200030bad01a70bae0a6b04d200030bae01a60baf0a6b04d200030baf01a60baf0a6b04d100030baf01a6⟩

theorem packedK5J1W4706_checked : checkPackedProductPage 5714 5 1 packedK5J1W4706 = true := by
  decide +kernel

private theorem packedK5J1W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4706_checked hwLo hwHi

def packedK5J1W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb860a6b04e600030b8601ba0b870a6b04e500030b8701ba0b870a6a04e500030b8701ba0b890a6b04e400030b8901b90b890a6b04e400030b8901b90b890a6b04e400030b8901b90b8a0a6a04e300030b8a01b90b8a0a6b04e400030b8a01b80b8b0a6a04e300030b8b01b80b8c0a6a04e300030b8c01b80b8d0a6b04e300030b8d01b70b8d0a6b04e200030b8d01b70b8d0a6b04e200030b8d01b70b8e0a6a04e200030b8e01b70b8e0a6b04e200030b8e01b60b900a6b04e100030b9001b60b900a6904e000030b9001b60b910a6b04e100030b9101b50b910a6a04e000030b9101b50b910a6a04e000030b9101b50b920a6a04e000030b9201b50b930a6a04df00030b9301b40b940a6a04df00030b9401b40b940a6a04df00030b9401b40b940a6b04df00030b9401b30b950a6a04dd00030b9501b30b960a6a04dd00030b9601b30b960a6a04dd00030b9601b30b960a6b04de00030b9601b20b970a6b04dd00030b9701b20b980a6b04dd00030b9801b20b990a6b04dd00030b9901b10b990a6b04dc00030b9901b10b9b0a6a04da00030b9b01b10b9b0a6b04db00030b9b01b00b9c0a6b04db00030b9c01b0⟩

theorem packedK5J1W4742_checked : checkPackedProductPage 5714 5 1 packedK5J1W4742 = true := by
  decide +kernel

private theorem packedK5J1W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4742_checked hwLo hwHi

def packedK5J1W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xb710a6a04f000030b7101c50b720a6b04f000030b7201c40b720a6b04f000030b7201c40b730a6b04ef00030b7301c40b740a6a04ee00030b7401c40b740a6b04ef00030b7401c30b770a6a04ed00030b7701c30b770a6a04ed00030b7701c30b770a6b04ee00030b7701c20b780a6a04ec00030b7801c20b780a6a04ec00030b7801c20b780a6a04ec00030b7801c20b780a6b04ed00030b7801c10b790a6b04ec00030b7901c10b7a0a6a04ec00030b7a01c10b7a0a6b04ec00030b7a01c00b7b0a6b04ec00030b7b01c00b7b0a6a04eb00030b7b01c00b7c0a6a04eb00030b7c01c00b7c0a6b04eb00030b7c01bf0b7d0a6a04ea00030b7d01bf0b7d0a6a04ea00030b7d01bf0b7e0a6b04ea00030b7e01be0b7f0a6b04ea00030b7f01be0b7f0a6b04e900030b7f01be0b800a6a04e800030b8001be0b800a6b04e900030b8001bd0b810a6b04e900030b8101bd0b810a6a04e800030b8101bd0b820a6b04e800030b8201bc0b830a6b04e800030b8301bc0b830a6b04e700030b8301bc0b840a6b04e700030b8401bb0b850a6b04e700030b8501bb0b850a6b04e600030b8501bb0b860a6a04e500030b8601bb⟩

theorem packedK5J1W4778_checked : checkPackedProductPage 5714 5 1 packedK5J1W4778 = true := by
  decide +kernel

private theorem packedK5J1W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4778_checked hwLo hwHi

def packedK5J1W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xb5d0a6b04fb00030b5d01cf0b5d0a6a04fa00030b5d01cf0b5e0a6a04f900030b5e01cf0b5e0a6b04fa00030b5e01ce0b5f0a6b04fa00030b5f01ce0b600a6b04f900030b6001ce0b600a6b04f900030b6001cd0b610a6b04f900030b6101cd0b610a6a04f800030b6101cd0b620a6a04f700030b6201cd0b620a6b04f800030b6201cc0b630a6b04f800030b6301cc0b640a6a04f700030b6401cc0b650a6b04f600030b6501cb0b650a6b04f600030b6501cb0b660a6b04f600030b6601cb0b670a6a04f500030b6701cb0b670a6b04f500030b6701ca0b670a6b04f500030b6701ca0b670a6b04f500030b6701ca0b680a6b04f500030b6801c90b690a6b04f500030b6901c90b690a6a04f400030b6901c90b6a0a6b04f400030b6a01c80b6a0a6b04f400030b6a01c80b6b0a6b04f300030b6b01c80b6c0a6a04f200030b6c01c80b6d0a6b04f300030b6d01c70b6d0a6b04f300030b6d01c70b6e0a6b04f200030b6e01c70b6e0a6c04f300030b6e01c60b6e0a6b04f200030b6e01c60b6f0a6a04f100030b6f01c60b700a6a04f100030b7001c60b700a6b04f100030b7001c50b710a6b04f100030b7101c5⟩

theorem packedK5J1W4814_checked : checkPackedProductPage 5714 5 1 packedK5J1W4814 = true := by
  decide +kernel

private theorem packedK5J1W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4814_checked hwLo hwHi

def packedK5J1W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xb480a6a050500030b4801da0b490a6b050500030b4901d90b490a6a050400030b4901d90b4a0a6a050400030b4a01d90b4a0a6b050300030b4a01d80b4b0a6a050300030b4b01d80b4b0a6a050300030b4b01d80b4c0a69050000030b4c01d80b4d0a6a050100030b4d01d70b4d0a6a050100030b4d01d70b4e0a6a050100030b4e01d70b4e0a6b050200030b4e01d60b4f0a6b050100030b4f01d60b500a6a050000030b5001d60b500a6b050100030b5001d50b510a6b050000030b5101d50b510a6b050000030b5101d50b520a6b050000030b5201d50b520a6b050000030b5201d40b530a6b050000030b5301d40b530a6b04ff00030b5301d40b540a6c050000030b5401d30b550a6b04fe00030b5501d30b550a6b04fe00030b5501d30b570a6a04fd00030b5701d30b570a6b04fd00030b5701d20b570a6b04fd00030b5701d20b570a6b04fd00030b5701d20b580a6b04fd00030b5801d10b580a6b04fd00030b5801d10b590a6b04fc00030b5901d10b5a0a6a04fb00030b5a01d10b5a0a6b04fc00030b5a01d00b5b0a6b04fb00030b5b01d00b5b0a6a04fb00030b5b01d00b5c0a6b04fb00030b5c01cf⟩

theorem packedK5J1W4850_checked : checkPackedProductPage 5714 5 1 packedK5J1W4850 = true := by
  decide +kernel

private theorem packedK5J1W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4850_checked hwLo hwHi

def packedK5J1W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xb330a6b050f00030b3301e40b330a6b050f00030b3301e40b340a6b050f00030b3401e30b350a6b050f00030b3501e30b360a6a050c00030b3601e30b360a69050c00030b3601e30b360a6b050d00030b3601e20b370a6b050d00030b3701e20b380a6a050c00030b3801e20b390a6b050d00030b3901e10b390a6b050d00030b3901e10b390a6a050c00030b3901e10b3a0a6c050d00030b3a01e00b3b0a6b050c00030b3b01e00b3b0a6b050b00030b3b01e00b3c0a6a050a00030b3c01e00b3d0a6b050a00030b3d01df0b3d0a6b050a00030b3d01df0b3d0a6a050a00030b3d01df0b3e0a6b050900030b3e01de0b3f0a6b050900030b3f01de0b3f0a6b050900030b3f01de0b400a6b050900030b4001de0b400a6b050900030b4001dd0b410a6b050800030b4101dd0b420a6b050800030b4201dd0b420a6b050900030b4201dc0b430a6b050800030b4301dc0b430a6b050700030b4301dc0b440a6b050700030b4401dc0b440a6b050700030b4401db0b450a6b050600030b4501db0b450a6a050600030b4501db0b460a6b050600030b4601da0b470a6b050600030b4701da0b470a6b050500030b4701da⟩

theorem packedK5J1W4886_checked : checkPackedProductPage 5714 5 1 packedK5J1W4886 = true := by
  decide +kernel

private theorem packedK5J1W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4886_checked hwLo hwHi

def packedK5J1W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xb2c0a6c051400030b2c01e70b2d0a6b051300030b2d01e70b2d0a6b051300030b2d01e70b2d0a6b051200030b2d01e70b2e0a6a051200030b2e01e70b2e0a6b051200030b2e01e60b2f0a6a051100030b2f01e60b2f0a6a051100030b2f01e60b300a6b051200030b3001e50b310a6b051100030b3101e50b310a6a051000030b3101e50b320a6a051000030b3201e50b330a6b050f00030b3301e4⟩

theorem packedK5J1W4922_checked : checkPackedProductPage 5714 5 1 packedK5J1W4922 = true := by
  decide +kernel

private theorem packedK5J1W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4922_checked hwLo hwHi

theorem product_rows_k5_j1_covered5714 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 1 row = true := by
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
  ⟨4598, 36, 3, 0xbd90a6a04bb00030bd901910bda0a6b04bc00030bda01900bdb0a6b04bc00030bdb01900bdb0a6b04bb00030bdb01900bdc0a6a04ba00030bdc01900bdc0a6b04bb00030bdc018f0bde0a6a04b900030bde018f0bde0a6a04b900030bde018f0bde0a6b04ba00030bde018e0bdf0a6b04ba00030bdf018e0be00a6b04b900030be0018e0be00a6a04b900030be0018e0be10a6b04b800030be1018d0be20a6b04b800030be2018d0be20a6b04b800030be2018d0be20a6b04b800030be2018c0be30a6b04b800030be3018c0be30a6a04b600030be3018c0be40a6b04b700030be4018b0be50a6b04b600030be5018b0be50a6b04b600030be5018b0be60a6a04b600030be6018b0be60a6b04b600030be6018a0be80a6a04b400030be8018a0be80a6a04b400030be8018a0be80a6b04b500030be801890be90a6b04b500030be901890be90a6b04b500030be901890bea0a6a04b300030bea01890bea0a6b04b400030bea01880bec0a6b04b300030bec01880bec0a6b04b300030bec01880bec0a6b04b300030bec01870bed0a6b04b300030bed01870bed0a6b04b200030bed01870bee0a6a04b100030bee0187⟩

theorem packedK5J2W4598_checked : checkPackedProductPage 5714 5 2 packedK5J2W4598 = true := by
  decide +kernel

private theorem packedK5J2W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4598_checked hwLo hwHi

def packedK5J2W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xbc50a6b04c700030bc5019b0bc50a6b04c600030bc5019b0bc60a6a04c500030bc6019b0bc70a6b04c600030bc7019a0bc70a6a04c500030bc7019a0bc80a6a04c400030bc8019a0bc80a6b04c500030bc801990bca0a6b04c400030bca01990bca0a6b04c400030bca01990bca0a6a04c300030bca01990bca0a6b04c400030bca01980bcb0a6b04c300030bcb01980bcb0a6a04c300030bcb01980bcc0a6b04c300030bcc01970bcd0a6b04c300030bcd01970bce0a6b04c200030bce01970bce0a6b04c200030bce01960bd00a6b04c100030bd001960bd00a6904c000030bd001960bd10a6904c000030bd101960bd10a6b04c100030bd101950bd10a6a04c000030bd101950bd10a6a04c000030bd101950bd30a6b04bf00030bd301940bd40a6b04bf00030bd401940bd40a6a04be00030bd401940bd40a6a04be00030bd401940bd50a6a04be00030bd501930bd50a6a04be00030bd501930bd60a6a04bd00030bd601930bd60a6b04be00030bd601920bd70a6b04bd00030bd701920bd70a6a04bd00030bd701920bd80a6904bc00030bd801920bd80a6b04bd00030bd801910bd90a6b04bd00030bd90191⟩

theorem packedK5J2W4634_checked : checkPackedProductPage 5714 5 2 packedK5J2W4634 = true := by
  decide +kernel

private theorem packedK5J2W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4634_checked hwLo hwHi

def packedK5J2W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xbb00a6a04d100030bb001a60bb00a6b04d100030bb001a50bb10a6b04d000030bb101a50bb20a6b04d000030bb201a50bb20a6b04d000030bb201a40bb30a6b04cf00030bb301a40bb40a6a04cf00030bb401a40bb40a6b04cf00030bb401a30bb50a6b04cf00030bb501a30bb60a6a04cd00030bb601a30bb60a6a04cd00030bb601a30bb60a6b04ce00030bb601a20bb70a6b04ce00030bb701a20bb80a6904cc00030bb801a20bb80a6b04cd00030bb801a10bb90a6b04cd00030bb901a10bb90a6a04cc00030bb901a10bba0a6a04cc00030bba01a10bba0a6b04cc00030bba01a00bbb0a6b04cc00030bbb01a00bbb0a6b04cb00030bbb01a00bbc0a6b04cb00030bbc019f0bbd0a6b04ca00030bbd019f0bbd0a6b04ca00030bbd019f0bbe0a6a04ca00030bbe019f0bbf0a6b04ca00030bbf019e0bbf0a6a04c900030bbf019e0bc10a6904c700030bc1019e0bc10a6b04c800030bc1019d0bc10a6b04c800030bc1019d0bc20a6a04c800030bc2019d0bc20a6904c600030bc2019d0bc20a6a04c700030bc2019c0bc30a6a04c700030bc3019c0bc40a6a04c700030bc4019c0bc40a6b04c700030bc4019b⟩

theorem packedK5J2W4670_checked : checkPackedProductPage 5714 5 2 packedK5J2W4670 = true := by
  decide +kernel

private theorem packedK5J2W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4670_checked hwLo hwHi

def packedK5J2W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb9c0a6b04db00030b9c01b00b9c0a6a04db00030b9c01b00b9d0a6b04db00030b9d01af0b9d0a6b04da00030b9d01af0b9d0a6b04da00030b9d01af0b9e0a6c04db00030b9e01ae0b9e0a6b04d900030b9e01ae0b9f0a6b04d900030b9f01ae0ba00a6b04d900030ba001ae0ba00a6b04d900030ba001ad0ba10a6b04d900030ba101ad0ba10a6a04d700030ba101ad0ba20a6b04d800030ba201ac0ba30a6b04d800030ba301ac0ba30a6b04d700030ba301ac0ba40a6a04d600030ba401ac0ba40a6b04d700030ba401ab0ba50a6b04d600030ba501ab0ba50a6b04d600030ba501ab0ba60a6b04d600030ba601aa0ba70a6b04d500030ba701aa0ba80a6a04d500030ba801aa0ba80a6a04d500030ba801aa0ba80a6b04d500030ba801a90ba90a6a04d500030ba901a90ba90a6a04d400030ba901a90baa0a6b04d400030baa01a80bab0a6b04d400030bab01a80bab0a6b04d300030bab01a80bac0a6a04d200030bac01a80bad0a6b04d300030bad01a70bad0a6b04d300030bad01a70bad0a6a04d200030bad01a70bae0a6b04d200030bae01a60baf0a6b04d200030baf01a60baf0a6b04d100030baf01a6⟩

theorem packedK5J2W4706_checked : checkPackedProductPage 5714 5 2 packedK5J2W4706 = true := by
  decide +kernel

private theorem packedK5J2W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4706_checked hwLo hwHi

def packedK5J2W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb860a6b04e600030b8601ba0b870a6b04e500030b8701ba0b870a6a04e500030b8701ba0b890a6b04e400030b8901b90b890a6b04e400030b8901b90b890a6b04e400030b8901b90b8a0a6a04e300030b8a01b90b8a0a6b04e400030b8a01b80b8b0a6a04e300030b8b01b80b8c0a6a04e300030b8c01b80b8d0a6b04e300030b8d01b70b8d0a6b04e200030b8d01b70b8d0a6b04e200030b8d01b70b8e0a6a04e200030b8e01b70b8e0a6b04e200030b8e01b60b900a6b04e100030b9001b60b900a6904e000030b9001b60b910a6b04e100030b9101b50b910a6a04e000030b9101b50b910a6a04e000030b9101b50b920a6a04e000030b9201b50b930a6a04df00030b9301b40b940a6a04df00030b9401b40b940a6a04df00030b9401b40b940a6b04df00030b9401b30b950a6a04dd00030b9501b30b960a6a04dd00030b9601b30b960a6a04dd00030b9601b30b960a6b04de00030b9601b20b970a6b04dd00030b9701b20b980a6b04dd00030b9801b20b990a6b04dd00030b9901b10b990a6b04dc00030b9901b10b9b0a6a04da00030b9b01b10b9b0a6b04db00030b9b01b00b9c0a6b04db00030b9c01b0⟩

theorem packedK5J2W4742_checked : checkPackedProductPage 5714 5 2 packedK5J2W4742 = true := by
  decide +kernel

private theorem packedK5J2W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4742_checked hwLo hwHi

def packedK5J2W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xb710a6a04f000030b7101c50b720a6b04f000030b7201c40b720a6b04f000030b7201c40b730a6b04ef00030b7301c40b740a6a04ee00030b7401c40b740a6b04ef00030b7401c30b770a6a04ed00030b7701c30b770a6a04ed00030b7701c30b770a6b04ee00030b7701c20b780a6a04ec00030b7801c20b780a6a04ec00030b7801c20b780a6a04ec00030b7801c20b780a6b04ed00030b7801c10b790a6b04ec00030b7901c10b7a0a6a04ec00030b7a01c10b7a0a6b04ec00030b7a01c00b7b0a6b04ec00030b7b01c00b7b0a6a04eb00030b7b01c00b7c0a6a04eb00030b7c01c00b7c0a6b04eb00030b7c01bf0b7d0a6a04ea00030b7d01bf0b7d0a6a04ea00030b7d01bf0b7e0a6b04ea00030b7e01be0b7f0a6b04ea00030b7f01be0b7f0a6b04e900030b7f01be0b800a6a04e800030b8001be0b800a6b04e900030b8001bd0b810a6b04e900030b8101bd0b810a6a04e800030b8101bd0b820a6b04e800030b8201bc0b830a6b04e800030b8301bc0b830a6b04e700030b8301bc0b840a6b04e700030b8401bb0b850a6b04e700030b8501bb0b850a6b04e600030b8501bb0b860a6a04e500030b8601bb⟩

theorem packedK5J2W4778_checked : checkPackedProductPage 5714 5 2 packedK5J2W4778 = true := by
  decide +kernel

private theorem packedK5J2W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4778_checked hwLo hwHi

def packedK5J2W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xb5d0a6b04fb00030b5d01cf0b5d0a6a04fa00030b5d01cf0b5e0a6a04f900030b5e01cf0b5e0a6b04fa00030b5e01ce0b5f0a6b04fa00030b5f01ce0b600a6b04f900030b6001ce0b600a6b04f900030b6001cd0b610a6b04f900030b6101cd0b610a6a04f800030b6101cd0b620a6a04f700030b6201cd0b620a6b04f800030b6201cc0b630a6b04f800030b6301cc0b640a6a04f700030b6401cc0b650a6b04f600030b6501cb0b650a6b04f600030b6501cb0b660a6b04f600030b6601cb0b670a6a04f500030b6701cb0b670a6b04f500030b6701ca0b670a6b04f500030b6701ca0b670a6b04f500030b6701ca0b680a6b04f500030b6801c90b690a6b04f500030b6901c90b690a6a04f400030b6901c90b6a0a6b04f400030b6a01c80b6a0a6b04f400030b6a01c80b6b0a6b04f300030b6b01c80b6c0a6a04f200030b6c01c80b6d0a6b04f300030b6d01c70b6d0a6b04f300030b6d01c70b6e0a6b04f200030b6e01c70b6e0a6c04f300030b6e01c60b6e0a6b04f200030b6e01c60b6f0a6a04f100030b6f01c60b700a6a04f100030b7001c60b700a6b04f100030b7001c50b710a6b04f100030b7101c5⟩

theorem packedK5J2W4814_checked : checkPackedProductPage 5714 5 2 packedK5J2W4814 = true := by
  decide +kernel

private theorem packedK5J2W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4814_checked hwLo hwHi

def packedK5J2W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xb480a6a050500030b4801da0b490a6b050500030b4901d90b490a6a050400030b4901d90b4a0a6a050400030b4a01d90b4a0a6b050300030b4a01d80b4b0a6a050300030b4b01d80b4b0a6a050300030b4b01d80b4c0a69050000030b4c01d80b4d0a6a050100030b4d01d70b4d0a6a050100030b4d01d70b4e0a6a050100030b4e01d70b4e0a6b050200030b4e01d60b4f0a6b050100030b4f01d60b500a6a050000030b5001d60b500a6b050100030b5001d50b510a6b050000030b5101d50b510a6b050000030b5101d50b520a6b050000030b5201d50b520a6b050000030b5201d40b530a6b050000030b5301d40b530a6b04ff00030b5301d40b540a6c050000030b5401d30b550a6b04fe00030b5501d30b550a6b04fe00030b5501d30b570a6a04fd00030b5701d30b570a6b04fd00030b5701d20b570a6b04fd00030b5701d20b570a6b04fd00030b5701d20b580a6b04fd00030b5801d10b580a6b04fd00030b5801d10b590a6b04fc00030b5901d10b5a0a6a04fb00030b5a01d10b5a0a6b04fc00030b5a01d00b5b0a6b04fb00030b5b01d00b5b0a6a04fb00030b5b01d00b5c0a6b04fb00030b5c01cf⟩

theorem packedK5J2W4850_checked : checkPackedProductPage 5714 5 2 packedK5J2W4850 = true := by
  decide +kernel

private theorem packedK5J2W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4850_checked hwLo hwHi

def packedK5J2W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xb330a6b050f00030b3301e40b330a6b050f00030b3301e40b340a6b050f00030b3401e30b350a6b050f00030b3501e30b360a6a050c00030b3601e30b360a69050c00030b3601e30b360a6b050d00030b3601e20b370a6b050d00030b3701e20b380a6a050c00030b3801e20b390a6b050d00030b3901e10b390a6b050d00030b3901e10b390a6a050c00030b3901e10b3a0a6c050d00030b3a01e00b3b0a6b050c00030b3b01e00b3b0a6b050b00030b3b01e00b3c0a6a050a00030b3c01e00b3d0a6b050a00030b3d01df0b3d0a6b050a00030b3d01df0b3d0a6a050a00030b3d01df0b3e0a6b050900030b3e01de0b3f0a6b050900030b3f01de0b3f0a6b050900030b3f01de0b400a6b050900030b4001de0b400a6b050900030b4001dd0b410a6b050800030b4101dd0b420a6b050800030b4201dd0b420a6b050900030b4201dc0b430a6b050800030b4301dc0b430a6b050700030b4301dc0b440a6b050700030b4401dc0b440a6b050700030b4401db0b450a6b050600030b4501db0b450a6a050600030b4501db0b460a6b050600030b4601da0b470a6b050600030b4701da0b470a6b050500030b4701da⟩

theorem packedK5J2W4886_checked : checkPackedProductPage 5714 5 2 packedK5J2W4886 = true := by
  decide +kernel

private theorem packedK5J2W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4886_checked hwLo hwHi

def packedK5J2W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xb2c0a6c051400030b2c01e70b2d0a6b051300030b2d01e70b2d0a6b051300030b2d01e70b2d0a6b051200030b2d01e70b2e0a6a051200030b2e01e70b2e0a6b051200030b2e01e60b2f0a6a051100030b2f01e60b2f0a6a051100030b2f01e60b300a6b051200030b3001e50b310a6b051100030b3101e50b310a6a051000030b3101e50b320a6a051000030b3201e50b330a6b050f00030b3301e4⟩

theorem packedK5J2W4922_checked : checkPackedProductPage 5714 5 2 packedK5J2W4922 = true := by
  decide +kernel

private theorem packedK5J2W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4922_checked hwLo hwHi

theorem product_rows_k5_j2_covered5714 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 2 row = true := by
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
  ⟨4598, 36, 3, 0xbd90a6804ba00030bd901910bda0a6a04bb00030bda01900bdb0a6a04bb00030bdb01900bdb0a6904ba00030bdb01900bdc0a6804b900030bdc01900bdc0a6a04ba00030bdc018f0bde0a6904b800030bde018f0bde0a6904b800030bde018f0bde0a6a04b900030bde018e0bdf0a6a04b900030bdf018e0be00a6904b800030be0018e0be00a6904b800030be0018e0be10a6904b700030be1018d0be20a6904b700030be2018d0be20a6904b700030be2018d0be20a6a04b700030be2018c0be30a6904b700030be3018c0be30a6904b500030be3018c0be40a6a04b600030be4018b0be50a6904b500030be5018b0be50a6904b500030be5018b0be60a6904b500030be6018b0be60a6a04b500030be6018a0be80a6904b300030be8018a0be80a6904b300030be8018a0be80a6a04b400030be801890be90a6904b400030be901890be90a6904b400030be901890bea0a6904b200030bea01890bea0a6a04b300030bea01880bec0a6904b200030bec01880bec0a6904b200030bec01880bec0a6a04b200030bec01870bed0a6a04b200030bed01870bed0a6904b100030bed01870bee0a6804b000030bee0187⟩

theorem packedK5J3W4598_checked : checkPackedProductPage 5714 5 3 packedK5J3W4598 = true := by
  decide +kernel

private theorem packedK5J3W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4598_checked hwLo hwHi

def packedK5J3W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xbc50a6a04c600030bc5019b0bc50a6904c500030bc5019b0bc60a6804c400030bc6019b0bc70a6a04c500030bc7019a0bc70a6904c400030bc7019a0bc80a6804c300030bc8019a0bc80a6a04c400030bc801990bca0a6904c300030bca01990bca0a6904c300030bca01990bca0a6804c200030bca01990bca0a6a04c300030bca01980bcb0a6904c200030bcb01980bcb0a6904c200030bcb01980bcc0a6a04c200030bcc01970bcd0a6a04c200030bcd01970bce0a6904c100030bce01970bce0a6a04c100030bce01960bd00a6904c000030bd001960bd00a6804bf00030bd001960bd10a6804bf00030bd101960bd10a6904c000030bd101950bd10a6904bf00030bd101950bd10a6904bf00030bd101950bd30a6904be00030bd301940bd40a6904be00030bd401940bd40a6904bd00030bd401940bd40a6804bd00030bd401940bd50a6904bd00030bd501930bd50a6904bd00030bd501930bd60a6804bc00030bd601930bd60a6a04bd00030bd601920bd70a6904bc00030bd701920bd70a6804bc00030bd701920bd80a6804bb00030bd801920bd80a6904bc00030bd801910bd90a6904bc00030bd90191⟩

theorem packedK5J3W4634_checked : checkPackedProductPage 5714 5 3 packedK5J3W4634 = true := by
  decide +kernel

private theorem packedK5J3W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4634_checked hwLo hwHi

def packedK5J3W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xbb00a6904d000030bb001a60bb00a6a04d000030bb001a50bb10a6904cf00030bb101a50bb20a6904cf00030bb201a50bb20a6a04cf00030bb201a40bb30a6904ce00030bb301a40bb40a6904ce00030bb401a40bb40a6a04ce00030bb401a30bb50a6a04ce00030bb501a30bb60a6804cc00030bb601a30bb60a6804cc00030bb601a30bb60a6a04cd00030bb601a20bb70a6a04cd00030bb701a20bb80a6804cb00030bb801a20bb80a6904cc00030bb801a10bb90a6904cc00030bb901a10bb90a6904cb00030bb901a10bba0a6904cb00030bba01a10bba0a6a04cb00030bba01a00bbb0a6a04cb00030bbb01a00bbb0a6904ca00030bbb01a00bbc0a6a04ca00030bbc019f0bbd0a6904c900030bbd019f0bbd0a6904c900030bbd019f0bbe0a6904c900030bbe019f0bbf0a6904c900030bbf019e0bbf0a6904c800030bbf019e0bc10a6804c600030bc1019e0bc10a6904c700030bc1019d0bc10a6904c700030bc1019d0bc20a6804c700030bc2019d0bc20a6804c500030bc2019d0bc20a6904c600030bc2019c0bc30a6904c600030bc3019c0bc40a6904c600030bc4019c0bc40a6a04c600030bc4019b⟩

theorem packedK5J3W4670_checked : checkPackedProductPage 5714 5 3 packedK5J3W4670 = true := by
  decide +kernel

private theorem packedK5J3W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4670_checked hwLo hwHi

def packedK5J3W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb9c0a6904da00030b9c01b00b9c0a6904da00030b9c01b00b9d0a6a04da00030b9d01af0b9d0a6904d900030b9d01af0b9d0a6904d900030b9d01af0b9e0a6a04da00030b9e01ae0b9e0a6904d800030b9e01ae0b9f0a6904d800030b9f01ae0ba00a6904d800030ba001ae0ba00a6a04d800030ba001ad0ba10a6a04d800030ba101ad0ba10a6804d600030ba101ad0ba20a6a04d700030ba201ac0ba30a6a04d700030ba301ac0ba30a6904d600030ba301ac0ba40a6804d500030ba401ac0ba40a6a04d600030ba401ab0ba50a6904d500030ba501ab0ba50a6904d500030ba501ab0ba60a6a04d500030ba601aa0ba70a6904d400030ba701aa0ba80a6904d400030ba801aa0ba80a6904d400030ba801aa0ba80a6a04d400030ba801a90ba90a6904d400030ba901a90ba90a6904d300030ba901a90baa0a6a04d300030baa01a80bab0a6a04d300030bab01a80bab0a6904d200030bab01a80bac0a6804d100030bac01a80bad0a6a04d200030bad01a70bad0a6a04d200030bad01a70bad0a6904d100030bad01a70bae0a6a04d100030bae01a60baf0a6a04d100030baf01a60baf0a6904d000030baf01a6⟩

theorem packedK5J3W4706_checked : checkPackedProductPage 5714 5 3 packedK5J3W4706 = true := by
  decide +kernel

private theorem packedK5J3W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4706_checked hwLo hwHi

def packedK5J3W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb860a6a04e500030b8601ba0b870a6904e400030b8701ba0b870a6904e400030b8701ba0b890a6904e300030b8901b90b890a6904e300030b8901b90b890a6904e300030b8901b90b8a0a6804e200030b8a01b90b8a0a6904e300030b8a01b80b8b0a6904e200030b8b01b80b8c0a6904e200030b8c01b80b8d0a6a04e200030b8d01b70b8d0a6904e100030b8d01b70b8d0a6904e100030b8d01b70b8e0a6904e100030b8e01b70b8e0a6a04e100030b8e01b60b900a6904e000030b9001b60b900a6704df00030b9001b60b910a6904e000030b9101b50b910a6804df00030b9101b50b910a6804df00030b9101b50b920a6804df00030b9201b50b930a6904de00030b9301b40b940a6904de00030b9401b40b940a6904de00030b9401b40b940a6a04de00030b9401b30b950a6904dc00030b9501b30b960a6804dc00030b9601b30b960a6804dc00030b9601b30b960a6a04dd00030b9601b20b970a6904dc00030b9701b20b980a6904dc00030b9801b20b990a6a04dc00030b9901b10b990a6904db00030b9901b10b9b0a6804d900030b9b01b10b9b0a6904da00030b9b01b00b9c0a6904da00030b9c01b0⟩

theorem packedK5J3W4742_checked : checkPackedProductPage 5714 5 3 packedK5J3W4742 = true := by
  decide +kernel

private theorem packedK5J3W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4742_checked hwLo hwHi

def packedK5J3W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xb710a6904ef00030b7101c50b720a6a04ef00030b7201c40b720a6a04ef00030b7201c40b730a6904ee00030b7301c40b740a6804ed00030b7401c40b740a6a04ee00030b7401c30b770a6804ec00030b7701c30b770a6804ec00030b7701c30b770a6a04ed00030b7701c20b780a6904eb00030b7801c20b780a6804eb00030b7801c20b780a6804eb00030b7801c20b780a6a04ec00030b7801c10b790a6904eb00030b7901c10b7a0a6904eb00030b7a01c10b7a0a6a04eb00030b7a01c00b7b0a6a04eb00030b7b01c00b7b0a6804ea00030b7b01c00b7c0a6804ea00030b7c01c00b7c0a6904ea00030b7c01bf0b7d0a6904e900030b7d01bf0b7d0a6904e900030b7d01bf0b7e0a6a04e900030b7e01be0b7f0a6a04e900030b7f01be0b7f0a6904e800030b7f01be0b800a6804e700030b8001be0b800a6a04e800030b8001bd0b810a6a04e800030b8101bd0b810a6904e700030b8101bd0b820a6a04e700030b8201bc0b830a6a04e700030b8301bc0b830a6904e600030b8301bc0b840a6a04e600030b8401bb0b850a6a04e600030b8501bb0b850a6904e500030b8501bb0b860a6804e400030b8601bb⟩

theorem packedK5J3W4778_checked : checkPackedProductPage 5714 5 3 packedK5J3W4778 = true := by
  decide +kernel

private theorem packedK5J3W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4778_checked hwLo hwHi

def packedK5J3W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xb5d0a6904fa00030b5d01cf0b5d0a6904f900030b5d01cf0b5e0a6904f800030b5e01cf0b5e0a6a04f900030b5e01ce0b5f0a6a04f900030b5f01ce0b600a6904f800030b6001ce0b600a6a04f800030b6001cd0b610a6904f800030b6101cd0b610a6904f700030b6101cd0b620a6804f600030b6201cd0b620a6a04f700030b6201cc0b630a6a04f700030b6301cc0b640a6904f600030b6401cc0b650a6904f500030b6501cb0b650a6904f500030b6501cb0b660a6904f500030b6601cb0b670a6804f400030b6701cb0b670a6904f400030b6701ca0b670a6904f400030b6701ca0b670a6904f400030b6701ca0b680a6a04f400030b6801c90b690a6a04f400030b6901c90b690a6904f300030b6901c90b6a0a6a04f300030b6a01c80b6a0a6a04f300030b6a01c80b6b0a6904f200030b6b01c80b6c0a6804f100030b6c01c80b6d0a6a04f200030b6d01c70b6d0a6a04f200030b6d01c70b6e0a6904f100030b6e01c70b6e0a6a04f200030b6e01c60b6e0a6904f100030b6e01c60b6f0a6904f000030b6f01c60b700a6904f000030b7001c60b700a6a04f000030b7001c50b710a6a04f000030b7101c5⟩

theorem packedK5J3W4814_checked : checkPackedProductPage 5714 5 3 packedK5J3W4814 = true := by
  decide +kernel

private theorem packedK5J3W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4814_checked hwLo hwHi

def packedK5J3W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xb480a69050400030b4801da0b490a69050400030b4901d90b490a69050300030b4901d90b4a0a69050300030b4a01d90b4a0a69050200030b4a01d80b4b0a68050200030b4b01d80b4b0a68050200030b4b01d80b4c0a6704ff00030b4c01d80b4d0a69050000030b4d01d70b4d0a69050000030b4d01d70b4e0a68050000030b4e01d70b4e0a6a050100030b4e01d60b4f0a69050000030b4f01d60b500a6904ff00030b5001d60b500a6a050000030b5001d50b510a6904ff00030b5101d50b510a6904ff00030b5101d50b520a6904ff00030b5201d50b520a6a04ff00030b5201d40b530a6a04ff00030b5301d40b530a6904fe00030b5301d40b540a6b04ff00030b5401d30b550a6904fd00030b5501d30b550a6904fd00030b5501d30b570a6804fc00030b5701d30b570a6904fc00030b5701d20b570a6904fc00030b5701d20b570a6904fc00030b5701d20b580a6a04fc00030b5801d10b580a6a04fc00030b5801d10b590a6904fb00030b5901d10b5a0a6904fa00030b5a01d10b5a0a6a04fb00030b5a01d00b5b0a6904fa00030b5b01d00b5b0a6904fa00030b5b01d00b5c0a6a04fa00030b5c01cf⟩

theorem packedK5J3W4850_checked : checkPackedProductPage 5714 5 3 packedK5J3W4850 = true := by
  decide +kernel

private theorem packedK5J3W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4850_checked hwLo hwHi

def packedK5J3W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xb330a69050e00030b3301e40b330a69050e00030b3301e40b340a6a050e00030b3401e30b350a6a050e00030b3501e30b360a68050b00030b3601e30b360a68050b00030b3601e30b360a69050c00030b3601e20b370a69050c00030b3701e20b380a68050b00030b3801e20b390a6a050c00030b3901e10b390a69050c00030b3901e10b390a69050b00030b3901e10b3a0a6a050c00030b3a01e00b3b0a6a050b00030b3b01e00b3b0a69050a00030b3b01e00b3c0a69050900030b3c01e00b3d0a69050900030b3d01df0b3d0a69050900030b3d01df0b3d0a69050900030b3d01df0b3e0a69050800030b3e01de0b3f0a69050800030b3f01de0b3f0a69050800030b3f01de0b400a69050800030b4001de0b400a6a050800030b4001dd0b410a69050700030b4101dd0b420a69050700030b4201dd0b420a6a050800030b4201dc0b430a6a050700030b4301dc0b430a69050600030b4301dc0b440a69050600030b4401dc0b440a6a050600030b4401db0b450a69050500030b4501db0b450a69050500030b4501db0b460a6a050500030b4601da0b470a6a050500030b4701da0b470a69050400030b4701da⟩

theorem packedK5J3W4886_checked : checkPackedProductPage 5714 5 3 packedK5J3W4886 = true := by
  decide +kernel

private theorem packedK5J3W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4886_checked hwLo hwHi

def packedK5J3W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xb2c0a6b051300030b2c01e70b2d0a6a051200030b2d01e70b2d0a6a051200030b2d01e70b2d0a69051100030b2d01e70b2e0a69051100030b2e01e70b2e0a6a051100030b2e01e60b2f0a69051000030b2f01e60b2f0a69051000030b2f01e60b300a6a051100030b3001e50b310a6a051000030b3101e50b310a69050f00030b3101e50b320a69050f00030b3201e50b330a69050e00030b3301e4⟩

theorem packedK5J3W4922_checked : checkPackedProductPage 5714 5 3 packedK5J3W4922 = true := by
  decide +kernel

private theorem packedK5J3W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4922_checked hwLo hwHi

theorem product_rows_k5_j3_covered5714 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 3 row = true := by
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
  ⟨4598, 36, 3, 0xbd90aac04e700030bd901910bda0aad04e800030bda01900bdb0aad04e800030bdb01900bdb0aac04e700030bdb01900bdc0aac04e600030bdc01900bdc0aad04e700030bdc018f0bde0aac04e500030bde018f0bde0aac04e500030bde018f0bde0aad04e600030bde018e0bdf0aad04e600030bdf018e0be00aad04e500030be0018e0be00aad04e500030be0018e0be10aad04e400030be1018d0be20aad04e400030be2018d0be20aac04e400030be2018d0be20aad04e400030be2018c0be30aad04e400030be3018c0be30aac04e200030be3018c0be40aae04e300030be4018b0be50aad04e200030be5018b0be50aad04e200030be5018b0be60aad04e200030be6018b0be60aad04e200030be6018a0be80aac04e000030be8018a0be80aac04e000030be8018a0be80aad04e100030be801890be90aad04e100030be901890be90aad04e100030be901890bea0aac04df00030bea01890bea0aad04e000030bea01880bec0aac04df00030bec01880bec0aac04df00030bec01880bec0aad04df00030bec01870bed0aad04df00030bed01870bed0aad04de00030bed01870bee0aac04dd00030bee0187⟩

theorem packedK5J4W4598_checked : checkPackedProductPage 5714 5 4 packedK5J4W4598 = true := by
  decide +kernel

private theorem packedK5J4W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4598_checked hwLo hwHi

def packedK5J4W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xbc50aad04f300030bc5019b0bc50aad04f200030bc5019b0bc60aac04f100030bc6019b0bc70aad04f200030bc7019a0bc70aad04f100030bc7019a0bc80aac04f000030bc8019a0bc80aad04f100030bc801990bca0aad04f000030bca01990bca0aac04f000030bca01990bca0aab04ef00030bca01990bca0aad04f000030bca01980bcb0aac04ef00030bcb01980bcb0aac04ef00030bcb01980bcc0aad04ef00030bcc01970bcd0aad04ef00030bcd01970bce0aad04ee00030bce01970bce0aad04ee00030bce01960bd00aad04ed00030bd001960bd00aac04ec00030bd001960bd10aab04ec00030bd101960bd10aad04ed00030bd101950bd10aac04ec00030bd101950bd10aac04ec00030bd101950bd30aac04eb00030bd301940bd40aac04eb00030bd401940bd40aac04ea00030bd401940bd40aac04ea00030bd401940bd50aad04ea00030bd501930bd50aad04ea00030bd501930bd60aac04e900030bd601930bd60aad04ea00030bd601920bd70aad04e900030bd701920bd70aad04e900030bd701920bd80aab04e800030bd801920bd80aac04e900030bd801910bd90aac04e900030bd90191⟩

theorem packedK5J4W4634_checked : checkPackedProductPage 5714 5 4 packedK5J4W4634 = true := by
  decide +kernel

private theorem packedK5J4W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4634_checked hwLo hwHi

def packedK5J4W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xbb00aac04fd00030bb001a60bb00aad04fd00030bb001a50bb10aad04fc00030bb101a50bb20aac04fc00030bb201a50bb20aad04fc00030bb201a40bb30aad04fb00030bb301a40bb40aac04fb00030bb401a40bb40aad04fb00030bb401a30bb50aad04fb00030bb501a30bb60aac04f900030bb601a30bb60aac04f900030bb601a30bb60aad04fa00030bb601a20bb70aad04fa00030bb701a20bb80aac04f800030bb801a20bb80aad04f900030bb801a10bb90aac04f900030bb901a10bb90aac04f800030bb901a10bba0aac04f800030bba01a10bba0aad04f800030bba01a00bbb0aad04f800030bbb01a00bbb0aad04f700030bbb01a00bbc0aad04f700030bbc019f0bbd0aad04f600030bbd019f0bbd0aac04f600030bbd019f0bbe0aac04f600030bbe019f0bbf0aad04f600030bbf019e0bbf0aad04f500030bbf019e0bc10aab04f300030bc1019e0bc10aad04f400030bc1019d0bc10aad04f400030bc1019d0bc20aad04f400030bc2019d0bc20aab04f200030bc2019d0bc20aac04f300030bc2019c0bc30aac04f300030bc3019c0bc40aac04f300030bc4019c0bc40aad04f300030bc4019b⟩

theorem packedK5J4W4670_checked : checkPackedProductPage 5714 5 4 packedK5J4W4670 = true := by
  decide +kernel

private theorem packedK5J4W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4670_checked hwLo hwHi

def packedK5J4W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xb9c0aad050700030b9c01b00b9c0aac050700030b9c01b00b9d0aad050700030b9d01af0b9d0aad050600030b9d01af0b9d0aac050600030b9d01af0b9e0aae050700030b9e01ae0b9e0aad050500030b9e01ae0b9f0aad050500030b9f01ae0ba00aad050500030ba001ae0ba00aad050500030ba001ad0ba10aac050500030ba101ad0ba10aac050300030ba101ad0ba20aad050400030ba201ac0ba30aad050400030ba301ac0ba30aad050300030ba301ac0ba40aac050200030ba401ac0ba40aad050300030ba401ab0ba50aad050200030ba501ab0ba50aad050200030ba501ab0ba60aad050200030ba601aa0ba70aac050100030ba701aa0ba80aac050100030ba801aa0ba80aac050100030ba801aa0ba80aad050100030ba801a90ba90aad050100030ba901a90ba90aac050000030ba901a90baa0aad050000030baa01a80bab0aad050000030bab01a80bab0aad04ff00030bab01a80bac0aac04fe00030bac01a80bad0aad04ff00030bad01a70bad0aad04ff00030bad01a70bad0aad04fe00030bad01a70bae0aad04fe00030bae01a60baf0aad04fe00030baf01a60baf0aad04fd00030baf01a6⟩

theorem packedK5J4W4706_checked : checkPackedProductPage 5714 5 4 packedK5J4W4706 = true := by
  decide +kernel

private theorem packedK5J4W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4706_checked hwLo hwHi

def packedK5J4W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xb860aad051200030b8601ba0b870aad051100030b8701ba0b870aad051100030b8701ba0b890aad051000030b8901b90b890aac051000030b8901b90b890aac051000030b8901b90b8a0aac050f00030b8a01b90b8a0aad051000030b8a01b80b8b0aad050f00030b8b01b80b8c0aad050f00030b8c01b80b8d0aad050f00030b8d01b70b8d0aad050e00030b8d01b70b8d0aac050e00030b8d01b70b8e0aac050e00030b8e01b70b8e0aad050e00030b8e01b60b900aad050d00030b9001b60b900aac050c00030b9001b60b910aad050d00030b9101b50b910aac050c00030b9101b50b910aac050c00030b9101b50b920aac050c00030b9201b50b930aac050b00030b9301b40b940aac050b00030b9401b40b940aac050b00030b9401b40b940aad050b00030b9401b30b950aac050900030b9501b30b960aac050900030b9601b30b960aac050900030b9601b30b960aad050a00030b9601b20b970aac050900030b9701b20b980aac050900030b9801b20b990aad050900030b9901b10b990aad050800030b9901b10b9b0aac050600030b9b01b10b9b0aad050700030b9b01b00b9c0aad050700030b9c01b0⟩

theorem packedK5J4W4742_checked : checkPackedProductPage 5714 5 4 packedK5J4W4742 = true := by
  decide +kernel

private theorem packedK5J4W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4742_checked hwLo hwHi

def packedK5J4W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xb710aac051c00030b7101c50b720aad051c00030b7201c40b720aad051c00030b7201c40b730aac051b00030b7301c40b740aac051a00030b7401c40b740aac051b00030b7401c30b770aac051900030b7701c30b770aac051900030b7701c30b770aad051a00030b7701c20b780aac051800030b7801c20b780aac051800030b7801c20b780aab051800030b7801c20b780aad051900030b7801c10b790aac051800030b7901c10b7a0aac051800030b7a01c10b7a0aad051800030b7a01c00b7b0aad051800030b7b01c00b7b0aac051700030b7b01c00b7c0aac051700030b7c01c00b7c0aad051700030b7c01bf0b7d0aac051600030b7d01bf0b7d0aac051600030b7d01bf0b7e0aad051600030b7e01be0b7f0aad051600030b7f01be0b7f0aac051500030b7f01be0b800aac051400030b8001be0b800aad051500030b8001bd0b810aad051500030b8101bd0b810aad051400030b8101bd0b820aad051400030b8201bc0b830aad051400030b8301bc0b830aad051300030b8301bc0b840aad051300030b8401bb0b850aad051300030b8501bb0b850aac051200030b8501bb0b860aac051100030b8601bb⟩

theorem packedK5J4W4778_checked : checkPackedProductPage 5714 5 4 packedK5J4W4778 = true := by
  decide +kernel

private theorem packedK5J4W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4778_checked hwLo hwHi

def packedK5J4W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xb5d0aad052700030b5d01cf0b5d0aac052600030b5d01cf0b5e0aab052500030b5e01cf0b5e0aad052600030b5e01ce0b5f0aad052600030b5f01ce0b600aac052500030b6001ce0b600aad052500030b6001cd0b610aad052500030b6101cd0b610aad052400030b6101cd0b620aac052300030b6201cd0b620aad052400030b6201cc0b630aad052400030b6301cc0b640aad052300030b6401cc0b650aad052200030b6501cb0b650aad052200030b6501cb0b660aac052200030b6601cb0b670aac052100030b6701cb0b670aac052100030b6701ca0b670aac052100030b6701ca0b670aac052100030b6701ca0b680aad052100030b6801c90b690aad052100030b6901c90b690aad052000030b6901c90b6a0aad052000030b6a01c80b6a0aad052000030b6a01c80b6b0aac051f00030b6b01c80b6c0aac051e00030b6c01c80b6d0aad051f00030b6d01c70b6d0aad051f00030b6d01c70b6e0aac051e00030b6e01c70b6e0aae051f00030b6e01c60b6e0aad051e00030b6e01c60b6f0aac051d00030b6f01c60b700aac051d00030b7001c60b700aad051d00030b7001c50b710aad051d00030b7101c5⟩

theorem packedK5J4W4814_checked : checkPackedProductPage 5714 5 4 packedK5J4W4814 = true := by
  decide +kernel

private theorem packedK5J4W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4814_checked hwLo hwHi

def packedK5J4W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xb480aac053100030b4801da0b490aad053100030b4901d90b490aac053000030b4901d90b4a0aac053000030b4a01d90b4a0aac052f00030b4a01d80b4b0aac052f00030b4b01d80b4b0aac052f00030b4b01d80b4c0aab052c00030b4c01d80b4d0aac052d00030b4d01d70b4d0aac052d00030b4d01d70b4e0aac052d00030b4e01d70b4e0aad052e00030b4e01d60b4f0aad052d00030b4f01d60b500aac052c00030b5001d60b500aad052d00030b5001d50b510aad052c00030b5101d50b510aad052c00030b5101d50b520aad052c00030b5201d50b520aad052c00030b5201d40b530aad052c00030b5301d40b530aac052b00030b5301d40b540aae052c00030b5401d30b550aad052a00030b5501d30b550aad052a00030b5501d30b570aac052900030b5701d30b570aad052900030b5701d20b570aad052900030b5701d20b570aad052900030b5701d20b580aad052900030b5801d10b580aad052900030b5801d10b590aac052800030b5901d10b5a0aac052700030b5a01d10b5a0aad052800030b5a01d00b5b0aad052700030b5b01d00b5b0aac052700030b5b01d00b5c0aad052700030b5c01cf⟩

theorem packedK5J4W4850_checked : checkPackedProductPage 5714 5 4 packedK5J4W4850 = true := by
  decide +kernel

private theorem packedK5J4W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4850_checked hwLo hwHi

def packedK5J4W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xb330aad053b00030b3301e40b330aad053b00030b3301e40b340aad053b00030b3401e30b350aad053b00030b3501e30b360aab053800030b3601e30b360aab053800030b3601e30b360aad053900030b3601e20b370aad053900030b3701e20b380aac053800030b3801e20b390aad053900030b3901e10b390aad053900030b3901e10b390aac053800030b3901e10b3a0aae053900030b3a01e00b3b0aad053800030b3b01e00b3b0aad053700030b3b01e00b3c0aab053600030b3c01e00b3d0aac053600030b3d01df0b3d0aac053600030b3d01df0b3d0aac053600030b3d01df0b3e0aad053500030b3e01de0b3f0aad053500030b3f01de0b3f0aad053500030b3f01de0b400aac053500030b4001de0b400aad053500030b4001dd0b410aad053400030b4101dd0b420aad053400030b4201dd0b420aae053500030b4201dc0b430aad053400030b4301dc0b430aac053300030b4301dc0b440aac053300030b4401dc0b440aad053300030b4401db0b450aad053200030b4501db0b450aad053200030b4501db0b460aad053200030b4601da0b470aad053200030b4701da0b470aad053100030b4701da⟩

theorem packedK5J4W4886_checked : checkPackedProductPage 5714 5 4 packedK5J4W4886 = true := by
  decide +kernel

private theorem packedK5J4W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4886_checked hwLo hwHi

def packedK5J4W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xb2c0aae054000030b2c01e70b2d0aad053f00030b2d01e70b2d0aad053f00030b2d01e70b2d0aad053e00030b2d01e70b2e0aac053e00030b2e01e70b2e0aad053e00030b2e01e60b2f0aad053d00030b2f01e60b2f0aac053d00030b2f01e60b300aae053e00030b3001e50b310aad053d00030b3101e50b310aad053c00030b3101e50b320aac053c00030b3201e50b330aad053b00030b3301e4⟩

theorem packedK5J4W4922_checked : checkPackedProductPage 5714 5 4 packedK5J4W4922 = true := by
  decide +kernel

private theorem packedK5J4W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4922_checked hwLo hwHi

theorem product_rows_k5_j4_covered5714 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 5714 5 4 row = true := by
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

end OMA.Erdos1052Z11ProductTerminalRows5714
