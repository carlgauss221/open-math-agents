import Erdos1052Z11PackedProductTerminalPages

namespace OMA.Erdos1052Z11ProductTerminalRows6098

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11PackedProductTerminalPages

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

def packedK1J0W4067 : PackedProductTerminalPage :=
  ⟨4067, 36, 3, 0xe8c0c6f04fb00030e8c00f70e8d0c6e04fa00030e8d00f70e8e0c6e04fa00030e8e00f70e8e0c6f04f900030e8e00f60e8f0c6f04f900030e8f00f60e8f0c6f04f900030e8f00f60e910c6f04f900030e9100f50e910c6f04f900030e9100f50e910c6f04f800030e9100f50e920c6e04f600030e9200f50e940c6e04f600030e9400f40e950c6e04f600030e9500f40e950c6e04f600030e9500f40e950c6f04f700030e9500f30e960c6f04f600030e9600f30e960c6f04f600030e9600f30e960c6d04f400030e9600f30e960c6f04f500030e9600f20e970c6f04f500030e9700f20e970c6e04f500030e9700f20e980c6f04f500030e9800f10e990c6f04f500030e9900f10e990c6e04f400030e9900f10e9a0c6e04f300030e9a00f10e9b0c6f04f400030e9b00f00e9b0c6f04f300030e9b00f00e9c0c6e04f300030e9c00f00e9c0c6f04f300030e9c00ef0e9d0c6f04f200030e9d00ef0e9d0c6f04f200030e9d00ef0e9e0c6d04f100030e9e00ef0e9e0c6e04f200030e9e00ee0e9f0c6e04f100030e9f00ee0ea00c6e04f100030ea000ee0ea00c6f04f100030ea000ed0ea10c6f04f100030ea100ed⟩

theorem packedK1J0W4067_checked : checkPackedProductPage 6098 1 0 packedK1J0W4067 = true := by
  decide +kernel

private theorem packedK1J0W4067_covered {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4103) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4067_checked hwLo hwHi

def packedK1J0W4103 : PackedProductTerminalPage :=
  ⟨4103, 36, 3, 0xe780c6f050500030e7801020e780c6f050400030e7801010e790c6f050400030e7901010e7a0c6e050300030e7a01010e7a0c6f050400030e7a01000e7b0c6f050300030e7b01000e7c0c6e050300030e7c01000e7c0c6e050300030e7c01000e7c0c6f050300030e7c00ff0e7d0c6f050300030e7d00ff0e7d0c6e050100030e7d00ff0e7e0c6f050200030e7e00fe0e7f0c6f050200030e7f00fe0e7f0c6f050100030e7f00fe0e800c6e050000030e8000fe0e800c6f050100030e8000fd0e820c6f050000030e8200fd0e820c6f050000030e8200fd0e820c6f050000030e8200fc0e830c6f050000030e8300fc0e830c6e04ff00030e8300fc0e850c6d04fd00030e8500fc0e850c6f04fe00030e8500fb0e860c6f04fe00030e8600fb0e860c6f04fe00030e8600fb0e860c6f04fe00030e8600fa0e870c6f04fe00030e8700fa0e870c6f04fd00030e8700fa0e880c6e04fc00030e8800fa0e880c6f04fd00030e8800f90e890c6f04fc00030e8900f90e8a0c6f04fc00030e8a00f90e8b0c6f04fb00030e8b00f80e8b0c6f04fb00030e8b00f80e8c0c6e04fa00030e8c00f80e8c0c6f04fb00030e8c00f7⟩

theorem packedK1J0W4103_checked : checkPackedProductPage 6098 1 0 packedK1J0W4103 = true := by
  decide +kernel

private theorem packedK1J0W4103_covered {w : ℕ} (hwLo : 4103 ≤ w) (hwHi : w < 4139) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4103_checked hwLo hwHi

def packedK1J0W4139 : PackedProductTerminalPage :=
  ⟨4139, 36, 3, 0xe630c6f050f00030e63010c0e640c6e050e00030e64010c0e640c6f050f00030e64010b0e650c6f050f00030e65010b0e660c6f050e00030e66010b0e660c6e050d00030e66010b0e660c6f050e00030e66010a0e670c6f050e00030e67010a0e670c6d050b00030e67010a0e680c6f050c00030e6801090e690c6f050c00030e6901090e690c6f050c00030e6901090e6a0c6e050c00030e6a01090e6a0c6f050b00030e6a01080e6b0c6f050b00030e6b01080e6c0c6e050a00030e6c01080e6d0c6f050b00030e6d01070e6d0c6f050b00030e6d01070e6d0c6e050a00030e6d01070e6e0c6e050a00030e6e01070e6e0c6f050a00030e6e01060e6f0c6f050a00030e6f01060e710c6e050800030e7101060e710c6f050900030e7101050e710c6f050800030e7101050e720c6f050800030e7201050e720c6d050500030e7201050e720c6e050600030e7201040e730c6e050600030e7301040e730c6e050600030e7301040e740c6f050700030e7401030e750c6f050600030e7501030e760c6f050600030e7601030e760c6f050600030e7601020e770c6f050600030e7701020e770c6f050500030e770102⟩

theorem packedK1J0W4139_checked : checkPackedProductPage 6098 1 0 packedK1J0W4139 = true := by
  decide +kernel

private theorem packedK1J0W4139_covered {w : ℕ} (hwLo : 4139 ≤ w) (hwHi : w < 4175) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4139_checked hwLo hwHi

def packedK1J0W4175 : PackedProductTerminalPage :=
  ⟨4175, 21, 3, 0xe570c6f051600030e5701120e580c6f051500030e5801120e580c6e051500030e5801120e590c6f051500030e5901110e590c6f051400030e5901110e5a0c6e051300030e5a01110e5b0c6f051400030e5b01100e5b0c6f051400030e5b01100e5b0c6e051300030e5b01100e5c0c70051400030e5c010f0e5e0c6f051200030e5e010f0e5e0c6f051200030e5e010f0e5e0c6e051100030e5e010f0e5f0c6f051200030e5f010e0e5f0c6e051100030e5f010e0e5f0c6e051100030e5f010e0e600c6f051100030e60010d0e600c6f051100030e60010d0e610c6e051000030e61010d0e630c6e050f00030e63010d0e630c6f051000030e63010c⟩

theorem packedK1J0W4175_checked : checkPackedProductPage 6098 1 0 packedK1J0W4175 = true := by
  decide +kernel

private theorem packedK1J0W4175_covered {w : ℕ} (hwLo : 4175 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 1 0 row = true := by
  exact packed_product_page_covers_weight packedK1J0W4175_checked hwLo hwHi

theorem product_rows_k1_j0_covered6098 {w : ℕ} (hwLo : 4067 ≤ w) (hwHi : w < 4196) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 1 0 row = true := by
  by_cases hBefore4103 : w < 4103
  · exact packedK1J0W4067_covered hwLo hBefore4103
  by_cases hBefore4139 : w < 4139
  · exact packedK1J0W4103_covered (Nat.le_of_not_gt hBefore4103) hBefore4139
  by_cases hBefore4175 : w < 4175
  · exact packedK1J0W4139_covered (Nat.le_of_not_gt hBefore4139) hBefore4175
  exact packedK1J0W4175_covered (Nat.le_of_not_gt hBefore4175) hwHi

def packedK2J0W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xe420bec04c900030e42011c0e430beb04c700030e43011c0e430beb04c700030e43011c0e440beb04c700030e44011c0e450beb04c700030e45011b0e450beb04c600030e45011b0e450beb04c600030e45011b0e470bec04c600030e47011a0e470beb04c500030e47011a0e480beb04c500030e48011a0e480beb04c500030e48011a0e480beb04c500030e4801190e490beb04c400030e4901190e490bea04c400030e4901190e4a0bec04c500030e4a01180e4b0beb04c400030e4b01180e4d0bea04c200030e4d01180e4d0be904c100030e4d01180e4e0beb04c200030e4e01170e4e0bea04c200030e4e01170e4e0bea04c200030e4e01170e4f0beb04c200030e4f01160e4f0beb04c200030e4f01160e4f0bea04c000030e4f01160e500bea04c000030e5001160e500beb04c000030e5001150e510beb04c000030e5101150e540bea04be00030e5401150e540beb04bf00030e5401140e540bea04be00030e5401140e540bea04be00030e5401140e550bea04be00030e5501140e550beb04bf00030e5501130e550beb04be00030e5501130e560bea04be00030e5601130e560beb04be00030e560112⟩

theorem packedK2J0W4196_checked : checkPackedProductPage 6098 2 0 packedK2J0W4196 = true := by
  decide +kernel

private theorem packedK2J0W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4196_checked hwLo hwHi

def packedK2J0W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xe2d0beb04d200030e2d01270e2e0bea04d200030e2e01270e2e0beb04d200030e2e01260e2f0bea04d100030e2f01260e300bea04d100030e3001260e300beb04d100030e3001250e310beb04d100030e3101250e310beb04d100030e3101250e320bea04cf00030e3201250e320beb04d000030e3201240e330beb04d000030e3301240e330bea04cf00030e3301240e340beb04cf00030e3401230e340beb04cf00030e3401230e350bea04ce00030e3501230e360bea04ce00030e3601230e370beb04ce00030e3701220e370beb04cd00030e3701220e380bea04cd00030e3801220e380beb04cd00030e3801210e390beb04cd00030e3901210e390beb04cc00030e3901210e3a0beb04cc00030e3a01210e3a0beb04cc00030e3a01200e3b0beb04cb00030e3b01200e3c0bea04cb00030e3c01200e3c0bec04cc00030e3c011f0e3d0beb04ca00030e3d011f0e3d0beb04ca00030e3d011f0e3e0bea04ca00030e3e011f0e3e0beb04c900030e3e011e0e400beb04c900030e40011e0e400beb04c900030e40011e0e400beb04c900030e40011d0e410beb04c900030e41011d0e410bea04c800030e41011d⟩

theorem packedK2J0W4232_checked : checkPackedProductPage 6098 2 0 packedK2J0W4232 = true := by
  decide +kernel

private theorem packedK2J0W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4232_checked hwLo hwHi

def packedK2J0W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xe180beb04dd00030e1801310e190bea04dc00030e1901310e190bea04dc00030e1901310e1a0beb04dc00030e1a01300e1b0beb04dc00030e1b01300e1d0bea04da00030e1d01300e1d0bea04da00030e1d01300e1d0beb04db00030e1d012f0e1e0beb04da00030e1e012f0e1e0bea04d900030e1e012f0e1e0beb04da00030e1e012e0e1f0beb04d900030e1f012e0e1f0bea04d900030e1f012e0e200bea04d900030e20012e0e200beb04d900030e20012d0e210beb04d900030e21012d0e220bea04d800030e22012d0e220beb04d800030e22012c0e230beb04d800030e23012c0e230beb04d700030e23012c0e240bea04d700030e24012c0e250beb04d700030e25012b0e250beb04d700030e25012b0e250bea04d600030e25012b0e260beb04d600030e26012a0e280bea04d500030e28012a0e280bea04d500030e28012a0e280bea04d500030e28012a0e280beb04d400030e2801290e290beb04d400030e2901290e2a0bea04d400030e2a01290e2b0beb04d400030e2b01280e2b0beb04d400030e2b01280e2c0bea04d300030e2c01280e2c0beb04d300030e2c01270e2c0beb04d200030e2c0127⟩

theorem packedK2J0W4268_checked : checkPackedProductPage 6098 2 0 packedK2J0W4268 = true := by
  decide +kernel

private theorem packedK2J0W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4268_checked hwLo hwHi

def packedK2J0W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xe0f0beb04e200030e0f01360e100beb04e100030e1001360e100bea04e100030e1001360e100beb04e100030e1001350e120beb04e000030e1201350e120beb04e000030e1201350e120beb04e000030e1201340e120beb04e000030e1201340e130bea04df00030e1301340e140bea04df00030e1401340e150beb04df00030e1501330e150beb04df00030e1501330e160bea04dd00030e1601330e160beb04de00030e1601320e170beb04de00030e1701320e170beb04dd00030e1701320e180beb04dd00030e180132⟩

theorem packedK2J0W4304_checked : checkPackedProductPage 6098 2 0 packedK2J0W4304 = true := by
  decide +kernel

private theorem packedK2J0W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 0 row = true := by
  exact packed_product_page_covers_weight packedK2J0W4304_checked hwLo hwHi

theorem product_rows_k2_j0_covered6098 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 0 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J0W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J0W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J0W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J0W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK2J1W4196 : PackedProductTerminalPage :=
  ⟨4196, 36, 3, 0xe420c2f04f600030e42011c0e430c2e04f400030e43011c0e430c2e04f400030e43011c0e440c2e04f400030e44011c0e450c2f04f400030e45011b0e450c2e04f300030e45011b0e450c2e04f300030e45011b0e470c2f04f300030e47011a0e470c2e04f200030e47011a0e480c2e04f200030e48011a0e480c2e04f200030e48011a0e480c2f04f200030e4801190e490c2e04f100030e4901190e490c2e04f100030e4901190e4a0c2f04f200030e4a01180e4b0c2f04f100030e4b01180e4d0c2e04ef00030e4d01180e4d0c2c04ee00030e4d01180e4e0c2e04ef00030e4e01170e4e0c2e04ef00030e4e01170e4e0c2e04ef00030e4e01170e4f0c2f04ef00030e4f01160e4f0c2f04ef00030e4f01160e4f0c2d04ed00030e4f01160e500c2d04ed00030e5001160e500c2e04ed00030e5001150e510c2e04ed00030e5101150e540c2d04eb00030e5401150e540c2e04ec00030e5401140e540c2e04eb00030e5401140e540c2d04eb00030e5401140e550c2d04eb00030e5501140e550c2f04ec00030e5501130e550c2e04eb00030e5501130e560c2e04eb00030e5601130e560c2f04eb00030e560112⟩

theorem packedK2J1W4196_checked : checkPackedProductPage 6098 2 1 packedK2J1W4196 = true := by
  decide +kernel

private theorem packedK2J1W4196_covered {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4232) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4196_checked hwLo hwHi

def packedK2J1W4232 : PackedProductTerminalPage :=
  ⟨4232, 36, 3, 0xe2d0c2e04ff00030e2d01270e2e0c2e04ff00030e2e01270e2e0c2f04ff00030e2e01260e2f0c2e04fe00030e2f01260e300c2e04fe00030e3001260e300c2f04fe00030e3001250e310c2f04fe00030e3101250e310c2f04fe00030e3101250e320c2d04fc00030e3201250e320c2e04fd00030e3201240e330c2e04fd00030e3301240e330c2e04fc00030e3301240e340c2f04fc00030e3401230e340c2f04fc00030e3401230e350c2e04fb00030e3501230e360c2d04fb00030e3601230e370c2e04fb00030e3701220e370c2e04fa00030e3701220e380c2e04fa00030e3801220e380c2f04fa00030e3801210e390c2f04fa00030e3901210e390c2e04f900030e3901210e3a0c2e04f900030e3a01210e3a0c2f04f900030e3a01200e3b0c2e04f800030e3b01200e3c0c2e04f800030e3c01200e3c0c2f04f900030e3c011f0e3d0c2e04f700030e3d011f0e3d0c2e04f700030e3d011f0e3e0c2e04f700030e3e011f0e3e0c2e04f600030e3e011e0e400c2e04f600030e40011e0e400c2e04f600030e40011e0e400c2f04f600030e40011d0e410c2f04f600030e41011d0e410c2e04f500030e41011d⟩

theorem packedK2J1W4232_checked : checkPackedProductPage 6098 2 1 packedK2J1W4232 = true := by
  decide +kernel

private theorem packedK2J1W4232_covered {w : ℕ} (hwLo : 4232 ≤ w) (hwHi : w < 4268) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4232_checked hwLo hwHi

def packedK2J1W4268 : PackedProductTerminalPage :=
  ⟨4268, 36, 3, 0xe180c2f050a00030e1801310e190c2e050900030e1901310e190c2e050900030e1901310e1a0c2f050900030e1a01300e1b0c2f050900030e1b01300e1d0c2d050700030e1d01300e1d0c2d050700030e1d01300e1d0c2f050800030e1d012f0e1e0c2e050700030e1e012f0e1e0c2d050600030e1e012f0e1e0c2f050700030e1e012e0e1f0c2e050600030e1f012e0e1f0c2e050600030e1f012e0e200c2e050600030e20012e0e200c2f050600030e20012d0e210c2f050600030e21012d0e220c2e050500030e22012d0e220c2e050500030e22012c0e230c2e050500030e23012c0e230c2e050400030e23012c0e240c2e050400030e24012c0e250c2e050400030e25012b0e250c2e050400030e25012b0e250c2e050300030e25012b0e260c2f050300030e26012a0e280c2e050200030e28012a0e280c2e050200030e28012a0e280c2e050200030e28012a0e280c2e050100030e2801290e290c2e050100030e2901290e2a0c2e050100030e2a01290e2b0c2e050100030e2b01280e2b0c2e050100030e2b01280e2c0c2e050000030e2c01280e2c0c2f050000030e2c01270e2c0c2e04ff00030e2c0127⟩

theorem packedK2J1W4268_checked : checkPackedProductPage 6098 2 1 packedK2J1W4268 = true := by
  decide +kernel

private theorem packedK2J1W4268_covered {w : ℕ} (hwLo : 4268 ≤ w) (hwHi : w < 4304) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4268_checked hwLo hwHi

def packedK2J1W4304 : PackedProductTerminalPage :=
  ⟨4304, 17, 3, 0xe0f0c2f050f00030e0f01360e100c2e050e00030e1001360e100c2e050e00030e1001360e100c2f050e00030e1001350e120c2e050d00030e1201350e120c2e050d00030e1201350e120c2f050d00030e1201340e120c2f050d00030e1201340e130c2e050c00030e1301340e140c2e050c00030e1401340e150c2f050c00030e1501330e150c2e050c00030e1501330e160c2d050a00030e1601330e160c2f050b00030e1601320e170c2f050b00030e1701320e170c2e050a00030e1701320e180c2e050a00030e180132⟩

theorem packedK2J1W4304_checked : checkPackedProductPage 6098 2 1 packedK2J1W4304 = true := by
  decide +kernel

private theorem packedK2J1W4304_covered {w : ℕ} (hwLo : 4304 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 1 row = true := by
  exact packed_product_page_covers_weight packedK2J1W4304_checked hwLo hwHi

theorem product_rows_k2_j1_covered6098 {w : ℕ} (hwLo : 4196 ≤ w) (hwHi : w < 4321) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 2 1 row = true := by
  by_cases hBefore4232 : w < 4232
  · exact packedK2J1W4196_covered hwLo hBefore4232
  by_cases hBefore4268 : w < 4268
  · exact packedK2J1W4232_covered (Nat.le_of_not_gt hBefore4232) hBefore4268
  by_cases hBefore4304 : w < 4304
  · exact packedK2J1W4268_covered (Nat.le_of_not_gt hBefore4268) hBefore4304
  exact packedK2J1W4304_covered (Nat.le_of_not_gt hBefore4304) hwHi

def packedK3J0W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xdfb0bab04c000030dfb01410dfb0bac04c100030dfb01400dfb0bac04c100030dfb01400dfc0bac04c100030dfc01400dfc0bac04c100030dfc013f0dfc0bac04c100030dfc013f0dfd0bac04c000030dfd013f0dfe0bab04bf00030dfe013f0dfe0bac04c000030dfe013e0dff0bab04bf00030dff013e0dff0bab04bf00030dff013e0e000bac04bf00030e00013d0e000bac04bf00030e00013d0e010bac04be00030e01013d0e020bab04bd00030e02013d0e020bac04be00030e02013c0e030bac04be00030e03013c0e040bac04bd00030e04013c0e050bac04bc00030e05013b0e050bac04bc00030e05013b0e050bab04bc00030e05013b0e060bab04bc00030e06013b0e070bac04bb00030e07013a0e070bac04bb00030e07013a0e080bac04bb00030e08013a0e080bac04bb00030e0801390e090bac04bb00030e0901390e090bac04ba00030e0901390e0a0bab04ba00030e0a01390e0a0bac04ba00030e0a01380e0b0bab04ba00030e0b01380e0c0bab04b900030e0c01380e0c0bac04b900030e0c01370e0d0bac04b900030e0d01370e0d0bac04b800030e0d01370e0e0bab04b700030e0e0137⟩

theorem packedK3J0W4321_checked : checkPackedProductPage 6098 3 0 packedK3J0W4321 = true := by
  decide +kernel

private theorem packedK3J0W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4321_checked hwLo hwHi

def packedK3J0W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xde50bac04cc00030de5014b0de50bac04cc00030de5014b0de70bac04cc00030de7014a0de70bac04cb00030de7014a0de70bab04cb00030de7014a0de90bab04c900030de9014a0dea0bab04ca00030dea01490dea0bab04ca00030dea01490dea0bab04c900030dea01490deb0bac04ca00030deb01480deb0bac04ca00030deb01480deb0bac04c900030deb01480dec0bab04c800030dec01480dec0bac04c900030dec01470ded0bab04c900030ded01470dee0bab04c800030dee01470def0bac04c800030def01460def0bac04c700030def01460df00bab04c700030df001460df00bab04c700030df001460df00bac04c700030df001450df10bac04c700030df101450df10bab04c600030df101450df20bac04c600030df201440df30bac04c600030df301440df30bab04c500030df301440df40bab04c500030df401440df40bab04c200030df401430df50bab04c200030df501430df60bab04c200030df601430df60bac04c300030df601420df70bac04c300030df701420df70bac04c300030df701420df80bad04c400030df801410df90bac04c300030df901410dfa0bab04c100030dfa0141⟩

theorem packedK3J0W4357_checked : checkPackedProductPage 6098 3 0 packedK3J0W4357 = true := by
  decide +kernel

private theorem packedK3J0W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4357_checked hwLo hwHi

def packedK3J0W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xdd00bac04d700030dd001550dd00bac04d700030dd001550dd10bac04d600030dd101550dd20baa04d400030dd201550dd20bac04d500030dd201540dd30bac04d500030dd301540dd30bac04d500030dd301540dd40bac04d500030dd401530dd50bac04d500030dd501530dd60bac04d400030dd601530dd60bac04d400030dd601530dd60bac04d400030dd601520dd70bac04d300030dd701520dd80bac04d300030dd801520dd80bac04d300030dd801510dd90bac04d200030dd901510dda0bac04d200030dda01510dda0bac04d200030dda01510ddb0bac04d200030ddb01500ddb0bac04d200030ddb01500ddc0bab04d100030ddc01500ddc0bac04d100030ddc014f0ddd0bac04d100030ddd014f0ddd0bac04d000030ddd014f0dde0bab04d000030dde014f0ddf0bac04cf00030ddf014e0de00bab04cf00030de0014e0de00bab04cf00030de0014e0de00bac04cf00030de0014d0de10baa04cd00030de1014d0de10baa04cd00030de1014d0de20bac04ce00030de2014c0de20bab04cd00030de2014c0de30bab04cd00030de3014c0de40bab04cc00030de4014c0de40bac04cd00030de4014b⟩

theorem packedK3J0W4393_checked : checkPackedProductPage 6098 3 0 packedK3J0W4393 = true := by
  decide +kernel

private theorem packedK3J0W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4393_checked hwLo hwHi

def packedK3J0W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xdc40bab04dd00030dc4015c0dc40bac04dd00030dc4015b0dc50bac04dd00030dc5015b0dc60bab04dc00030dc6015b0dc70bac04dc00030dc7015a0dc70bac04dc00030dc7015a0dc70bab04db00030dc7015a0dc90bac04da00030dc901590dca0bac04da00030dca01590dca0bac04da00030dca01590dca0bab04da00030dca01590dca0bab04d900030dca01580dcb0bab04d900030dcb01580dcb0bab04d900030dcb01580dcc0bac04d900030dcc01570dcc0bac04d900030dcc01570dcd0bab04d800030dcd01570dce0bab04d800030dce01570dce0bac04d800030dce01560dcf0bac04d800030dcf01560dd00bab04d600030dd00156⟩

theorem packedK3J0W4429_checked : checkPackedProductPage 6098 3 0 packedK3J0W4429 = true := by
  decide +kernel

private theorem packedK3J0W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 0 row = true := by
  exact packed_product_page_covers_weight packedK3J0W4429_checked hwLo hwHi

theorem product_rows_k3_j0_covered6098 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 0 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J0W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J0W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J0W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J0W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J1W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xdfb0ba904bf00030dfb01410dfb0baa04c000030dfb01400dfb0baa04c000030dfb01400dfc0baa04c000030dfc01400dfc0bab04c000030dfc013f0dfc0bab04c000030dfc013f0dfd0baa04bf00030dfd013f0dfe0baa04be00030dfe013f0dfe0bab04bf00030dfe013e0dff0baa04be00030dff013e0dff0baa04be00030dff013e0e000bab04be00030e00013d0e000bab04be00030e00013d0e010baa04bd00030e01013d0e020ba904bc00030e02013d0e020bab04bd00030e02013c0e030bab04bd00030e03013c0e040baa04bc00030e04013c0e050baa04bb00030e05013b0e050baa04bb00030e05013b0e050baa04bb00030e05013b0e060baa04bb00030e06013b0e070baa04ba00030e07013a0e070baa04ba00030e07013a0e080baa04ba00030e08013a0e080bab04ba00030e0801390e090bab04ba00030e0901390e090baa04b900030e0901390e0a0baa04b900030e0a01390e0a0bab04b900030e0a01380e0b0baa04b900030e0b01380e0c0baa04b800030e0c01380e0c0bab04b800030e0c01370e0d0bab04b800030e0d01370e0d0baa04b700030e0d01370e0e0ba904b600030e0e0137⟩

theorem packedK3J1W4321_checked : checkPackedProductPage 6098 3 1 packedK3J1W4321 = true := by
  decide +kernel

private theorem packedK3J1W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4321_checked hwLo hwHi

def packedK3J1W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xde50baa04cb00030de5014b0de50baa04cb00030de5014b0de70bab04cb00030de7014a0de70baa04ca00030de7014a0de70baa04ca00030de7014a0de90ba904c800030de9014a0dea0baa04c900030dea01490dea0baa04c900030dea01490dea0baa04c800030dea01490deb0bab04c900030deb01480deb0bab04c900030deb01480deb0baa04c800030deb01480dec0baa04c700030dec01480dec0bab04c800030dec01470ded0baa04c800030ded01470dee0baa04c700030dee01470def0bab04c700030def01460def0baa04c600030def01460df00baa04c600030df001460df00baa04c600030df001460df00bab04c600030df001450df10bab04c600030df101450df10baa04c500030df101450df20bab04c500030df201440df30bab04c500030df301440df30baa04c400030df301440df40baa04c400030df401440df40ba904c100030df401430df50ba904c100030df501430df60ba904c100030df601430df60baa04c200030df601420df70baa04c200030df701420df70baa04c200030df701420df80bac04c300030df801410df90bab04c200030df901410dfa0baa04c000030dfa0141⟩

theorem packedK3J1W4357_checked : checkPackedProductPage 6098 3 1 packedK3J1W4357 = true := by
  decide +kernel

private theorem packedK3J1W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4357_checked hwLo hwHi

def packedK3J1W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xdd00bab04d600030dd001550dd00bab04d600030dd001550dd10baa04d500030dd101550dd20ba904d300030dd201550dd20baa04d400030dd201540dd30baa04d400030dd301540dd30baa04d400030dd301540dd40bab04d400030dd401530dd50bab04d400030dd501530dd60baa04d300030dd601530dd60baa04d300030dd601530dd60bab04d300030dd601520dd70baa04d200030dd701520dd80baa04d200030dd801520dd80bab04d200030dd801510dd90baa04d100030dd901510dda0baa04d100030dda01510dda0baa04d100030dda01510ddb0bab04d100030ddb01500ddb0bab04d100030ddb01500ddc0baa04d000030ddc01500ddc0bab04d000030ddc014f0ddd0bab04d000030ddd014f0ddd0baa04cf00030ddd014f0dde0baa04cf00030dde014f0ddf0baa04ce00030ddf014e0de00ba904ce00030de0014e0de00ba904ce00030de0014e0de00baa04ce00030de0014d0de10ba904cc00030de1014d0de10ba904cc00030de1014d0de20baa04cd00030de2014c0de20baa04cc00030de2014c0de30baa04cc00030de3014c0de40ba904cb00030de4014c0de40bab04cc00030de4014b⟩

theorem packedK3J1W4393_checked : checkPackedProductPage 6098 3 1 packedK3J1W4393 = true := by
  decide +kernel

private theorem packedK3J1W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4393_checked hwLo hwHi

def packedK3J1W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xdc40baa04dc00030dc4015c0dc40bab04dc00030dc4015b0dc50bab04dc00030dc5015b0dc60baa04db00030dc6015b0dc70bab04db00030dc7015a0dc70bab04db00030dc7015a0dc70baa04da00030dc7015a0dc90baa04d900030dc901590dca0baa04d900030dca01590dca0baa04d900030dca01590dca0ba904d900030dca01590dca0ba904d800030dca01580dcb0ba904d800030dcb01580dcb0ba904d800030dcb01580dcc0baa04d800030dcc01570dcc0baa04d800030dcc01570dcd0baa04d700030dcd01570dce0baa04d700030dce01570dce0bab04d700030dce01560dcf0bab04d700030dcf01560dd00baa04d500030dd00156⟩

theorem packedK3J1W4429_checked : checkPackedProductPage 6098 3 1 packedK3J1W4429 = true := by
  decide +kernel

private theorem packedK3J1W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 1 row = true := by
  exact packed_product_page_covers_weight packedK3J1W4429_checked hwLo hwHi

theorem product_rows_k3_j1_covered6098 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 1 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J1W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J1W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J1W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J1W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK3J2W4321 : PackedProductTerminalPage :=
  ⟨4321, 36, 3, 0xdfb0bec04ec00030dfb01410dfb0bed04ed00030dfb01400dfb0bed04ed00030dfb01400dfc0bed04ed00030dfc01400dfc0bee04ed00030dfc013f0dfc0bee04ed00030dfc013f0dfd0bee04ec00030dfd013f0dfe0bed04eb00030dfe013f0dfe0bee04ec00030dfe013e0dff0bee04eb00030dff013e0dff0bed04eb00030dff013e0e000bee04eb00030e00013d0e000bee04eb00030e00013d0e010bee04ea00030e01013d0e020bed04e900030e02013d0e020bee04ea00030e02013c0e030bee04ea00030e03013c0e040bee04e900030e04013c0e050bee04e800030e05013b0e050bed04e800030e05013b0e050bed04e800030e05013b0e060bed04e800030e06013b0e070bee04e700030e07013a0e070bee04e700030e07013a0e080bee04e700030e08013a0e080bee04e700030e0801390e090bee04e700030e0901390e090bee04e600030e0901390e0a0bed04e600030e0a01390e0a0bee04e600030e0a01380e0b0bee04e600030e0b01380e0c0bed04e500030e0c01380e0c0bee04e500030e0c01370e0d0bee04e500030e0d01370e0d0bed04e400030e0d01370e0e0bed04e300030e0e0137⟩

theorem packedK3J2W4321_checked : checkPackedProductPage 6098 3 2 packedK3J2W4321 = true := by
  decide +kernel

private theorem packedK3J2W4321_covered {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4357) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4321_checked hwLo hwHi

def packedK3J2W4357 : PackedProductTerminalPage :=
  ⟨4357, 36, 3, 0xde50bed04f800030de5014b0de50bed04f800030de5014b0de70bee04f800030de7014a0de70bee04f700030de7014a0de70bee04f700030de7014a0de90bed04f500030de9014a0dea0bee04f600030dea01490dea0bed04f600030dea01490dea0bed04f500030dea01490deb0bee04f600030deb01480deb0bee04f600030deb01480deb0bee04f500030deb01480dec0bed04f400030dec01480dec0bee04f500030dec01470ded0bee04f500030ded01470dee0bed04f400030dee01470def0bee04f400030def01460def0bee04f300030def01460df00bee04f300030df001460df00bed04f300030df001460df00bee04f300030df001450df10bee04f300030df101450df10bee04f200030df101450df20bee04f200030df201440df30bee04f200030df301440df30bed04f100030df301440df40bed04f100030df401440df40bed04ee00030df401430df50bec04ee00030df501430df60bec04ee00030df601430df60bee04ef00030df601420df70bee04ef00030df701420df70bed04ef00030df701420df80bef04f000030df801410df90bee04ef00030df901410dfa0bed04ed00030dfa0141⟩

theorem packedK3J2W4357_checked : checkPackedProductPage 6098 3 2 packedK3J2W4357 = true := by
  decide +kernel

private theorem packedK3J2W4357_covered {w : ℕ} (hwLo : 4357 ≤ w) (hwHi : w < 4393) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4357_checked hwLo hwHi

def packedK3J2W4393 : PackedProductTerminalPage :=
  ⟨4393, 36, 3, 0xdd00bee050300030dd001550dd00bee050300030dd001550dd10bee050200030dd101550dd20bec050000030dd201550dd20bee050100030dd201540dd30bee050100030dd301540dd30bee050100030dd301540dd40bee050100030dd401530dd50bee050100030dd501530dd60bed050000030dd601530dd60bed050000030dd601530dd60bed050000030dd601520dd70bed04ff00030dd701520dd80bed04ff00030dd801520dd80bee04ff00030dd801510dd90bee04fe00030dd901510dda0bee04fe00030dda01510dda0bed04fe00030dda01510ddb0bee04fe00030ddb01500ddb0bee04fe00030ddb01500ddc0bee04fd00030ddc01500ddc0bee04fd00030ddc014f0ddd0bee04fd00030ddd014f0ddd0bed04fc00030ddd014f0dde0bed04fc00030dde014f0ddf0bee04fb00030ddf014e0de00bee04fb00030de0014e0de00bee04fb00030de0014e0de00bee04fb00030de0014d0de10bed04f900030de1014d0de10bed04f900030de1014d0de20bee04fa00030de2014c0de20bee04f900030de2014c0de30bed04f900030de3014c0de40bed04f800030de4014c0de40bee04f900030de4014b⟩

theorem packedK3J2W4393_checked : checkPackedProductPage 6098 3 2 packedK3J2W4393 = true := by
  decide +kernel

private theorem packedK3J2W4393_covered {w : ℕ} (hwLo : 4393 ≤ w) (hwHi : w < 4429) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4393_checked hwLo hwHi

def packedK3J2W4429 : PackedProductTerminalPage :=
  ⟨4429, 21, 3, 0xdc40bed050900030dc4015c0dc40bee050900030dc4015b0dc50bee050900030dc5015b0dc60bee050800030dc6015b0dc70bee050800030dc7015a0dc70bee050800030dc7015a0dc70bee050700030dc7015a0dc90bee050600030dc901590dca0bee050600030dca01590dca0bee050600030dca01590dca0bed050600030dca01590dca0bed050500030dca01580dcb0bed050500030dcb01580dcb0bed050500030dcb01580dcc0bee050500030dcc01570dcc0bee050500030dcc01570dcd0bed050400030dcd01570dce0bed050400030dce01570dce0bee050400030dce01560dcf0bee050400030dcf01560dd00bed050200030dd00156⟩

theorem packedK3J2W4429_checked : checkPackedProductPage 6098 3 2 packedK3J2W4429 = true := by
  decide +kernel

private theorem packedK3J2W4429_covered {w : ℕ} (hwLo : 4429 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 2 row = true := by
  exact packed_product_page_covers_weight packedK3J2W4429_checked hwLo hwHi

theorem product_rows_k3_j2_covered6098 {w : ℕ} (hwLo : 4321 ≤ w) (hwHi : w < 4450) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 3 2 row = true := by
  by_cases hBefore4357 : w < 4357
  · exact packedK3J2W4321_covered hwLo hBefore4357
  by_cases hBefore4393 : w < 4393
  · exact packedK3J2W4357_covered (Nat.le_of_not_gt hBefore4357) hBefore4393
  by_cases hBefore4429 : w < 4429
  · exact packedK3J2W4393_covered (Nat.le_of_not_gt hBefore4393) hBefore4429
  exact packedK3J2W4429_covered (Nat.le_of_not_gt hBefore4429) hwHi

def packedK4J0W4450 : PackedProductTerminalPage :=
  ⟨4450, 36, 3, 0xdaf0b6a04bc00030daf01660daf0b6a04bb00030daf01660db00b6b04bc00030db001650db10b6b04bc00030db101650db10b6b04bb00030db101650db20b6c04bc00030db201640db20b6b04ba00030db201640db30b6b04ba00030db301640db40b6a04ba00030db401640db50b6b04b800030db501630db60b6b04b800030db601630db60b6b04b800030db601630db60b6c04b900030db601620db60b6c04b900030db601620db70b6a04b700030db701620db80b6a04b700030db801620db80b6c04b800030db801610db90b6b04b700030db901610db90b6b04b700030db901610dba0b6c04b700030dba01600dbb0b6b04b600030dbb01600dbb0b6b04b600030dbb01600dbc0b6b04b600030dbc01600dbc0b6c04b600030dbc015f0dbd0b6b04b600030dbd015f0dbd0b6b04b500030dbd015f0dbe0b6c04b500030dbe015e0dbf0b6b04b500030dbf015e0dbf0b6b04b400030dbf015e0dc00b6b04b300030dc0015e0dc00b6c04b400030dc0015d0dc10b6b04b200030dc1015d0dc20b6a04b200030dc2015d0dc20b6b04b200030dc2015c0dc30b6b04b200030dc3015c0dc40b6b04b200030dc4015c⟩

theorem packedK4J0W4450_checked : checkPackedProductPage 6098 4 0 packedK4J0W4450 = true := by
  decide +kernel

private theorem packedK4J0W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4450_checked hwLo hwHi

def packedK4J0W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xd9a0b6c04c700030d9a01700d9b0b6c04c700030d9b01700d9b0b6b04c600030d9b01700d9c0b6c04c600030d9c016f0d9d0b6b04c500030d9d016f0d9d0b6b04c500030d9d016f0d9e0b6b04c500030d9e016f0d9e0b6c04c500030d9e016e0d9f0b6c04c500030d9f016e0d9f0b6b04c400030d9f016e0da00b6c04c400030da0016d0da10b6c04c400030da1016d0da20b6b04c300030da2016d0da20b6a04c200030da2016d0da20b6c04c300030da2016c0da30b6b04c200030da3016c0da30b6b04c200030da3016c0da40b6c04c200030da4016b0da50b6b04c100030da5016b0da50b6b04c100030da5016b0da60b6b04c100030da6016b0da70b6b04c000030da7016a0da70b6b04c000030da7016a0da80b6b04bf00030da8016a0da80b6b04c000030da801690da90b6b04bf00030da901690daa0b6b04bf00030daa01690daa0b6b04bf00030daa01690dab0b6b04be00030dab01680dac0b6b04be00030dac01680dac0b6b04be00030dac01680dac0b6c04be00030dac01670dad0b6c04be00030dad01670dae0b6b04bd00030dae01670dae0b6c04bd00030dae01660daf0b6c04bd00030daf0166⟩

theorem packedK4J0W4486_checked : checkPackedProductPage 6098 4 0 packedK4J0W4486 = true := by
  decide +kernel

private theorem packedK4J0W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4486_checked hwLo hwHi

def packedK4J0W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xd860b6b04d100030d86017b0d860b6c04d100030d86017a0d870b6c04d100030d87017a0d870b6b04d000030d87017a0d880b6a04cf00030d88017a0d880b6c04d000030d8801790d890b6b04cf00030d8901790d8a0b6b04cf00030d8a01790d8b0b6c04cf00030d8b01780d8b0b6c04cf00030d8b01780d8b0b6b04ce00030d8b01780d8c0b6b04ce00030d8c01780d8d0b6b04ce00030d8d01770d8d0b6b04cd00030d8d01770d8d0b6b04cd00030d8d01770d8e0b6b04cd00030d8e01760d8f0b6b04cc00030d8f01760d8f0b6b04cc00030d8f01760d910b6b04cb00030d9101760d910b6b04cb00030d9101750d910b6b04cb00030d9101750d910b6b04cb00030d9101750d920b6c04cb00030d9201740d930b6b04ca00030d9301740d940b6b04ca00030d9401740d940b6b04ca00030d9401740d940b6c04ca00030d9401730d950b6b04c900030d9501730d960b6b04c800030d9601730d960b6c04c900030d9601720d970b6c04c900030d9701720d970b6b04c700030d9701720d980b6c04c800030d9801710d980b6c04c800030d9801710d990b6b04c700030d9901710d9a0b6a04c600030d9a0171⟩

theorem packedK4J0W4522_checked : checkPackedProductPage 6098 4 0 packedK4J0W4522 = true := by
  decide +kernel

private theorem packedK4J0W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4522_checked hwLo hwHi

def packedK4J0W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xd710b6c04dc00030d7101850d710b6b04db00030d7101850d720b6a04d900030d7201850d730b6b04da00030d7301840d730b6904d700030d7301840d740b6904d700030d7401840d740b6b04d800030d7401830d750b6b04d800030d7501830d750b6a04d800030d7501830d760b6a04d800030d7601830d770b6c04d900030d7701820d770b6b04d900030d7701820d780b6a04d700030d7801820d780b6c04d800030d7801810d790b6b04d800030d7901810d7a0b6b04d700030d7a01810d7b0b6a04d600030d7b01810d7b0b6c04d700030d7b01800d7b0b6b04d500030d7b01800d7c0b6b04d500030d7c01800d7c0b6c04d600030d7c017f0d7d0b6b04d500030d7d017f0d7e0b6b04d500030d7e017f0d7e0b6c04d600030d7e017e0d800b6b04d400030d80017e0d800b6b04d400030d80017e0d800b6a04d300030d80017e0d800b6c04d400030d80017d0d810b6b04d400030d81017d0d820b6b04d300030d82017d0d820b6c04d300030d82017c0d830b6c04d300030d83017c0d830b6c04d300030d83017c0d840b6b04d200030d84017c0d850b6c04d200030d85017b0d850b6b04d100030d85017b⟩

theorem packedK4J0W4558_checked : checkPackedProductPage 6098 4 0 packedK4J0W4558 = true := by
  decide +kernel

private theorem packedK4J0W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4558_checked hwLo hwHi

def packedK4J0W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xd6e0b6c04dd00030d6e01860d6f0b6b04dc00030d6f01860d6f0b6b04dc00030d6f01860d700b6c04dc00030d700185⟩

theorem packedK4J0W4594_checked : checkPackedProductPage 6098 4 0 packedK4J0W4594 = true := by
  decide +kernel

private theorem packedK4J0W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 0 row = true := by
  exact packed_product_page_covers_weight packedK4J0W4594_checked hwLo hwHi

theorem product_rows_k4_j0_covered6098 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 0 row = true := by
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
  ⟨4450, 36, 3, 0xdaf0b6a04bc00030daf01660daf0b6a04bb00030daf01660db00b6b04bc00030db001650db10b6b04bc00030db101650db10b6b04bb00030db101650db20b6c04bc00030db201640db20b6b04ba00030db201640db30b6b04ba00030db301640db40b6a04ba00030db401640db50b6b04b800030db501630db60b6b04b800030db601630db60b6b04b800030db601630db60b6c04b900030db601620db60b6c04b900030db601620db70b6a04b700030db701620db80b6a04b700030db801620db80b6c04b800030db801610db90b6b04b700030db901610db90b6b04b700030db901610dba0b6c04b700030dba01600dbb0b6b04b600030dbb01600dbb0b6b04b600030dbb01600dbc0b6b04b600030dbc01600dbc0b6c04b600030dbc015f0dbd0b6b04b600030dbd015f0dbd0b6b04b500030dbd015f0dbe0b6c04b500030dbe015e0dbf0b6b04b500030dbf015e0dbf0b6b04b400030dbf015e0dc00b6b04b300030dc0015e0dc00b6c04b400030dc0015d0dc10b6b04b200030dc1015d0dc20b6a04b200030dc2015d0dc20b6b04b200030dc2015c0dc30b6b04b200030dc3015c0dc40b6b04b200030dc4015c⟩

theorem packedK4J1W4450_checked : checkPackedProductPage 6098 4 1 packedK4J1W4450 = true := by
  decide +kernel

private theorem packedK4J1W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4450_checked hwLo hwHi

def packedK4J1W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xd9a0b6c04c700030d9a01700d9b0b6c04c700030d9b01700d9b0b6b04c600030d9b01700d9c0b6c04c600030d9c016f0d9d0b6b04c500030d9d016f0d9d0b6b04c500030d9d016f0d9e0b6b04c500030d9e016f0d9e0b6c04c500030d9e016e0d9f0b6c04c500030d9f016e0d9f0b6b04c400030d9f016e0da00b6c04c400030da0016d0da10b6c04c400030da1016d0da20b6b04c300030da2016d0da20b6a04c200030da2016d0da20b6c04c300030da2016c0da30b6b04c200030da3016c0da30b6b04c200030da3016c0da40b6c04c200030da4016b0da50b6b04c100030da5016b0da50b6b04c100030da5016b0da60b6b04c100030da6016b0da70b6b04c000030da7016a0da70b6b04c000030da7016a0da80b6b04bf00030da8016a0da80b6b04c000030da801690da90b6b04bf00030da901690daa0b6b04bf00030daa01690daa0b6b04bf00030daa01690dab0b6b04be00030dab01680dac0b6b04be00030dac01680dac0b6b04be00030dac01680dac0b6c04be00030dac01670dad0b6c04be00030dad01670dae0b6b04bd00030dae01670dae0b6c04bd00030dae01660daf0b6c04bd00030daf0166⟩

theorem packedK4J1W4486_checked : checkPackedProductPage 6098 4 1 packedK4J1W4486 = true := by
  decide +kernel

private theorem packedK4J1W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4486_checked hwLo hwHi

def packedK4J1W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xd860b6b04d100030d86017b0d860b6c04d100030d86017a0d870b6c04d100030d87017a0d870b6b04d000030d87017a0d880b6a04cf00030d88017a0d880b6c04d000030d8801790d890b6b04cf00030d8901790d8a0b6b04cf00030d8a01790d8b0b6c04cf00030d8b01780d8b0b6c04cf00030d8b01780d8b0b6b04ce00030d8b01780d8c0b6b04ce00030d8c01780d8d0b6b04ce00030d8d01770d8d0b6b04cd00030d8d01770d8d0b6b04cd00030d8d01770d8e0b6b04cd00030d8e01760d8f0b6b04cc00030d8f01760d8f0b6b04cc00030d8f01760d910b6b04cb00030d9101760d910b6b04cb00030d9101750d910b6b04cb00030d9101750d910b6b04cb00030d9101750d920b6c04cb00030d9201740d930b6b04ca00030d9301740d940b6b04ca00030d9401740d940b6b04ca00030d9401740d940b6c04ca00030d9401730d950b6b04c900030d9501730d960b6b04c800030d9601730d960b6c04c900030d9601720d970b6c04c900030d9701720d970b6b04c700030d9701720d980b6c04c800030d9801710d980b6c04c800030d9801710d990b6b04c700030d9901710d9a0b6a04c600030d9a0171⟩

theorem packedK4J1W4522_checked : checkPackedProductPage 6098 4 1 packedK4J1W4522 = true := by
  decide +kernel

private theorem packedK4J1W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4522_checked hwLo hwHi

def packedK4J1W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xd710b6c04dc00030d7101850d710b6b04db00030d7101850d720b6a04d900030d7201850d730b6b04da00030d7301840d730b6904d700030d7301840d740b6904d700030d7401840d740b6b04d800030d7401830d750b6b04d800030d7501830d750b6a04d800030d7501830d760b6a04d800030d7601830d770b6c04d900030d7701820d770b6b04d900030d7701820d780b6a04d700030d7801820d780b6c04d800030d7801810d790b6b04d800030d7901810d7a0b6b04d700030d7a01810d7b0b6a04d600030d7b01810d7b0b6c04d700030d7b01800d7b0b6b04d500030d7b01800d7c0b6b04d500030d7c01800d7c0b6c04d600030d7c017f0d7d0b6b04d500030d7d017f0d7e0b6b04d500030d7e017f0d7e0b6c04d600030d7e017e0d800b6b04d400030d80017e0d800b6b04d400030d80017e0d800b6a04d300030d80017e0d800b6c04d400030d80017d0d810b6b04d400030d81017d0d820b6b04d300030d82017d0d820b6c04d300030d82017c0d830b6c04d300030d83017c0d830b6c04d300030d83017c0d840b6b04d200030d84017c0d850b6c04d200030d85017b0d850b6b04d100030d85017b⟩

theorem packedK4J1W4558_checked : checkPackedProductPage 6098 4 1 packedK4J1W4558 = true := by
  decide +kernel

private theorem packedK4J1W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4558_checked hwLo hwHi

def packedK4J1W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xd6e0b6c04dd00030d6e01860d6f0b6b04dc00030d6f01860d6f0b6b04dc00030d6f01860d700b6c04dc00030d700185⟩

theorem packedK4J1W4594_checked : checkPackedProductPage 6098 4 1 packedK4J1W4594 = true := by
  decide +kernel

private theorem packedK4J1W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 1 row = true := by
  exact packed_product_page_covers_weight packedK4J1W4594_checked hwLo hwHi

theorem product_rows_k4_j1_covered6098 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 1 row = true := by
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
  ⟨4450, 36, 3, 0xdaf0b6904bb00030daf01660daf0b6904ba00030daf01660db00b6a04bb00030db001650db10b6a04bb00030db101650db10b6904ba00030db101650db20b6b04bb00030db201640db20b6a04b900030db201640db30b6a04b900030db301640db40b6904b900030db401640db50b6904b700030db501630db60b6904b700030db601630db60b6904b700030db601630db60b6a04b800030db601620db60b6a04b800030db601620db70b6904b600030db701620db80b6904b600030db801620db80b6a04b700030db801610db90b6904b600030db901610db90b6904b600030db901610dba0b6a04b600030dba01600dbb0b6904b500030dbb01600dbb0b6904b500030dbb01600dbc0b6904b500030dbc01600dbc0b6a04b500030dbc015f0dbd0b6a04b500030dbd015f0dbd0b6a04b400030dbd015f0dbe0b6a04b400030dbe015e0dbf0b6a04b400030dbf015e0dbf0b6a04b300030dbf015e0dc00b6904b200030dc0015e0dc00b6a04b300030dc0015d0dc10b6904b100030dc1015d0dc20b6904b100030dc2015d0dc20b6a04b100030dc2015c0dc30b6a04b100030dc3015c0dc40b6a04b100030dc4015c⟩

theorem packedK4J2W4450_checked : checkPackedProductPage 6098 4 2 packedK4J2W4450 = true := by
  decide +kernel

private theorem packedK4J2W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4450_checked hwLo hwHi

def packedK4J2W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xd9a0b6a04c600030d9a01700d9b0b6a04c600030d9b01700d9b0b6904c500030d9b01700d9c0b6a04c500030d9c016f0d9d0b6a04c400030d9d016f0d9d0b6a04c400030d9d016f0d9e0b6a04c400030d9e016f0d9e0b6a04c400030d9e016e0d9f0b6a04c400030d9f016e0d9f0b6904c300030d9f016e0da00b6a04c300030da0016d0da10b6a04c300030da1016d0da20b6a04c200030da2016d0da20b6904c100030da2016d0da20b6a04c200030da2016c0da30b6a04c100030da3016c0da30b6a04c100030da3016c0da40b6a04c100030da4016b0da50b6a04c000030da5016b0da50b6a04c000030da5016b0da60b6a04c000030da6016b0da70b6a04bf00030da7016a0da70b6a04bf00030da7016a0da80b6904be00030da8016a0da80b6a04bf00030da801690da90b6a04be00030da901690daa0b6a04be00030daa01690daa0b6904be00030daa01690dab0b6a04bd00030dab01680dac0b6a04bd00030dac01680dac0b6904bd00030dac01680dac0b6a04bd00030dac01670dad0b6a04bd00030dad01670dae0b6a04bc00030dae01670dae0b6a04bc00030dae01660daf0b6a04bc00030daf0166⟩

theorem packedK4J2W4486_checked : checkPackedProductPage 6098 4 2 packedK4J2W4486 = true := by
  decide +kernel

private theorem packedK4J2W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4486_checked hwLo hwHi

def packedK4J2W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xd860b6a04d000030d86017b0d860b6a04d000030d86017a0d870b6a04d000030d87017a0d870b6904cf00030d87017a0d880b6904ce00030d88017a0d880b6a04cf00030d8801790d890b6a04ce00030d8901790d8a0b6904ce00030d8a01790d8b0b6a04ce00030d8b01780d8b0b6a04ce00030d8b01780d8b0b6a04cd00030d8b01780d8c0b6904cd00030d8c01780d8d0b6a04cd00030d8d01770d8d0b6a04cc00030d8d01770d8d0b6a04cc00030d8d01770d8e0b6a04cc00030d8e01760d8f0b6a04cb00030d8f01760d8f0b6a04cb00030d8f01760d910b6904ca00030d9101760d910b6a04ca00030d9101750d910b6a04ca00030d9101750d910b6904ca00030d9101750d920b6a04ca00030d9201740d930b6a04c900030d9301740d940b6904c900030d9401740d940b6904c900030d9401740d940b6a04c900030d9401730d950b6a04c800030d9501730d960b6904c700030d9601730d960b6a04c800030d9601720d970b6a04c800030d9701720d970b6904c600030d9701720d980b6a04c700030d9801710d980b6a04c700030d9801710d990b6a04c600030d9901710d9a0b6904c500030d9a0171⟩

theorem packedK4J2W4522_checked : checkPackedProductPage 6098 4 2 packedK4J2W4522 = true := by
  decide +kernel

private theorem packedK4J2W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4522_checked hwLo hwHi

def packedK4J2W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xd710b6a04db00030d7101850d710b6a04da00030d7101850d720b6904d800030d7201850d730b6a04d900030d7301840d730b6804d600030d7301840d740b6804d600030d7401840d740b6904d700030d7401830d750b6904d700030d7501830d750b6904d700030d7501830d760b6904d700030d7601830d770b6a04d800030d7701820d770b6a04d800030d7701820d780b6904d600030d7801820d780b6a04d700030d7801810d790b6a04d700030d7901810d7a0b6904d600030d7a01810d7b0b6904d500030d7b01810d7b0b6a04d600030d7b01800d7b0b6904d400030d7b01800d7c0b6904d400030d7c01800d7c0b6a04d500030d7c017f0d7d0b6a04d400030d7d017f0d7e0b6904d400030d7e017f0d7e0b6b04d500030d7e017e0d800b6a04d300030d80017e0d800b6a04d300030d80017e0d800b6904d200030d80017e0d800b6a04d300030d80017d0d810b6a04d300030d81017d0d820b6a04d200030d82017d0d820b6a04d200030d82017c0d830b6a04d200030d83017c0d830b6a04d200030d83017c0d840b6a04d100030d84017c0d850b6a04d100030d85017b0d850b6a04d000030d85017b⟩

theorem packedK4J2W4558_checked : checkPackedProductPage 6098 4 2 packedK4J2W4558 = true := by
  decide +kernel

private theorem packedK4J2W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4558_checked hwLo hwHi

def packedK4J2W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xd6e0b6a04dc00030d6e01860d6f0b6a04db00030d6f01860d6f0b6a04db00030d6f01860d700b6a04db00030d700185⟩

theorem packedK4J2W4594_checked : checkPackedProductPage 6098 4 2 packedK4J2W4594 = true := by
  decide +kernel

private theorem packedK4J2W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 2 row = true := by
  exact packed_product_page_covers_weight packedK4J2W4594_checked hwLo hwHi

theorem product_rows_k4_j2_covered6098 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 2 row = true := by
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
  ⟨4450, 36, 3, 0xdaf0bad04e800030daf01660daf0bad04e700030daf01660db00bae04e800030db001650db10bae04e800030db101650db10bad04e700030db101650db20bae04e800030db201640db20bad04e600030db201640db30bad04e600030db301640db40bac04e600030db401640db50bad04e400030db501630db60bad04e400030db601630db60bac04e400030db601630db60bae04e500030db601620db60bae04e500030db601620db70bac04e300030db701620db80bac04e300030db801620db80bae04e400030db801610db90bad04e300030db901610db90bad04e300030db901610dba0bae04e300030dba01600dbb0bad04e200030dbb01600dbb0bad04e200030dbb01600dbc0bad04e200030dbc01600dbc0bae04e200030dbc015f0dbd0bae04e200030dbd015f0dbd0bad04e100030dbd015f0dbe0bae04e100030dbe015e0dbf0bae04e100030dbf015e0dbf0bad04e000030dbf015e0dc00bac04df00030dc0015e0dc00bad04e000030dc0015d0dc10bac04de00030dc1015d0dc20bac04de00030dc2015d0dc20bad04de00030dc2015c0dc30bad04de00030dc3015c0dc40bad04de00030dc4015c⟩

theorem packedK4J3W4450_checked : checkPackedProductPage 6098 4 3 packedK4J3W4450 = true := by
  decide +kernel

private theorem packedK4J3W4450_covered {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4486) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4450_checked hwLo hwHi

def packedK4J3W4486 : PackedProductTerminalPage :=
  ⟨4486, 36, 3, 0xd9a0bae04f300030d9a01700d9b0bae04f300030d9b01700d9b0bad04f200030d9b01700d9c0bae04f200030d9c016f0d9d0bad04f100030d9d016f0d9d0bad04f100030d9d016f0d9e0bad04f100030d9e016f0d9e0bae04f100030d9e016e0d9f0bae04f100030d9f016e0d9f0bad04f000030d9f016e0da00bae04f000030da0016d0da10bae04f000030da1016d0da20bad04ef00030da2016d0da20bac04ee00030da2016d0da20bae04ef00030da2016c0da30bad04ee00030da3016c0da30bad04ee00030da3016c0da40bad04ee00030da4016b0da50bad04ed00030da5016b0da50bad04ed00030da5016b0da60bad04ed00030da6016b0da70bad04ec00030da7016a0da70bad04ec00030da7016a0da80bac04eb00030da8016a0da80bae04ec00030da801690da90bad04eb00030da901690daa0bad04eb00030daa01690daa0bad04eb00030daa01690dab0bad04ea00030dab01680dac0bad04ea00030dac01680dac0bac04ea00030dac01680dac0bad04ea00030dac01670dad0bad04ea00030dad01670dae0bad04e900030dae01670dae0bae04e900030dae01660daf0bae04e900030daf0166⟩

theorem packedK4J3W4486_checked : checkPackedProductPage 6098 4 3 packedK4J3W4486 = true := by
  decide +kernel

private theorem packedK4J3W4486_covered {w : ℕ} (hwLo : 4486 ≤ w) (hwHi : w < 4522) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4486_checked hwLo hwHi

def packedK4J3W4522 : PackedProductTerminalPage :=
  ⟨4522, 36, 3, 0xd860bad04fd00030d86017b0d860bae04fd00030d86017a0d870bae04fd00030d87017a0d870bad04fc00030d87017a0d880bad04fb00030d88017a0d880bae04fc00030d8801790d890bad04fb00030d8901790d8a0bad04fb00030d8a01790d8b0bae04fb00030d8b01780d8b0bae04fb00030d8b01780d8b0bad04fa00030d8b01780d8c0bad04fa00030d8c01780d8d0bae04fa00030d8d01770d8d0bad04f900030d8d01770d8d0bad04f900030d8d01770d8e0bae04f900030d8e01760d8f0bad04f800030d8f01760d8f0bad04f800030d8f01760d910bac04f700030d9101760d910bad04f700030d9101750d910bac04f700030d9101750d910bac04f700030d9101750d920bad04f700030d9201740d930bad04f600030d9301740d940bad04f600030d9401740d940bad04f600030d9401740d940bae04f600030d9401730d950bad04f500030d9501730d960bad04f400030d9601730d960bad04f500030d9601720d970bad04f500030d9701720d970bac04f300030d9701720d980bae04f400030d9801710d980bae04f400030d9801710d990bad04f300030d9901710d9a0bad04f200030d9a0171⟩

theorem packedK4J3W4522_checked : checkPackedProductPage 6098 4 3 packedK4J3W4522 = true := by
  decide +kernel

private theorem packedK4J3W4522_covered {w : ℕ} (hwLo : 4522 ≤ w) (hwHi : w < 4558) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4522_checked hwLo hwHi

def packedK4J3W4558 : PackedProductTerminalPage :=
  ⟨4558, 36, 3, 0xd710bae050800030d7101850d710bad050700030d7101850d720bac050500030d7201850d730bad050600030d7301840d730bab050300030d7301840d740bab050300030d7401840d740bad050400030d7401830d750bad050400030d7501830d750bad050400030d7501830d760bac050400030d7601830d770bae050500030d7701820d770bad050500030d7701820d780bac050300030d7801820d780bae050400030d7801810d790bae050400030d7901810d7a0bad050300030d7a01810d7b0bac050200030d7b01810d7b0bae050300030d7b01800d7b0bad050100030d7b01800d7c0bad050100030d7c01800d7c0bae050200030d7c017f0d7d0bad050100030d7d017f0d7e0bad050100030d7e017f0d7e0bae050200030d7e017e0d800bad050000030d80017e0d800bad050000030d80017e0d800bac04ff00030d80017e0d800bae050000030d80017d0d810bae050000030d81017d0d820bad04ff00030d82017d0d820bae04ff00030d82017c0d830bae04ff00030d83017c0d830bae04ff00030d83017c0d840bad04fe00030d84017c0d850bae04fe00030d85017b0d850bad04fd00030d85017b⟩

theorem packedK4J3W4558_checked : checkPackedProductPage 6098 4 3 packedK4J3W4558 = true := by
  decide +kernel

private theorem packedK4J3W4558_covered {w : ℕ} (hwLo : 4558 ≤ w) (hwHi : w < 4594) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4558_checked hwLo hwHi

def packedK4J3W4594 : PackedProductTerminalPage :=
  ⟨4594, 4, 3, 0xd6e0bae050900030d6e01860d6f0bad050800030d6f01860d6f0bad050800030d6f01860d700bae050800030d700185⟩

theorem packedK4J3W4594_checked : checkPackedProductPage 6098 4 3 packedK4J3W4594 = true := by
  decide +kernel

private theorem packedK4J3W4594_covered {w : ℕ} (hwLo : 4594 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 3 row = true := by
  exact packed_product_page_covers_weight packedK4J3W4594_checked hwLo hwHi

theorem product_rows_k4_j3_covered6098 {w : ℕ} (hwLo : 4450 ≤ w) (hwHi : w < 4598) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 4 3 row = true := by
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
  ⟨4598, 36, 3, 0xd590b2804ba00030d5901910d5a0b2a04bb00030d5a01900d5b0b2a04bb00030d5b01900d5b0b2904ba00030d5b01900d5c0b2804b900030d5c01900d5d0b2a04ba00030d5d018f0d5d0b2a04ba00030d5d018f0d5d0b2904b900030d5d018f0d5e0b2a04b900030d5e018e0d5f0b2a04b900030d5f018e0d5f0b2904b800030d5f018e0d600b2904b800030d60018e0d600b2a04b800030d60018d0d610b2904b800030d61018d0d610b2904b700030d61018d0d620b2904b700030d62018c0d630b2904b700030d63018c0d630b2904b500030d63018c0d640b2a04b600030d64018b0d650b2904b500030d65018b0d660b2904b500030d66018b0d660b2904b500030d66018b0d660b2a04b500030d66018a0d670b2904b300030d67018a0d670b2904b300030d67018a0d680b2a04b400030d6801890d690b2a04b400030d6901890d690b2a04b400030d6901890d6a0b2904b200030d6a01890d6b0b2a04b300030d6b01880d6b0b2904b200030d6b01880d6d0b2904b100030d6d01880d6d0b2a04b200030d6d01870d6d0b2904b100030d6d01870d6d0b2904b100030d6d01870d6e0b2904b000030d6e0187⟩

theorem packedK5J0W4598_checked : checkPackedProductPage 6098 5 0 packedK5J0W4598 = true := by
  decide +kernel

private theorem packedK5J0W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4598_checked hwLo hwHi

def packedK5J0W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xd450b2a04c600030d45019b0d450b2904c500030d45019b0d460b2804c400030d46019b0d460b2a04c500030d46019a0d470b2904c400030d47019a0d470b2804c300030d47019a0d480b2a04c400030d4801990d490b2a04c400030d4901990d4a0b2904c300030d4a01990d4a0b2904c300030d4a01990d4b0b2a04c300030d4b01980d4c0b2904c100030d4c01980d4c0b2904c100030d4c01980d4d0b2a04c200030d4d01970d4d0b2a04c200030d4d01970d4e0b2904c100030d4e01970d4e0b2a04c100030d4e01960d4e0b2a04c100030d4e01960d4f0b2a04c100030d4f01960d500b2904c000030d5001960d500b2904c000030d5001950d510b2904bf00030d5101950d530b2804bd00030d5301950d540b2904be00030d5401940d540b2904be00030d5401940d540b2904bd00030d5401940d550b2804bc00030d5501940d550b2904bd00030d5501930d550b2904bd00030d5501930d550b2804bc00030d5501930d560b2a04bd00030d5601920d560b2a04bd00030d5601920d570b2904bc00030d5701920d580b2804bb00030d5801920d590b2a04bc00030d5901910d590b2a04bc00030d590191⟩

theorem packedK5J0W4634_checked : checkPackedProductPage 6098 5 0 packedK5J0W4634 = true := by
  decide +kernel

private theorem packedK5J0W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4634_checked hwLo hwHi

def packedK5J0W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xd300b2904d000030d3001a60d300b2a04d000030d3001a50d310b2904cf00030d3101a50d310b2904cf00030d3101a50d320b2a04cf00030d3201a40d330b2904ce00030d3301a40d330b2904ce00030d3301a40d340b2a04ce00030d3401a30d360b2804cc00030d3601a30d360b2804cc00030d3601a30d360b2804cc00030d3601a30d360b2904cd00030d3601a20d370b2904cd00030d3701a20d370b2904cc00030d3701a20d380b2a04cc00030d3801a10d390b2a04cc00030d3901a10d390b2904cb00030d3901a10d3a0b2904cb00030d3a01a10d3a0b2a04cb00030d3a01a00d3b0b2904ca00030d3b01a00d3c0b2904ca00030d3c01a00d3d0b2904c900030d3d019f0d3e0b2904c900030d3e019f0d3e0b2904c900030d3e019f0d3e0b2804c800030d3e019f0d3e0b2a04c900030d3e019e0d400b2904c800030d40019e0d400b2904c700030d40019e0d410b2904c800030d41019d0d410b2904c800030d41019d0d410b2904c700030d41019d0d420b2804c500030d42019d0d420b2904c600030d42019c0d430b2904c600030d43019c0d430b2904c600030d43019c0d440b2a04c700030d44019b⟩

theorem packedK5J0W4670_checked : checkPackedProductPage 6098 5 0 packedK5J0W4670 = true := by
  decide +kernel

private theorem packedK5J0W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4670_checked hwLo hwHi

def packedK5J0W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xd1b0b2904da00030d1b01b00d1c0b2904da00030d1c01b00d1c0b2a04da00030d1c01af0d1d0b2904d900030d1d01af0d1d0b2904d900030d1d01af0d1e0b2a04d900030d1e01ae0d1f0b2904d800030d1f01ae0d200b2804d800030d2001ae0d200b2804d800030d2001ae0d200b2904d800030d2001ad0d210b2904d800030d2101ad0d210b2904d600030d2101ad0d220b2a04d700030d2201ac0d230b2a04d700030d2301ac0d230b2904d600030d2301ac0d240b2804d500030d2401ac0d250b2a04d600030d2501ab0d250b2904d500030d2501ab0d260b2904d500030d2601ab0d260b2a04d500030d2601aa0d260b2904d400030d2601aa0d270b2904d400030d2701aa0d280b2904d400030d2801aa0d280b2a04d400030d2801a90d290b2a04d400030d2901a90d2a0b2904d300030d2a01a90d2b0b2a04d300030d2b01a80d2b0b2a04d300030d2b01a80d2b0b2804d100030d2b01a80d2c0b2804d100030d2c01a80d2c0b2a04d200030d2c01a70d2d0b2a04d200030d2d01a70d2e0b2904d100030d2e01a70d2e0b2a04d100030d2e01a60d2f0b2a04d100030d2f01a60d2f0b2904d000030d2f01a6⟩

theorem packedK5J0W4706_checked : checkPackedProductPage 6098 5 0 packedK5J0W4706 = true := by
  decide +kernel

private theorem packedK5J0W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4706_checked hwLo hwHi

def packedK5J0W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xd070b2a04e500030d0701ba0d070b2904e400030d0701ba0d070b2904e400030d0701ba0d080b2904e300030d0801b90d090b2904e300030d0901b90d0a0b2904e200030d0a01b90d0a0b2804e200030d0a01b90d0a0b2a04e300030d0a01b80d0b0b2904e200030d0b01b80d0b0b2904e200030d0b01b80d0c0b2a04e200030d0c01b70d0d0b2904e100030d0d01b70d0d0b2904e100030d0d01b70d0f0b2804e000030d0f01b70d0f0b2a04e100030d0f01b60d0f0b2904e000030d0f01b60d100b2904e000030d1001b60d100b2a04e100030d1001b50d110b2a04e000030d1101b50d110b2904df00030d1101b50d120b2904df00030d1201b50d120b2904df00030d1201b40d130b2904de00030d1301b40d140b2904de00030d1401b40d150b2a04de00030d1501b30d150b2a04de00030d1501b30d150b2904dc00030d1501b30d160b2804dc00030d1601b30d170b2a04dd00030d1701b20d180b2904db00030d1801b20d180b2904db00030d1801b20d190b2a04dc00030d1901b10d190b2904db00030d1901b10d190b2904db00030d1901b10d1a0b2a04db00030d1a01b00d1a0b2a04db00030d1a01b0⟩

theorem packedK5J0W4742_checked : checkPackedProductPage 6098 5 0 packedK5J0W4742 = true := by
  decide +kernel

private theorem packedK5J0W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4742_checked hwLo hwHi

def packedK5J0W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xcf10b2804ef00030cf101c50cf20b2904ef00030cf201c40cf30b2904ef00030cf301c40cf40b2804ed00030cf401c40cf40b2804ed00030cf401c40cf60b2904ed00030cf601c30cf60b2904ec00030cf601c30cf60b2804ec00030cf601c30cf70b2a04ed00030cf701c20cf70b2a04ed00030cf701c20cf70b2904ec00030cf701c20cf80b2804eb00030cf801c20cf80b2a04ec00030cf801c10cf90b2904ec00030cf901c10cf90b2804eb00030cf901c10cfa0b2904eb00030cfa01c00cfb0b2904eb00030cfb01c00cfb0b2904ea00030cfb01c00cfc0b2904ea00030cfc01c00cfc0b2a04ea00030cfc01bf0cfd0b2904e900030cfd01bf0cfe0b2904e900030cfe01bf0cff0b2a04e900030cff01be0cff0b2904e900030cff01be0d000b2904e800030d0001be0d000b2804e700030d0001be0d010b2a04e800030d0101bd0d010b2a04e800030d0101bd0d020b2904e700030d0201bd0d020b2a04e700030d0201bc0d030b2a04e700030d0301bc0d040b2904e600030d0401bc0d040b2a04e600030d0401bb0d050b2a04e600030d0501bb0d050b2904e500030d0501bb0d060b2904e400030d0601bb⟩

theorem packedK5J0W4778_checked : checkPackedProductPage 6098 5 0 packedK5J0W4778 = true := by
  decide +kernel

private theorem packedK5J0W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4778_checked hwLo hwHi

def packedK5J0W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xcde0b2904f800030cde01cf0cde0b2904f800030cde01cf0cde0b2904f800030cde01cf0cdf0b2a04f900030cdf01ce0cdf0b2a04f900030cdf01ce0ce00b2904f800030ce001ce0ce00b2a04f800030ce001cd0ce00b2a04f800030ce001cd0ce10b2904f700030ce101cd0ce20b2904f700030ce201cd0ce20b2a04f700030ce201cc0ce30b2a04f700030ce301cc0ce40b2904f600030ce401cc0ce40b2904f500030ce401cb0ce50b2904f500030ce501cb0ce50b2904f500030ce501cb0ce60b2904f500030ce601cb0ce60b2a04f500030ce601ca0ce70b2904f400030ce701ca0ce80b2904f400030ce801ca0ce80b2a04f400030ce801c90ce90b2a04f400030ce901c90cea0b2904f300030cea01c90cea0b2a04f300030cea01c80cea0b2a04f300030cea01c80ceb0b2904f200030ceb01c80cec0b2804f100030cec01c80cec0b2a04f200030cec01c70ced0b2904f200030ced01c70ced0b2904f100030ced01c70cef0b2a04f100030cef01c60cef0b2a04f100030cef01c60cef0b2904f000030cef01c60cf00b2904f000030cf001c60cf00b2a04f000030cf001c50cf10b2a04f000030cf101c5⟩

theorem packedK5J0W4814_checked : checkPackedProductPage 6098 5 0 packedK5J0W4814 = true := by
  decide +kernel

private theorem packedK5J0W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4814_checked hwLo hwHi

def packedK5J0W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xcc80b28050300030cc801da0cc90b29050400030cc901d90cc90b29050300030cc901d90cca0b28050200030cca01d90ccb0b29050200030ccb01d80ccb0b29050200030ccb01d80ccb0b29050200030ccb01d80ccc0b2704ff00030ccc01d80ccc0b29050000030ccc01d70ccd0b29050000030ccd01d70cce0b29050000030cce01d70ccf0b29050000030ccf01d60ccf0b29050000030ccf01d60ccf0b29050000030ccf01d60cd00b29050000030cd001d50cd00b29050000030cd001d50cd10b29050000030cd101d50cd20b2904ff00030cd201d50cd30b2a04ff00030cd301d40cd40b2904fe00030cd401d40cd40b2904fe00030cd401d40cd40b2a04ff00030cd401d30cd40b2904fe00030cd401d30cd50b2904fd00030cd501d30cd70b2804fc00030cd701d30cd70b2904fc00030cd701d20cd70b2904fc00030cd701d20cd80b2904fc00030cd801d20cd80b2a04fc00030cd801d10cd90b2a04fc00030cd901d10cd90b2904fb00030cd901d10cda0b2804fa00030cda01d10cda0b2904fb00030cda01d00cdb0b2904fb00030cdb01d00cdc0b2904f900030cdc01d00cdc0b2a04fa00030cdc01cf⟩

theorem packedK5J0W4850_checked : checkPackedProductPage 6098 5 0 packedK5J0W4850 = true := by
  decide +kernel

private theorem packedK5J0W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4850_checked hwLo hwHi

def packedK5J0W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xcb30b29050e00030cb301e40cb30b29050e00030cb301e40cb40b2a050e00030cb401e30cb60b28050b00030cb601e30cb60b28050b00030cb601e30cb60b28050b00030cb601e30cb60b29050c00030cb601e20cb70b29050c00030cb701e20cb80b28050b00030cb801e20cb80b2a050c00030cb801e10cb90b2a050c00030cb901e10cb90b29050b00030cb901e10cba0b2a050c00030cba01e00cba0b2a050b00030cba01e00cbb0b29050a00030cbb01e00cbc0b28050900030cbc01e00cbd0b29050900030cbd01df0cbd0b29050900030cbd01df0cbd0b29050900030cbd01df0cbf0b29050800030cbf01de0cbf0b29050800030cbf01de0cc00b29050800030cc001de0cc00b29050800030cc001de0cc00b2a050800030cc001dd0cc10b29050800030cc101dd0cc10b29050700030cc101dd0cc20b2a050800030cc201dc0cc20b2a050700030cc201dc0cc30b29050600030cc301dc0cc40b29050600030cc401dc0cc40b2a050600030cc401db0cc50b2a050600030cc501db0cc50b29050500030cc501db0cc60b2a050500030cc601da0cc80b29050400030cc801da0cc80b29050400030cc801da⟩

theorem packedK5J0W4886_checked : checkPackedProductPage 6098 5 0 packedK5J0W4886 = true := by
  decide +kernel

private theorem packedK5J0W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4886_checked hwLo hwHi

def packedK5J0W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xcad0b2a051200030cad01e70cad0b2a051200030cad01e70cad0b2a051200030cad01e70cad0b29051100030cad01e70cae0b29051100030cae01e70caf0b2a051100030caf01e60caf0b2a051100030caf01e60cb00b29051000030cb001e60cb10b2a051000030cb101e50cb10b2a051000030cb101e50cb10b29050f00030cb101e50cb20b29050f00030cb201e50cb30b29050e00030cb301e4⟩

theorem packedK5J0W4922_checked : checkPackedProductPage 6098 5 0 packedK5J0W4922 = true := by
  decide +kernel

private theorem packedK5J0W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
  exact packed_product_page_covers_weight packedK5J0W4922_checked hwLo hwHi

theorem product_rows_k5_j0_covered6098 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 0 row = true := by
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
  ⟨4598, 36, 3, 0xd590b2a04bb00030d5901910d5a0b2b04bc00030d5a01900d5b0b2b04bc00030d5b01900d5b0b2b04bb00030d5b01900d5c0b2a04ba00030d5c01900d5d0b2b04bb00030d5d018f0d5d0b2b04bb00030d5d018f0d5d0b2b04ba00030d5d018f0d5e0b2b04ba00030d5e018e0d5f0b2b04ba00030d5f018e0d5f0b2b04b900030d5f018e0d600b2a04b900030d60018e0d600b2b04b900030d60018d0d610b2b04b900030d61018d0d610b2a04b800030d61018d0d620b2b04b800030d62018c0d630b2b04b800030d63018c0d630b2a04b600030d63018c0d640b2b04b700030d64018b0d650b2b04b600030d65018b0d660b2b04b600030d66018b0d660b2a04b600030d66018b0d660b2b04b600030d66018a0d670b2a04b400030d67018a0d670b2a04b400030d67018a0d680b2b04b500030d6801890d690b2b04b500030d6901890d690b2b04b500030d6901890d6a0b2a04b300030d6a01890d6b0b2b04b400030d6b01880d6b0b2b04b300030d6b01880d6d0b2a04b200030d6d01880d6d0b2b04b300030d6d01870d6d0b2b04b200030d6d01870d6d0b2b04b200030d6d01870d6e0b2a04b100030d6e0187⟩

theorem packedK5J1W4598_checked : checkPackedProductPage 6098 5 1 packedK5J1W4598 = true := by
  decide +kernel

private theorem packedK5J1W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4598_checked hwLo hwHi

def packedK5J1W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xd450b2b04c700030d45019b0d450b2b04c600030d45019b0d460b2a04c500030d46019b0d460b2b04c600030d46019a0d470b2b04c500030d47019a0d470b2a04c400030d47019a0d480b2b04c500030d4801990d490b2b04c500030d4901990d4a0b2b04c400030d4a01990d4a0b2b04c400030d4a01990d4b0b2b04c400030d4b01980d4c0b2a04c200030d4c01980d4c0b2a04c200030d4c01980d4d0b2b04c300030d4d01970d4d0b2b04c300030d4d01970d4e0b2b04c200030d4e01970d4e0b2b04c200030d4e01960d4e0b2b04c200030d4e01960d4f0b2b04c200030d4f01960d500b2a04c100030d5001960d500b2b04c100030d5001950d510b2a04c000030d5101950d530b2904be00030d5301950d540b2b04bf00030d5401940d540b2b04bf00030d5401940d540b2a04be00030d5401940d550b2a04bd00030d5501940d550b2b04be00030d5501930d550b2b04be00030d5501930d550b2a04bd00030d5501930d560b2b04be00030d5601920d560b2b04be00030d5601920d570b2b04bd00030d5701920d580b2a04bc00030d5801920d590b2b04bd00030d5901910d590b2b04bd00030d590191⟩

theorem packedK5J1W4634_checked : checkPackedProductPage 6098 5 1 packedK5J1W4634 = true := by
  decide +kernel

private theorem packedK5J1W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4634_checked hwLo hwHi

def packedK5J1W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xd300b2a04d100030d3001a60d300b2b04d100030d3001a50d310b2a04d000030d3101a50d310b2a04d000030d3101a50d320b2b04d000030d3201a40d330b2b04cf00030d3301a40d330b2b04cf00030d3301a40d340b2b04cf00030d3401a30d360b2904cd00030d3601a30d360b2904cd00030d3601a30d360b2904cd00030d3601a30d360b2b04ce00030d3601a20d370b2b04ce00030d3701a20d370b2a04cd00030d3701a20d380b2b04cd00030d3801a10d390b2b04cd00030d3901a10d390b2b04cc00030d3901a10d3a0b2b04cc00030d3a01a10d3a0b2b04cc00030d3a01a00d3b0b2b04cb00030d3b01a00d3c0b2a04cb00030d3c01a00d3d0b2b04ca00030d3d019f0d3e0b2b04ca00030d3e019f0d3e0b2a04ca00030d3e019f0d3e0b2a04c900030d3e019f0d3e0b2b04ca00030d3e019e0d400b2b04c900030d40019e0d400b2a04c800030d40019e0d410b2b04c900030d41019d0d410b2b04c900030d41019d0d410b2a04c800030d41019d0d420b2a04c600030d42019d0d420b2b04c700030d42019c0d430b2b04c700030d43019c0d430b2a04c700030d43019c0d440b2c04c800030d44019b⟩

theorem packedK5J1W4670_checked : checkPackedProductPage 6098 5 1 packedK5J1W4670 = true := by
  decide +kernel

private theorem packedK5J1W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4670_checked hwLo hwHi

def packedK5J1W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xd1b0b2b04db00030d1b01b00d1c0b2b04db00030d1c01b00d1c0b2b04db00030d1c01af0d1d0b2b04da00030d1d01af0d1d0b2a04da00030d1d01af0d1e0b2b04da00030d1e01ae0d1f0b2b04d900030d1f01ae0d200b2a04d900030d2001ae0d200b2a04d900030d2001ae0d200b2b04d900030d2001ad0d210b2b04d900030d2101ad0d210b2a04d700030d2101ad0d220b2b04d800030d2201ac0d230b2b04d800030d2301ac0d230b2b04d700030d2301ac0d240b2a04d600030d2401ac0d250b2b04d700030d2501ab0d250b2b04d600030d2501ab0d260b2a04d600030d2601ab0d260b2b04d600030d2601aa0d260b2b04d500030d2601aa0d270b2b04d500030d2701aa0d280b2a04d500030d2801aa0d280b2b04d500030d2801a90d290b2b04d500030d2901a90d2a0b2a04d400030d2a01a90d2b0b2b04d400030d2b01a80d2b0b2b04d400030d2b01a80d2b0b2a04d200030d2b01a80d2c0b2a04d200030d2c01a80d2c0b2b04d300030d2c01a70d2d0b2b04d300030d2d01a70d2e0b2b04d200030d2e01a70d2e0b2b04d200030d2e01a60d2f0b2b04d200030d2f01a60d2f0b2b04d100030d2f01a6⟩

theorem packedK5J1W4706_checked : checkPackedProductPage 6098 5 1 packedK5J1W4706 = true := by
  decide +kernel

private theorem packedK5J1W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4706_checked hwLo hwHi

def packedK5J1W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xd070b2b04e600030d0701ba0d070b2a04e500030d0701ba0d070b2a04e500030d0701ba0d080b2b04e400030d0801b90d090b2b04e400030d0901b90d0a0b2a04e300030d0a01b90d0a0b2a04e300030d0a01b90d0a0b2b04e400030d0a01b80d0b0b2b04e300030d0b01b80d0b0b2b04e300030d0b01b80d0c0b2b04e300030d0c01b70d0d0b2b04e200030d0d01b70d0d0b2b04e200030d0d01b70d0f0b2a04e100030d0f01b70d0f0b2b04e200030d0f01b60d0f0b2b04e100030d0f01b60d100b2b04e100030d1001b60d100b2c04e200030d1001b50d110b2b04e100030d1101b50d110b2a04e000030d1101b50d120b2a04e000030d1201b50d120b2b04e000030d1201b40d130b2a04df00030d1301b40d140b2a04df00030d1401b40d150b2b04df00030d1501b30d150b2b04df00030d1501b30d150b2a04dd00030d1501b30d160b2a04dd00030d1601b30d170b2b04de00030d1701b20d180b2a04dc00030d1801b20d180b2a04dc00030d1801b20d190b2b04dd00030d1901b10d190b2b04dc00030d1901b10d190b2b04dc00030d1901b10d1a0b2c04dc00030d1a01b00d1a0b2b04dc00030d1a01b0⟩

theorem packedK5J1W4742_checked : checkPackedProductPage 6098 5 1 packedK5J1W4742 = true := by
  decide +kernel

private theorem packedK5J1W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4742_checked hwLo hwHi

def packedK5J1W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xcf10b2a04f000030cf101c50cf20b2b04f000030cf201c40cf30b2b04f000030cf301c40cf40b2a04ee00030cf401c40cf40b2a04ee00030cf401c40cf60b2b04ee00030cf601c30cf60b2a04ed00030cf601c30cf60b2a04ed00030cf601c30cf70b2b04ee00030cf701c20cf70b2b04ee00030cf701c20cf70b2a04ed00030cf701c20cf80b2a04ec00030cf801c20cf80b2b04ed00030cf801c10cf90b2b04ed00030cf901c10cf90b2a04ec00030cf901c10cfa0b2b04ec00030cfa01c00cfb0b2b04ec00030cfb01c00cfb0b2a04eb00030cfb01c00cfc0b2a04eb00030cfc01c00cfc0b2b04eb00030cfc01bf0cfd0b2b04ea00030cfd01bf0cfe0b2b04ea00030cfe01bf0cff0b2b04ea00030cff01be0cff0b2a04ea00030cff01be0d000b2a04e900030d0001be0d000b2a04e800030d0001be0d010b2b04e900030d0101bd0d010b2b04e900030d0101bd0d020b2b04e800030d0201bd0d020b2b04e800030d0201bc0d030b2b04e800030d0301bc0d040b2a04e700030d0401bc0d040b2b04e700030d0401bb0d050b2b04e700030d0501bb0d050b2b04e600030d0501bb0d060b2a04e500030d0601bb⟩

theorem packedK5J1W4778_checked : checkPackedProductPage 6098 5 1 packedK5J1W4778 = true := by
  decide +kernel

private theorem packedK5J1W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4778_checked hwLo hwHi

def packedK5J1W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xcde0b2a04f900030cde01cf0cde0b2a04f900030cde01cf0cde0b2a04f900030cde01cf0cdf0b2b04fa00030cdf01ce0cdf0b2b04fa00030cdf01ce0ce00b2b04f900030ce001ce0ce00b2b04f900030ce001cd0ce00b2b04f900030ce001cd0ce10b2b04f800030ce101cd0ce20b2a04f800030ce201cd0ce20b2b04f800030ce201cc0ce30b2b04f800030ce301cc0ce40b2b04f700030ce401cc0ce40b2b04f600030ce401cb0ce50b2b04f600030ce501cb0ce50b2b04f600030ce501cb0ce60b2a04f600030ce601cb0ce60b2b04f600030ce601ca0ce70b2a04f500030ce701ca0ce80b2a04f500030ce801ca0ce80b2b04f500030ce801c90ce90b2b04f500030ce901c90cea0b2a04f400030cea01c90cea0b2b04f400030cea01c80cea0b2b04f400030cea01c80ceb0b2b04f300030ceb01c80cec0b2a04f200030cec01c80cec0b2b04f300030cec01c70ced0b2b04f300030ced01c70ced0b2a04f200030ced01c70cef0b2b04f200030cef01c60cef0b2b04f200030cef01c60cef0b2b04f100030cef01c60cf00b2a04f100030cf001c60cf00b2b04f100030cf001c50cf10b2b04f100030cf101c5⟩

theorem packedK5J1W4814_checked : checkPackedProductPage 6098 5 1 packedK5J1W4814 = true := by
  decide +kernel

private theorem packedK5J1W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4814_checked hwLo hwHi

def packedK5J1W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xcc80b29050400030cc801da0cc90b2b050500030cc901d90cc90b2a050400030cc901d90cca0b2a050300030cca01d90ccb0b2b050300030ccb01d80ccb0b2b050300030ccb01d80ccb0b2b050300030ccb01d80ccc0b29050000030ccc01d80ccc0b2a050100030ccc01d70ccd0b2a050100030ccd01d70cce0b2a050100030cce01d70ccf0b2b050100030ccf01d60ccf0b2b050100030ccf01d60ccf0b2b050100030ccf01d60cd00b2b050100030cd001d50cd00b2b050100030cd001d50cd10b2b050100030cd101d50cd20b2a050000030cd201d50cd30b2b050000030cd301d40cd40b2b04ff00030cd401d40cd40b2b04ff00030cd401d40cd40b2b050000030cd401d30cd40b2b04ff00030cd401d30cd50b2a04fe00030cd501d30cd70b2a04fd00030cd701d30cd70b2b04fd00030cd701d20cd70b2b04fd00030cd701d20cd80b2b04fd00030cd801d20cd80b2b04fd00030cd801d10cd90b2b04fd00030cd901d10cd90b2b04fc00030cd901d10cda0b2a04fb00030cda01d10cda0b2b04fc00030cda01d00cdb0b2b04fc00030cdb01d00cdc0b2a04fa00030cdc01d00cdc0b2b04fb00030cdc01cf⟩

theorem packedK5J1W4850_checked : checkPackedProductPage 6098 5 1 packedK5J1W4850 = true := by
  decide +kernel

private theorem packedK5J1W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4850_checked hwLo hwHi

def packedK5J1W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xcb30b2b050f00030cb301e40cb30b2a050f00030cb301e40cb40b2b050f00030cb401e30cb60b2a050c00030cb601e30cb60b29050c00030cb601e30cb60b29050c00030cb601e30cb60b2a050d00030cb601e20cb70b2a050d00030cb701e20cb80b2a050c00030cb801e20cb80b2b050d00030cb801e10cb90b2b050d00030cb901e10cb90b2b050c00030cb901e10cba0b2c050d00030cba01e00cba0b2b050c00030cba01e00cbb0b2b050b00030cbb01e00cbc0b2a050a00030cbc01e00cbd0b2b050a00030cbd01df0cbd0b2b050a00030cbd01df0cbd0b2a050a00030cbd01df0cbf0b2b050900030cbf01de0cbf0b2b050900030cbf01de0cc00b2b050900030cc001de0cc00b2a050900030cc001de0cc00b2b050900030cc001dd0cc10b2b050900030cc101dd0cc10b2a050800030cc101dd0cc20b2c050900030cc201dc0cc20b2b050800030cc201dc0cc30b2b050700030cc301dc0cc40b2a050700030cc401dc0cc40b2b050700030cc401db0cc50b2b050700030cc501db0cc50b2a050600030cc501db0cc60b2b050600030cc601da0cc80b2b050500030cc801da0cc80b2b050500030cc801da⟩

theorem packedK5J1W4886_checked : checkPackedProductPage 6098 5 1 packedK5J1W4886 = true := by
  decide +kernel

private theorem packedK5J1W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4886_checked hwLo hwHi

def packedK5J1W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xcad0b2c051300030cad01e70cad0b2b051300030cad01e70cad0b2b051300030cad01e70cad0b2a051200030cad01e70cae0b2a051200030cae01e70caf0b2b051200030caf01e60caf0b2b051200030caf01e60cb00b2b051100030cb001e60cb10b2b051100030cb101e50cb10b2b051100030cb101e50cb10b2a051000030cb101e50cb20b2a051000030cb201e50cb30b2b050f00030cb301e4⟩

theorem packedK5J1W4922_checked : checkPackedProductPage 6098 5 1 packedK5J1W4922 = true := by
  decide +kernel

private theorem packedK5J1W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
  exact packed_product_page_covers_weight packedK5J1W4922_checked hwLo hwHi

theorem product_rows_k5_j1_covered6098 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 1 row = true := by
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
  ⟨4598, 36, 3, 0xd590b2a04bb00030d5901910d5a0b2b04bc00030d5a01900d5b0b2b04bc00030d5b01900d5b0b2b04bb00030d5b01900d5c0b2a04ba00030d5c01900d5d0b2b04bb00030d5d018f0d5d0b2b04bb00030d5d018f0d5d0b2b04ba00030d5d018f0d5e0b2b04ba00030d5e018e0d5f0b2b04ba00030d5f018e0d5f0b2b04b900030d5f018e0d600b2a04b900030d60018e0d600b2b04b900030d60018d0d610b2b04b900030d61018d0d610b2a04b800030d61018d0d620b2b04b800030d62018c0d630b2b04b800030d63018c0d630b2a04b600030d63018c0d640b2b04b700030d64018b0d650b2b04b600030d65018b0d660b2b04b600030d66018b0d660b2a04b600030d66018b0d660b2b04b600030d66018a0d670b2a04b400030d67018a0d670b2a04b400030d67018a0d680b2b04b500030d6801890d690b2b04b500030d6901890d690b2b04b500030d6901890d6a0b2a04b300030d6a01890d6b0b2b04b400030d6b01880d6b0b2b04b300030d6b01880d6d0b2a04b200030d6d01880d6d0b2b04b300030d6d01870d6d0b2b04b200030d6d01870d6d0b2b04b200030d6d01870d6e0b2a04b100030d6e0187⟩

theorem packedK5J2W4598_checked : checkPackedProductPage 6098 5 2 packedK5J2W4598 = true := by
  decide +kernel

private theorem packedK5J2W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4598_checked hwLo hwHi

def packedK5J2W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xd450b2b04c700030d45019b0d450b2b04c600030d45019b0d460b2a04c500030d46019b0d460b2b04c600030d46019a0d470b2b04c500030d47019a0d470b2a04c400030d47019a0d480b2b04c500030d4801990d490b2b04c500030d4901990d4a0b2b04c400030d4a01990d4a0b2b04c400030d4a01990d4b0b2b04c400030d4b01980d4c0b2a04c200030d4c01980d4c0b2a04c200030d4c01980d4d0b2b04c300030d4d01970d4d0b2b04c300030d4d01970d4e0b2b04c200030d4e01970d4e0b2b04c200030d4e01960d4e0b2b04c200030d4e01960d4f0b2b04c200030d4f01960d500b2a04c100030d5001960d500b2b04c100030d5001950d510b2a04c000030d5101950d530b2904be00030d5301950d540b2b04bf00030d5401940d540b2b04bf00030d5401940d540b2a04be00030d5401940d550b2a04bd00030d5501940d550b2b04be00030d5501930d550b2b04be00030d5501930d550b2a04bd00030d5501930d560b2b04be00030d5601920d560b2b04be00030d5601920d570b2b04bd00030d5701920d580b2a04bc00030d5801920d590b2b04bd00030d5901910d590b2b04bd00030d590191⟩

theorem packedK5J2W4634_checked : checkPackedProductPage 6098 5 2 packedK5J2W4634 = true := by
  decide +kernel

private theorem packedK5J2W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4634_checked hwLo hwHi

def packedK5J2W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xd300b2a04d100030d3001a60d300b2b04d100030d3001a50d310b2a04d000030d3101a50d310b2a04d000030d3101a50d320b2b04d000030d3201a40d330b2b04cf00030d3301a40d330b2b04cf00030d3301a40d340b2b04cf00030d3401a30d360b2904cd00030d3601a30d360b2904cd00030d3601a30d360b2904cd00030d3601a30d360b2b04ce00030d3601a20d370b2b04ce00030d3701a20d370b2a04cd00030d3701a20d380b2b04cd00030d3801a10d390b2b04cd00030d3901a10d390b2b04cc00030d3901a10d3a0b2b04cc00030d3a01a10d3a0b2b04cc00030d3a01a00d3b0b2b04cb00030d3b01a00d3c0b2a04cb00030d3c01a00d3d0b2b04ca00030d3d019f0d3e0b2b04ca00030d3e019f0d3e0b2a04ca00030d3e019f0d3e0b2a04c900030d3e019f0d3e0b2b04ca00030d3e019e0d400b2b04c900030d40019e0d400b2a04c800030d40019e0d410b2b04c900030d41019d0d410b2b04c900030d41019d0d410b2a04c800030d41019d0d420b2a04c600030d42019d0d420b2b04c700030d42019c0d430b2b04c700030d43019c0d430b2a04c700030d43019c0d440b2c04c800030d44019b⟩

theorem packedK5J2W4670_checked : checkPackedProductPage 6098 5 2 packedK5J2W4670 = true := by
  decide +kernel

private theorem packedK5J2W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4670_checked hwLo hwHi

def packedK5J2W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xd1b0b2b04db00030d1b01b00d1c0b2b04db00030d1c01b00d1c0b2b04db00030d1c01af0d1d0b2b04da00030d1d01af0d1d0b2a04da00030d1d01af0d1e0b2b04da00030d1e01ae0d1f0b2b04d900030d1f01ae0d200b2a04d900030d2001ae0d200b2a04d900030d2001ae0d200b2b04d900030d2001ad0d210b2b04d900030d2101ad0d210b2a04d700030d2101ad0d220b2b04d800030d2201ac0d230b2b04d800030d2301ac0d230b2b04d700030d2301ac0d240b2a04d600030d2401ac0d250b2b04d700030d2501ab0d250b2b04d600030d2501ab0d260b2a04d600030d2601ab0d260b2b04d600030d2601aa0d260b2b04d500030d2601aa0d270b2b04d500030d2701aa0d280b2a04d500030d2801aa0d280b2b04d500030d2801a90d290b2b04d500030d2901a90d2a0b2a04d400030d2a01a90d2b0b2b04d400030d2b01a80d2b0b2b04d400030d2b01a80d2b0b2a04d200030d2b01a80d2c0b2a04d200030d2c01a80d2c0b2b04d300030d2c01a70d2d0b2b04d300030d2d01a70d2e0b2b04d200030d2e01a70d2e0b2b04d200030d2e01a60d2f0b2b04d200030d2f01a60d2f0b2b04d100030d2f01a6⟩

theorem packedK5J2W4706_checked : checkPackedProductPage 6098 5 2 packedK5J2W4706 = true := by
  decide +kernel

private theorem packedK5J2W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4706_checked hwLo hwHi

def packedK5J2W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xd070b2b04e600030d0701ba0d070b2a04e500030d0701ba0d070b2a04e500030d0701ba0d080b2b04e400030d0801b90d090b2b04e400030d0901b90d0a0b2a04e300030d0a01b90d0a0b2a04e300030d0a01b90d0a0b2b04e400030d0a01b80d0b0b2b04e300030d0b01b80d0b0b2b04e300030d0b01b80d0c0b2b04e300030d0c01b70d0d0b2b04e200030d0d01b70d0d0b2b04e200030d0d01b70d0f0b2a04e100030d0f01b70d0f0b2b04e200030d0f01b60d0f0b2b04e100030d0f01b60d100b2b04e100030d1001b60d100b2c04e200030d1001b50d110b2b04e100030d1101b50d110b2a04e000030d1101b50d120b2a04e000030d1201b50d120b2b04e000030d1201b40d130b2a04df00030d1301b40d140b2a04df00030d1401b40d150b2b04df00030d1501b30d150b2b04df00030d1501b30d150b2a04dd00030d1501b30d160b2a04dd00030d1601b30d170b2b04de00030d1701b20d180b2a04dc00030d1801b20d180b2a04dc00030d1801b20d190b2b04dd00030d1901b10d190b2b04dc00030d1901b10d190b2b04dc00030d1901b10d1a0b2c04dc00030d1a01b00d1a0b2b04dc00030d1a01b0⟩

theorem packedK5J2W4742_checked : checkPackedProductPage 6098 5 2 packedK5J2W4742 = true := by
  decide +kernel

private theorem packedK5J2W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4742_checked hwLo hwHi

def packedK5J2W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xcf10b2a04f000030cf101c50cf20b2b04f000030cf201c40cf30b2b04f000030cf301c40cf40b2a04ee00030cf401c40cf40b2a04ee00030cf401c40cf60b2b04ee00030cf601c30cf60b2a04ed00030cf601c30cf60b2a04ed00030cf601c30cf70b2b04ee00030cf701c20cf70b2b04ee00030cf701c20cf70b2a04ed00030cf701c20cf80b2a04ec00030cf801c20cf80b2b04ed00030cf801c10cf90b2b04ed00030cf901c10cf90b2a04ec00030cf901c10cfa0b2b04ec00030cfa01c00cfb0b2b04ec00030cfb01c00cfb0b2a04eb00030cfb01c00cfc0b2a04eb00030cfc01c00cfc0b2b04eb00030cfc01bf0cfd0b2b04ea00030cfd01bf0cfe0b2b04ea00030cfe01bf0cff0b2b04ea00030cff01be0cff0b2a04ea00030cff01be0d000b2a04e900030d0001be0d000b2a04e800030d0001be0d010b2b04e900030d0101bd0d010b2b04e900030d0101bd0d020b2b04e800030d0201bd0d020b2b04e800030d0201bc0d030b2b04e800030d0301bc0d040b2a04e700030d0401bc0d040b2b04e700030d0401bb0d050b2b04e700030d0501bb0d050b2b04e600030d0501bb0d060b2a04e500030d0601bb⟩

theorem packedK5J2W4778_checked : checkPackedProductPage 6098 5 2 packedK5J2W4778 = true := by
  decide +kernel

private theorem packedK5J2W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4778_checked hwLo hwHi

def packedK5J2W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xcde0b2a04f900030cde01cf0cde0b2a04f900030cde01cf0cde0b2a04f900030cde01cf0cdf0b2b04fa00030cdf01ce0cdf0b2b04fa00030cdf01ce0ce00b2b04f900030ce001ce0ce00b2b04f900030ce001cd0ce00b2b04f900030ce001cd0ce10b2b04f800030ce101cd0ce20b2a04f800030ce201cd0ce20b2b04f800030ce201cc0ce30b2b04f800030ce301cc0ce40b2b04f700030ce401cc0ce40b2b04f600030ce401cb0ce50b2b04f600030ce501cb0ce50b2b04f600030ce501cb0ce60b2a04f600030ce601cb0ce60b2b04f600030ce601ca0ce70b2a04f500030ce701ca0ce80b2a04f500030ce801ca0ce80b2b04f500030ce801c90ce90b2b04f500030ce901c90cea0b2a04f400030cea01c90cea0b2b04f400030cea01c80cea0b2b04f400030cea01c80ceb0b2b04f300030ceb01c80cec0b2a04f200030cec01c80cec0b2b04f300030cec01c70ced0b2b04f300030ced01c70ced0b2a04f200030ced01c70cef0b2b04f200030cef01c60cef0b2b04f200030cef01c60cef0b2b04f100030cef01c60cf00b2a04f100030cf001c60cf00b2b04f100030cf001c50cf10b2b04f100030cf101c5⟩

theorem packedK5J2W4814_checked : checkPackedProductPage 6098 5 2 packedK5J2W4814 = true := by
  decide +kernel

private theorem packedK5J2W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4814_checked hwLo hwHi

def packedK5J2W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xcc80b29050400030cc801da0cc90b2b050500030cc901d90cc90b2a050400030cc901d90cca0b2a050300030cca01d90ccb0b2b050300030ccb01d80ccb0b2b050300030ccb01d80ccb0b2b050300030ccb01d80ccc0b29050000030ccc01d80ccc0b2a050100030ccc01d70ccd0b2a050100030ccd01d70cce0b2a050100030cce01d70ccf0b2b050100030ccf01d60ccf0b2b050100030ccf01d60ccf0b2b050100030ccf01d60cd00b2b050100030cd001d50cd00b2b050100030cd001d50cd10b2b050100030cd101d50cd20b2a050000030cd201d50cd30b2b050000030cd301d40cd40b2b04ff00030cd401d40cd40b2b04ff00030cd401d40cd40b2b050000030cd401d30cd40b2b04ff00030cd401d30cd50b2a04fe00030cd501d30cd70b2a04fd00030cd701d30cd70b2b04fd00030cd701d20cd70b2b04fd00030cd701d20cd80b2b04fd00030cd801d20cd80b2b04fd00030cd801d10cd90b2b04fd00030cd901d10cd90b2b04fc00030cd901d10cda0b2a04fb00030cda01d10cda0b2b04fc00030cda01d00cdb0b2b04fc00030cdb01d00cdc0b2a04fa00030cdc01d00cdc0b2b04fb00030cdc01cf⟩

theorem packedK5J2W4850_checked : checkPackedProductPage 6098 5 2 packedK5J2W4850 = true := by
  decide +kernel

private theorem packedK5J2W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4850_checked hwLo hwHi

def packedK5J2W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xcb30b2b050f00030cb301e40cb30b2a050f00030cb301e40cb40b2b050f00030cb401e30cb60b2a050c00030cb601e30cb60b29050c00030cb601e30cb60b29050c00030cb601e30cb60b2a050d00030cb601e20cb70b2a050d00030cb701e20cb80b2a050c00030cb801e20cb80b2b050d00030cb801e10cb90b2b050d00030cb901e10cb90b2b050c00030cb901e10cba0b2c050d00030cba01e00cba0b2b050c00030cba01e00cbb0b2b050b00030cbb01e00cbc0b2a050a00030cbc01e00cbd0b2b050a00030cbd01df0cbd0b2b050a00030cbd01df0cbd0b2a050a00030cbd01df0cbf0b2b050900030cbf01de0cbf0b2b050900030cbf01de0cc00b2b050900030cc001de0cc00b2a050900030cc001de0cc00b2b050900030cc001dd0cc10b2b050900030cc101dd0cc10b2a050800030cc101dd0cc20b2c050900030cc201dc0cc20b2b050800030cc201dc0cc30b2b050700030cc301dc0cc40b2a050700030cc401dc0cc40b2b050700030cc401db0cc50b2b050700030cc501db0cc50b2a050600030cc501db0cc60b2b050600030cc601da0cc80b2b050500030cc801da0cc80b2b050500030cc801da⟩

theorem packedK5J2W4886_checked : checkPackedProductPage 6098 5 2 packedK5J2W4886 = true := by
  decide +kernel

private theorem packedK5J2W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4886_checked hwLo hwHi

def packedK5J2W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xcad0b2c051300030cad01e70cad0b2b051300030cad01e70cad0b2b051300030cad01e70cad0b2a051200030cad01e70cae0b2a051200030cae01e70caf0b2b051200030caf01e60caf0b2b051200030caf01e60cb00b2b051100030cb001e60cb10b2b051100030cb101e50cb10b2b051100030cb101e50cb10b2a051000030cb101e50cb20b2a051000030cb201e50cb30b2b050f00030cb301e4⟩

theorem packedK5J2W4922_checked : checkPackedProductPage 6098 5 2 packedK5J2W4922 = true := by
  decide +kernel

private theorem packedK5J2W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
  exact packed_product_page_covers_weight packedK5J2W4922_checked hwLo hwHi

theorem product_rows_k5_j2_covered6098 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 2 row = true := by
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
  ⟨4598, 36, 3, 0xd590b2804ba00030d5901910d5a0b2a04bb00030d5a01900d5b0b2a04bb00030d5b01900d5b0b2904ba00030d5b01900d5c0b2804b900030d5c01900d5d0b2a04ba00030d5d018f0d5d0b2a04ba00030d5d018f0d5d0b2904b900030d5d018f0d5e0b2a04b900030d5e018e0d5f0b2a04b900030d5f018e0d5f0b2904b800030d5f018e0d600b2904b800030d60018e0d600b2a04b800030d60018d0d610b2904b800030d61018d0d610b2904b700030d61018d0d620b2904b700030d62018c0d630b2904b700030d63018c0d630b2904b500030d63018c0d640b2a04b600030d64018b0d650b2904b500030d65018b0d660b2904b500030d66018b0d660b2904b500030d66018b0d660b2a04b500030d66018a0d670b2904b300030d67018a0d670b2904b300030d67018a0d680b2a04b400030d6801890d690b2a04b400030d6901890d690b2a04b400030d6901890d6a0b2904b200030d6a01890d6b0b2a04b300030d6b01880d6b0b2904b200030d6b01880d6d0b2904b100030d6d01880d6d0b2a04b200030d6d01870d6d0b2904b100030d6d01870d6d0b2904b100030d6d01870d6e0b2904b000030d6e0187⟩

theorem packedK5J3W4598_checked : checkPackedProductPage 6098 5 3 packedK5J3W4598 = true := by
  decide +kernel

private theorem packedK5J3W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4598_checked hwLo hwHi

def packedK5J3W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xd450b2a04c600030d45019b0d450b2904c500030d45019b0d460b2804c400030d46019b0d460b2a04c500030d46019a0d470b2904c400030d47019a0d470b2804c300030d47019a0d480b2a04c400030d4801990d490b2a04c400030d4901990d4a0b2904c300030d4a01990d4a0b2904c300030d4a01990d4b0b2a04c300030d4b01980d4c0b2904c100030d4c01980d4c0b2904c100030d4c01980d4d0b2a04c200030d4d01970d4d0b2a04c200030d4d01970d4e0b2904c100030d4e01970d4e0b2a04c100030d4e01960d4e0b2a04c100030d4e01960d4f0b2a04c100030d4f01960d500b2904c000030d5001960d500b2904c000030d5001950d510b2904bf00030d5101950d530b2804bd00030d5301950d540b2904be00030d5401940d540b2904be00030d5401940d540b2904bd00030d5401940d550b2804bc00030d5501940d550b2904bd00030d5501930d550b2904bd00030d5501930d550b2804bc00030d5501930d560b2a04bd00030d5601920d560b2a04bd00030d5601920d570b2904bc00030d5701920d580b2804bb00030d5801920d590b2a04bc00030d5901910d590b2a04bc00030d590191⟩

theorem packedK5J3W4634_checked : checkPackedProductPage 6098 5 3 packedK5J3W4634 = true := by
  decide +kernel

private theorem packedK5J3W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4634_checked hwLo hwHi

def packedK5J3W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xd300b2904d000030d3001a60d300b2a04d000030d3001a50d310b2904cf00030d3101a50d310b2904cf00030d3101a50d320b2a04cf00030d3201a40d330b2904ce00030d3301a40d330b2904ce00030d3301a40d340b2a04ce00030d3401a30d360b2804cc00030d3601a30d360b2804cc00030d3601a30d360b2804cc00030d3601a30d360b2904cd00030d3601a20d370b2904cd00030d3701a20d370b2904cc00030d3701a20d380b2a04cc00030d3801a10d390b2a04cc00030d3901a10d390b2904cb00030d3901a10d3a0b2904cb00030d3a01a10d3a0b2a04cb00030d3a01a00d3b0b2904ca00030d3b01a00d3c0b2904ca00030d3c01a00d3d0b2904c900030d3d019f0d3e0b2904c900030d3e019f0d3e0b2904c900030d3e019f0d3e0b2804c800030d3e019f0d3e0b2a04c900030d3e019e0d400b2904c800030d40019e0d400b2904c700030d40019e0d410b2904c800030d41019d0d410b2904c800030d41019d0d410b2904c700030d41019d0d420b2804c500030d42019d0d420b2904c600030d42019c0d430b2904c600030d43019c0d430b2904c600030d43019c0d440b2a04c700030d44019b⟩

theorem packedK5J3W4670_checked : checkPackedProductPage 6098 5 3 packedK5J3W4670 = true := by
  decide +kernel

private theorem packedK5J3W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4670_checked hwLo hwHi

def packedK5J3W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xd1b0b2904da00030d1b01b00d1c0b2904da00030d1c01b00d1c0b2a04da00030d1c01af0d1d0b2904d900030d1d01af0d1d0b2904d900030d1d01af0d1e0b2a04d900030d1e01ae0d1f0b2904d800030d1f01ae0d200b2804d800030d2001ae0d200b2804d800030d2001ae0d200b2904d800030d2001ad0d210b2904d800030d2101ad0d210b2904d600030d2101ad0d220b2a04d700030d2201ac0d230b2a04d700030d2301ac0d230b2904d600030d2301ac0d240b2804d500030d2401ac0d250b2a04d600030d2501ab0d250b2904d500030d2501ab0d260b2904d500030d2601ab0d260b2a04d500030d2601aa0d260b2904d400030d2601aa0d270b2904d400030d2701aa0d280b2904d400030d2801aa0d280b2a04d400030d2801a90d290b2a04d400030d2901a90d2a0b2904d300030d2a01a90d2b0b2a04d300030d2b01a80d2b0b2a04d300030d2b01a80d2b0b2804d100030d2b01a80d2c0b2804d100030d2c01a80d2c0b2a04d200030d2c01a70d2d0b2a04d200030d2d01a70d2e0b2904d100030d2e01a70d2e0b2a04d100030d2e01a60d2f0b2a04d100030d2f01a60d2f0b2904d000030d2f01a6⟩

theorem packedK5J3W4706_checked : checkPackedProductPage 6098 5 3 packedK5J3W4706 = true := by
  decide +kernel

private theorem packedK5J3W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4706_checked hwLo hwHi

def packedK5J3W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xd070b2a04e500030d0701ba0d070b2904e400030d0701ba0d070b2904e400030d0701ba0d080b2904e300030d0801b90d090b2904e300030d0901b90d0a0b2904e200030d0a01b90d0a0b2804e200030d0a01b90d0a0b2a04e300030d0a01b80d0b0b2904e200030d0b01b80d0b0b2904e200030d0b01b80d0c0b2a04e200030d0c01b70d0d0b2904e100030d0d01b70d0d0b2904e100030d0d01b70d0f0b2804e000030d0f01b70d0f0b2a04e100030d0f01b60d0f0b2904e000030d0f01b60d100b2904e000030d1001b60d100b2a04e100030d1001b50d110b2a04e000030d1101b50d110b2904df00030d1101b50d120b2904df00030d1201b50d120b2904df00030d1201b40d130b2904de00030d1301b40d140b2904de00030d1401b40d150b2a04de00030d1501b30d150b2a04de00030d1501b30d150b2904dc00030d1501b30d160b2804dc00030d1601b30d170b2a04dd00030d1701b20d180b2904db00030d1801b20d180b2904db00030d1801b20d190b2a04dc00030d1901b10d190b2904db00030d1901b10d190b2904db00030d1901b10d1a0b2a04db00030d1a01b00d1a0b2a04db00030d1a01b0⟩

theorem packedK5J3W4742_checked : checkPackedProductPage 6098 5 3 packedK5J3W4742 = true := by
  decide +kernel

private theorem packedK5J3W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4742_checked hwLo hwHi

def packedK5J3W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xcf10b2804ef00030cf101c50cf20b2904ef00030cf201c40cf30b2904ef00030cf301c40cf40b2804ed00030cf401c40cf40b2804ed00030cf401c40cf60b2904ed00030cf601c30cf60b2904ec00030cf601c30cf60b2804ec00030cf601c30cf70b2a04ed00030cf701c20cf70b2a04ed00030cf701c20cf70b2904ec00030cf701c20cf80b2804eb00030cf801c20cf80b2a04ec00030cf801c10cf90b2904ec00030cf901c10cf90b2804eb00030cf901c10cfa0b2904eb00030cfa01c00cfb0b2904eb00030cfb01c00cfb0b2904ea00030cfb01c00cfc0b2904ea00030cfc01c00cfc0b2a04ea00030cfc01bf0cfd0b2904e900030cfd01bf0cfe0b2904e900030cfe01bf0cff0b2a04e900030cff01be0cff0b2904e900030cff01be0d000b2904e800030d0001be0d000b2804e700030d0001be0d010b2a04e800030d0101bd0d010b2a04e800030d0101bd0d020b2904e700030d0201bd0d020b2a04e700030d0201bc0d030b2a04e700030d0301bc0d040b2904e600030d0401bc0d040b2a04e600030d0401bb0d050b2a04e600030d0501bb0d050b2904e500030d0501bb0d060b2904e400030d0601bb⟩

theorem packedK5J3W4778_checked : checkPackedProductPage 6098 5 3 packedK5J3W4778 = true := by
  decide +kernel

private theorem packedK5J3W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4778_checked hwLo hwHi

def packedK5J3W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xcde0b2904f800030cde01cf0cde0b2904f800030cde01cf0cde0b2904f800030cde01cf0cdf0b2a04f900030cdf01ce0cdf0b2a04f900030cdf01ce0ce00b2904f800030ce001ce0ce00b2a04f800030ce001cd0ce00b2a04f800030ce001cd0ce10b2904f700030ce101cd0ce20b2904f700030ce201cd0ce20b2a04f700030ce201cc0ce30b2a04f700030ce301cc0ce40b2904f600030ce401cc0ce40b2904f500030ce401cb0ce50b2904f500030ce501cb0ce50b2904f500030ce501cb0ce60b2904f500030ce601cb0ce60b2a04f500030ce601ca0ce70b2904f400030ce701ca0ce80b2904f400030ce801ca0ce80b2a04f400030ce801c90ce90b2a04f400030ce901c90cea0b2904f300030cea01c90cea0b2a04f300030cea01c80cea0b2a04f300030cea01c80ceb0b2904f200030ceb01c80cec0b2804f100030cec01c80cec0b2a04f200030cec01c70ced0b2904f200030ced01c70ced0b2904f100030ced01c70cef0b2a04f100030cef01c60cef0b2a04f100030cef01c60cef0b2904f000030cef01c60cf00b2904f000030cf001c60cf00b2a04f000030cf001c50cf10b2a04f000030cf101c5⟩

theorem packedK5J3W4814_checked : checkPackedProductPage 6098 5 3 packedK5J3W4814 = true := by
  decide +kernel

private theorem packedK5J3W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4814_checked hwLo hwHi

def packedK5J3W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xcc80b28050300030cc801da0cc90b29050400030cc901d90cc90b29050300030cc901d90cca0b28050200030cca01d90ccb0b29050200030ccb01d80ccb0b29050200030ccb01d80ccb0b29050200030ccb01d80ccc0b2704ff00030ccc01d80ccc0b29050000030ccc01d70ccd0b29050000030ccd01d70cce0b29050000030cce01d70ccf0b29050000030ccf01d60ccf0b29050000030ccf01d60ccf0b29050000030ccf01d60cd00b29050000030cd001d50cd00b29050000030cd001d50cd10b29050000030cd101d50cd20b2904ff00030cd201d50cd30b2a04ff00030cd301d40cd40b2904fe00030cd401d40cd40b2904fe00030cd401d40cd40b2a04ff00030cd401d30cd40b2904fe00030cd401d30cd50b2904fd00030cd501d30cd70b2804fc00030cd701d30cd70b2904fc00030cd701d20cd70b2904fc00030cd701d20cd80b2904fc00030cd801d20cd80b2a04fc00030cd801d10cd90b2a04fc00030cd901d10cd90b2904fb00030cd901d10cda0b2804fa00030cda01d10cda0b2904fb00030cda01d00cdb0b2904fb00030cdb01d00cdc0b2904f900030cdc01d00cdc0b2a04fa00030cdc01cf⟩

theorem packedK5J3W4850_checked : checkPackedProductPage 6098 5 3 packedK5J3W4850 = true := by
  decide +kernel

private theorem packedK5J3W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4850_checked hwLo hwHi

def packedK5J3W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xcb30b29050e00030cb301e40cb30b29050e00030cb301e40cb40b2a050e00030cb401e30cb60b28050b00030cb601e30cb60b28050b00030cb601e30cb60b28050b00030cb601e30cb60b29050c00030cb601e20cb70b29050c00030cb701e20cb80b28050b00030cb801e20cb80b2a050c00030cb801e10cb90b2a050c00030cb901e10cb90b29050b00030cb901e10cba0b2a050c00030cba01e00cba0b2a050b00030cba01e00cbb0b29050a00030cbb01e00cbc0b28050900030cbc01e00cbd0b29050900030cbd01df0cbd0b29050900030cbd01df0cbd0b29050900030cbd01df0cbf0b29050800030cbf01de0cbf0b29050800030cbf01de0cc00b29050800030cc001de0cc00b29050800030cc001de0cc00b2a050800030cc001dd0cc10b29050800030cc101dd0cc10b29050700030cc101dd0cc20b2a050800030cc201dc0cc20b2a050700030cc201dc0cc30b29050600030cc301dc0cc40b29050600030cc401dc0cc40b2a050600030cc401db0cc50b2a050600030cc501db0cc50b29050500030cc501db0cc60b2a050500030cc601da0cc80b29050400030cc801da0cc80b29050400030cc801da⟩

theorem packedK5J3W4886_checked : checkPackedProductPage 6098 5 3 packedK5J3W4886 = true := by
  decide +kernel

private theorem packedK5J3W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4886_checked hwLo hwHi

def packedK5J3W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xcad0b2a051200030cad01e70cad0b2a051200030cad01e70cad0b2a051200030cad01e70cad0b29051100030cad01e70cae0b29051100030cae01e70caf0b2a051100030caf01e60caf0b2a051100030caf01e60cb00b29051000030cb001e60cb10b2a051000030cb101e50cb10b2a051000030cb101e50cb10b29050f00030cb101e50cb20b29050f00030cb201e50cb30b29050e00030cb301e4⟩

theorem packedK5J3W4922_checked : checkPackedProductPage 6098 5 3 packedK5J3W4922 = true := by
  decide +kernel

private theorem packedK5J3W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
  exact packed_product_page_covers_weight packedK5J3W4922_checked hwLo hwHi

theorem product_rows_k5_j3_covered6098 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 3 row = true := by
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
  ⟨4598, 36, 3, 0xd590b6c04e700030d5901910d5a0b6d04e800030d5a01900d5b0b6d04e800030d5b01900d5b0b6d04e700030d5b01900d5c0b6c04e600030d5c01900d5d0b6d04e700030d5d018f0d5d0b6d04e700030d5d018f0d5d0b6c04e600030d5d018f0d5e0b6d04e600030d5e018e0d5f0b6d04e600030d5f018e0d5f0b6c04e500030d5f018e0d600b6c04e500030d60018e0d600b6d04e500030d60018d0d610b6d04e500030d61018d0d610b6c04e400030d61018d0d620b6d04e400030d62018c0d630b6d04e400030d63018c0d630b6c04e200030d63018c0d640b6d04e300030d64018b0d650b6d04e200030d65018b0d660b6d04e200030d66018b0d660b6d04e200030d66018b0d660b6d04e200030d66018a0d670b6c04e000030d67018a0d670b6c04e000030d67018a0d680b6d04e100030d6801890d690b6d04e100030d6901890d690b6d04e100030d6901890d6a0b6c04df00030d6a01890d6b0b6d04e000030d6b01880d6b0b6d04df00030d6b01880d6d0b6c04de00030d6d01880d6d0b6d04df00030d6d01870d6d0b6d04de00030d6d01870d6d0b6d04de00030d6d01870d6e0b6c04dd00030d6e0187⟩

theorem packedK5J4W4598_checked : checkPackedProductPage 6098 5 4 packedK5J4W4598 = true := by
  decide +kernel

private theorem packedK5J4W4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4598_checked hwLo hwHi

def packedK5J4W4634 : PackedProductTerminalPage :=
  ⟨4634, 36, 3, 0xd450b6d04f300030d45019b0d450b6d04f200030d45019b0d460b6c04f100030d46019b0d460b6d04f200030d46019a0d470b6d04f100030d47019a0d470b6c04f000030d47019a0d480b6d04f100030d4801990d490b6d04f100030d4901990d4a0b6d04f000030d4a01990d4a0b6c04f000030d4a01990d4b0b6d04f000030d4b01980d4c0b6c04ee00030d4c01980d4c0b6c04ee00030d4c01980d4d0b6d04ef00030d4d01970d4d0b6d04ef00030d4d01970d4e0b6c04ee00030d4e01970d4e0b6d04ee00030d4e01960d4e0b6d04ee00030d4e01960d4f0b6d04ee00030d4f01960d500b6c04ed00030d5001960d500b6d04ed00030d5001950d510b6d04ec00030d5101950d530b6c04ea00030d5301950d540b6d04eb00030d5401940d540b6d04eb00030d5401940d540b6c04ea00030d5401940d550b6b04e900030d5501940d550b6d04ea00030d5501930d550b6d04ea00030d5501930d550b6c04e900030d5501930d560b6d04ea00030d5601920d560b6d04ea00030d5601920d570b6c04e900030d5701920d580b6c04e800030d5801920d590b6d04e900030d5901910d590b6d04e900030d590191⟩

theorem packedK5J4W4634_checked : checkPackedProductPage 6098 5 4 packedK5J4W4634 = true := by
  decide +kernel

private theorem packedK5J4W4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4634_checked hwLo hwHi

def packedK5J4W4670 : PackedProductTerminalPage :=
  ⟨4670, 36, 3, 0xd300b6c04fd00030d3001a60d300b6d04fd00030d3001a50d310b6d04fc00030d3101a50d310b6c04fc00030d3101a50d320b6d04fc00030d3201a40d330b6d04fb00030d3301a40d330b6c04fb00030d3301a40d340b6d04fb00030d3401a30d360b6c04f900030d3601a30d360b6c04f900030d3601a30d360b6c04f900030d3601a30d360b6d04fa00030d3601a20d370b6d04fa00030d3701a20d370b6c04f900030d3701a20d380b6d04f900030d3801a10d390b6d04f900030d3901a10d390b6c04f800030d3901a10d3a0b6c04f800030d3a01a10d3a0b6d04f800030d3a01a00d3b0b6d04f700030d3b01a00d3c0b6c04f700030d3c01a00d3d0b6d04f600030d3d019f0d3e0b6d04f600030d3e019f0d3e0b6d04f600030d3e019f0d3e0b6c04f500030d3e019f0d3e0b6d04f600030d3e019e0d400b6d04f500030d40019e0d400b6c04f400030d40019e0d410b6d04f500030d41019d0d410b6d04f500030d41019d0d410b6d04f400030d41019d0d420b6b04f200030d42019d0d420b6d04f300030d42019c0d430b6d04f300030d43019c0d430b6d04f300030d43019c0d440b6d04f400030d44019b⟩

theorem packedK5J4W4670_checked : checkPackedProductPage 6098 5 4 packedK5J4W4670 = true := by
  decide +kernel

private theorem packedK5J4W4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4670_checked hwLo hwHi

def packedK5J4W4706 : PackedProductTerminalPage :=
  ⟨4706, 36, 3, 0xd1b0b6c050700030d1b01b00d1c0b6c050700030d1c01b00d1c0b6d050700030d1c01af0d1d0b6d050600030d1d01af0d1d0b6d050600030d1d01af0d1e0b6d050600030d1e01ae0d1f0b6d050500030d1f01ae0d200b6c050500030d2001ae0d200b6c050500030d2001ae0d200b6d050500030d2001ad0d210b6d050500030d2101ad0d210b6c050300030d2101ad0d220b6d050400030d2201ac0d230b6d050400030d2301ac0d230b6d050300030d2301ac0d240b6c050200030d2401ac0d250b6d050300030d2501ab0d250b6d050200030d2501ab0d260b6d050200030d2601ab0d260b6d050200030d2601aa0d260b6d050100030d2601aa0d270b6d050100030d2701aa0d280b6c050100030d2801aa0d280b6d050100030d2801a90d290b6d050100030d2901a90d2a0b6c050000030d2a01a90d2b0b6d050000030d2b01a80d2b0b6d050000030d2b01a80d2b0b6c04fe00030d2b01a80d2c0b6c04fe00030d2c01a80d2c0b6d04ff00030d2c01a70d2d0b6d04ff00030d2d01a70d2e0b6c04fe00030d2e01a70d2e0b6d04fe00030d2e01a60d2f0b6d04fe00030d2f01a60d2f0b6d04fd00030d2f01a6⟩

theorem packedK5J4W4706_checked : checkPackedProductPage 6098 5 4 packedK5J4W4706 = true := by
  decide +kernel

private theorem packedK5J4W4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4706_checked hwLo hwHi

def packedK5J4W4742 : PackedProductTerminalPage :=
  ⟨4742, 36, 3, 0xd070b6d051200030d0701ba0d070b6d051100030d0701ba0d070b6d051100030d0701ba0d080b6c051000030d0801b90d090b6c051000030d0901b90d0a0b6c050f00030d0a01b90d0a0b6c050f00030d0a01b90d0a0b6d051000030d0a01b80d0b0b6d050f00030d0b01b80d0b0b6d050f00030d0b01b80d0c0b6d050f00030d0c01b70d0d0b6d050e00030d0d01b70d0d0b6d050e00030d0d01b70d0f0b6c050d00030d0f01b70d0f0b6d050e00030d0f01b60d0f0b6d050d00030d0f01b60d100b6d050d00030d1001b60d100b6e050e00030d1001b50d110b6c050d00030d1101b50d110b6c050c00030d1101b50d120b6c050c00030d1201b50d120b6d050c00030d1201b40d130b6d050b00030d1301b40d140b6d050b00030d1401b40d150b6d050b00030d1501b30d150b6d050b00030d1501b30d150b6c050900030d1501b30d160b6c050900030d1601b30d170b6d050a00030d1701b20d180b6c050800030d1801b20d180b6c050800030d1801b20d190b6d050900030d1901b10d190b6d050800030d1901b10d190b6d050800030d1901b10d1a0b6c050800030d1a01b00d1a0b6c050800030d1a01b0⟩

theorem packedK5J4W4742_checked : checkPackedProductPage 6098 5 4 packedK5J4W4742 = true := by
  decide +kernel

private theorem packedK5J4W4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4742_checked hwLo hwHi

def packedK5J4W4778 : PackedProductTerminalPage :=
  ⟨4778, 36, 3, 0xcf10b6d051c00030cf101c50cf20b6d051c00030cf201c40cf30b6d051c00030cf301c40cf40b6c051a00030cf401c40cf40b6c051a00030cf401c40cf60b6d051a00030cf601c30cf60b6c051900030cf601c30cf60b6c051900030cf601c30cf70b6d051a00030cf701c20cf70b6d051a00030cf701c20cf70b6d051900030cf701c20cf80b6c051800030cf801c20cf80b6d051900030cf801c10cf90b6d051900030cf901c10cf90b6d051800030cf901c10cfa0b6d051800030cfa01c00cfb0b6d051800030cfb01c00cfb0b6c051700030cfb01c00cfc0b6c051700030cfc01c00cfc0b6d051700030cfc01bf0cfd0b6d051600030cfd01bf0cfe0b6c051600030cfe01bf0cff0b6d051600030cff01be0cff0b6d051600030cff01be0d000b6c051500030d0001be0d000b6c051400030d0001be0d010b6d051500030d0101bd0d010b6d051500030d0101bd0d020b6c051400030d0201bd0d020b6d051400030d0201bc0d030b6d051400030d0301bc0d040b6d051300030d0401bc0d040b6e051300030d0401bb0d050b6d051300030d0501bb0d050b6d051200030d0501bb0d060b6c051100030d0601bb⟩

theorem packedK5J4W4778_checked : checkPackedProductPage 6098 5 4 packedK5J4W4778 = true := by
  decide +kernel

private theorem packedK5J4W4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4778_checked hwLo hwHi

def packedK5J4W4814 : PackedProductTerminalPage :=
  ⟨4814, 36, 3, 0xcde0b6c052500030cde01cf0cde0b6c052500030cde01cf0cde0b6c052500030cde01cf0cdf0b6d052600030cdf01ce0cdf0b6d052600030cdf01ce0ce00b6c052500030ce001ce0ce00b6d052500030ce001cd0ce00b6c052500030ce001cd0ce10b6c052400030ce101cd0ce20b6c052400030ce201cd0ce20b6d052400030ce201cc0ce30b6d052400030ce301cc0ce40b6d052300030ce401cc0ce40b6d052200030ce401cb0ce50b6d052200030ce501cb0ce50b6d052200030ce501cb0ce60b6c052200030ce601cb0ce60b6d052200030ce601ca0ce70b6d052100030ce701ca0ce80b6c052100030ce801ca0ce80b6c052100030ce801c90ce90b6c052100030ce901c90cea0b6c052000030cea01c90cea0b6d052000030cea01c80cea0b6d052000030cea01c80ceb0b6d051f00030ceb01c80cec0b6c051e00030cec01c80cec0b6d051f00030cec01c70ced0b6d051f00030ced01c70ced0b6d051e00030ced01c70cef0b6d051e00030cef01c60cef0b6d051e00030cef01c60cef0b6d051d00030cef01c60cf00b6d051d00030cf001c60cf00b6d051d00030cf001c50cf10b6d051d00030cf101c5⟩

theorem packedK5J4W4814_checked : checkPackedProductPage 6098 5 4 packedK5J4W4814 = true := by
  decide +kernel

private theorem packedK5J4W4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4814_checked hwLo hwHi

def packedK5J4W4850 : PackedProductTerminalPage :=
  ⟨4850, 36, 3, 0xcc80b6c053000030cc801da0cc90b6d053100030cc901d90cc90b6d053000030cc901d90cca0b6c052f00030cca01d90ccb0b6d052f00030ccb01d80ccb0b6d052f00030ccb01d80ccb0b6d052f00030ccb01d80ccc0b6a052c00030ccc01d80ccc0b6c052d00030ccc01d70ccd0b6c052d00030ccd01d70cce0b6c052d00030cce01d70ccf0b6d052d00030ccf01d60ccf0b6d052d00030ccf01d60ccf0b6c052d00030ccf01d60cd00b6d052d00030cd001d50cd00b6d052d00030cd001d50cd10b6c052d00030cd101d50cd20b6c052c00030cd201d50cd30b6d052c00030cd301d40cd40b6d052b00030cd401d40cd40b6d052b00030cd401d40cd40b6e052c00030cd401d30cd40b6d052b00030cd401d30cd50b6c052a00030cd501d30cd70b6c052900030cd701d30cd70b6d052900030cd701d20cd70b6d052900030cd701d20cd80b6c052900030cd801d20cd80b6d052900030cd801d10cd90b6d052900030cd901d10cd90b6d052800030cd901d10cda0b6c052700030cda01d10cda0b6d052800030cda01d00cdb0b6d052800030cdb01d00cdc0b6c052600030cdc01d00cdc0b6d052700030cdc01cf⟩

theorem packedK5J4W4850_checked : checkPackedProductPage 6098 5 4 packedK5J4W4850 = true := by
  decide +kernel

private theorem packedK5J4W4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4850_checked hwLo hwHi

def packedK5J4W4886 : PackedProductTerminalPage :=
  ⟨4886, 36, 3, 0xcb30b6c053b00030cb301e40cb30b6c053b00030cb301e40cb40b6d053b00030cb401e30cb60b6c053800030cb601e30cb60b6b053800030cb601e30cb60b6b053800030cb601e30cb60b6d053900030cb601e20cb70b6d053900030cb701e20cb80b6c053800030cb801e20cb80b6d053900030cb801e10cb90b6d053900030cb901e10cb90b6d053800030cb901e10cba0b6e053900030cba01e00cba0b6d053800030cba01e00cbb0b6d053700030cbb01e00cbc0b6c053600030cbc01e00cbd0b6d053600030cbd01df0cbd0b6d053600030cbd01df0cbd0b6c053600030cbd01df0cbf0b6d053500030cbf01de0cbf0b6d053500030cbf01de0cc00b6c053500030cc001de0cc00b6c053500030cc001de0cc00b6d053500030cc001dd0cc10b6d053500030cc101dd0cc10b6d053400030cc101dd0cc20b6d053500030cc201dc0cc20b6d053400030cc201dc0cc30b6d053300030cc301dc0cc40b6c053300030cc401dc0cc40b6d053300030cc401db0cc50b6d053300030cc501db0cc50b6d053200030cc501db0cc60b6d053200030cc601da0cc80b6d053100030cc801da0cc80b6d053100030cc801da⟩

theorem packedK5J4W4886_checked : checkPackedProductPage 6098 5 4 packedK5J4W4886 = true := by
  decide +kernel

private theorem packedK5J4W4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4886_checked hwLo hwHi

def packedK5J4W4922 : PackedProductTerminalPage :=
  ⟨4922, 13, 3, 0xcad0b6e053f00030cad01e70cad0b6d053f00030cad01e70cad0b6d053f00030cad01e70cad0b6d053e00030cad01e70cae0b6d053e00030cae01e70caf0b6d053e00030caf01e60caf0b6d053e00030caf01e60cb00b6d053d00030cb001e60cb10b6d053d00030cb101e50cb10b6d053d00030cb101e50cb10b6c053c00030cb101e50cb20b6c053c00030cb201e50cb30b6d053b00030cb301e4⟩

theorem packedK5J4W4922_checked : checkPackedProductPage 6098 5 4 packedK5J4W4922 = true := by
  decide +kernel

private theorem packedK5J4W4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
  exact packed_product_page_covers_weight packedK5J4W4922_checked hwLo hwHi

theorem product_rows_k5_j4_covered6098 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 6098 5 4 row = true := by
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

end OMA.Erdos1052Z11ProductTerminalRows6098
