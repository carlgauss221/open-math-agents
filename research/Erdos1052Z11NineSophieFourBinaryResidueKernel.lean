import Erdos1052Z11NineSophieSecondWeightResidueKernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieFourBinaryResidues

open private scanWindow row_of_scan_window gap_of_scan_row
  from Erdos1052Z11NineSophieSecondWeightResidueKernel

set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

private def scanModulus : ℕ := 0xaf1f5dc18ca097d0b368320f41ce1e4a33bad2a6c554bbc2df3d499bf32e1f46392d33c0c0cbaf528532d999e6f2b8457ecd2877165f1af0bb3c78bc976c4832fc23888cbe81dcf5f6a8ed0eedfa9d938f58a330692db3212b2493549e2b1347a9851c50b21f462faeebb62c76ea1a531
private def scanMargin : ℕ := 0x14cffe4e7708c06ad15125575e6d1e26e6fff2de584df4f62dcc27869d60579b650998019adb7f46cf012017290b18f25153fdc1babf67255c6b85b6a2c1aaa71216d8396a48bdca759463e80000000000000000000000000000000000000000000000000000000000000000

private theorem scan_modulus_eq : scanModulus = (11 : ℕ) ^ 260 := by decide +kernel
private theorem scan_margin_eq : scanMargin = (10 : ℕ) ^ 259 := by decide +kernel

def sophieFourLowCoinWindow (start length : ℕ) : Bool :=
  scanWindow scanModulus scanMargin start length

def sophieFourLowCoinBatch (batch : ℕ) : Bool :=
  (List.range (min 12 (101 - 12 * batch))).all fun i =>
    sophieFourLowCoinWindow (1329 + 512 * (12 * batch + i)) 512

theorem sophie_four_low_coin_gap_of_window {start length i : ℕ}
    (hWindow : sophieFourLowCoinWindow start length = true) (hi : i < length) (sign : Bool) :
    let M : ℕ := 11 ^ 260
    let r := (((2 : ℕ) ^ (start + i) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
    10 ^ 259 < r ∧ r + 10 ^ 259 < M := by
  have hRow := row_of_scan_window (modulus := scanModulus) (margin := scanMargin) hWindow hi
  have hGap := gap_of_scan_row hRow sign
  rw [scan_modulus_eq, scan_margin_eq] at hGap
  exact hGap

#print axioms sophie_four_low_coin_gap_of_window

end OMA.Erdos1052Z11NineSophieFourBinaryResidues
