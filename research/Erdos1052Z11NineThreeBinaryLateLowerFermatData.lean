import Erdos1052Z11NineThreeBinaryLateLowerFermatPart00
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart01
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart02
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart03
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart04
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart05
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart06
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart07
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart08
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart09
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart10
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart11
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart12
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart13
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart14
import Erdos1052Z11NineThreeBinaryLateLowerFermatPart15

namespace OMA.Erdos1052Z11NineThreeBinaryLateLowerFermatRows

open OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
  (earlyFermatRowCheck early_fermat_checked_append)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def lowerRowsLevel1Group0 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart00 ++ lateLowerFermatRowsPart01

private theorem lowerRowsLevel1Group0_checked : lowerRowsLevel1Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart00) (right := lateLowerFermatRowsPart01)
    lateLowerFermatRowsPart00_checked lateLowerFermatRowsPart01_checked

private def lowerRowsLevel1Group1 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart02 ++ lateLowerFermatRowsPart03

private theorem lowerRowsLevel1Group1_checked : lowerRowsLevel1Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart02) (right := lateLowerFermatRowsPart03)
    lateLowerFermatRowsPart02_checked lateLowerFermatRowsPart03_checked

private def lowerRowsLevel1Group2 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart04 ++ lateLowerFermatRowsPart05

private theorem lowerRowsLevel1Group2_checked : lowerRowsLevel1Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart04) (right := lateLowerFermatRowsPart05)
    lateLowerFermatRowsPart04_checked lateLowerFermatRowsPart05_checked

private def lowerRowsLevel1Group3 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart06 ++ lateLowerFermatRowsPart07

private theorem lowerRowsLevel1Group3_checked : lowerRowsLevel1Group3.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart06) (right := lateLowerFermatRowsPart07)
    lateLowerFermatRowsPart06_checked lateLowerFermatRowsPart07_checked

private def lowerRowsLevel1Group4 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart08 ++ lateLowerFermatRowsPart09

private theorem lowerRowsLevel1Group4_checked : lowerRowsLevel1Group4.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart08) (right := lateLowerFermatRowsPart09)
    lateLowerFermatRowsPart08_checked lateLowerFermatRowsPart09_checked

private def lowerRowsLevel1Group5 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart10 ++ lateLowerFermatRowsPart11

private theorem lowerRowsLevel1Group5_checked : lowerRowsLevel1Group5.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart10) (right := lateLowerFermatRowsPart11)
    lateLowerFermatRowsPart10_checked lateLowerFermatRowsPart11_checked

private def lowerRowsLevel1Group6 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart12 ++ lateLowerFermatRowsPart13

private theorem lowerRowsLevel1Group6_checked : lowerRowsLevel1Group6.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart12) (right := lateLowerFermatRowsPart13)
    lateLowerFermatRowsPart12_checked lateLowerFermatRowsPart13_checked

private def lowerRowsLevel1Group7 : List (ℕ × Bool × ℕ) := lateLowerFermatRowsPart14 ++ lateLowerFermatRowsPart15

private theorem lowerRowsLevel1Group7_checked : lowerRowsLevel1Group7.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateLowerFermatRowsPart14) (right := lateLowerFermatRowsPart15)
    lateLowerFermatRowsPart14_checked lateLowerFermatRowsPart15_checked

private def lowerRowsLevel2Group0 : List (ℕ × Bool × ℕ) := lowerRowsLevel1Group0 ++ lowerRowsLevel1Group1

private theorem lowerRowsLevel2Group0_checked : lowerRowsLevel2Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lowerRowsLevel1Group0) (right := lowerRowsLevel1Group1)
    lowerRowsLevel1Group0_checked lowerRowsLevel1Group1_checked

private def lowerRowsLevel2Group1 : List (ℕ × Bool × ℕ) := lowerRowsLevel1Group2 ++ lowerRowsLevel1Group3

private theorem lowerRowsLevel2Group1_checked : lowerRowsLevel2Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lowerRowsLevel1Group2) (right := lowerRowsLevel1Group3)
    lowerRowsLevel1Group2_checked lowerRowsLevel1Group3_checked

private def lowerRowsLevel2Group2 : List (ℕ × Bool × ℕ) := lowerRowsLevel1Group4 ++ lowerRowsLevel1Group5

private theorem lowerRowsLevel2Group2_checked : lowerRowsLevel2Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lowerRowsLevel1Group4) (right := lowerRowsLevel1Group5)
    lowerRowsLevel1Group4_checked lowerRowsLevel1Group5_checked

private def lowerRowsLevel2Group3 : List (ℕ × Bool × ℕ) := lowerRowsLevel1Group6 ++ lowerRowsLevel1Group7

private theorem lowerRowsLevel2Group3_checked : lowerRowsLevel2Group3.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lowerRowsLevel1Group6) (right := lowerRowsLevel1Group7)
    lowerRowsLevel1Group6_checked lowerRowsLevel1Group7_checked

private def lowerRowsLevel3Group0 : List (ℕ × Bool × ℕ) := lowerRowsLevel2Group0 ++ lowerRowsLevel2Group1

private theorem lowerRowsLevel3Group0_checked : lowerRowsLevel3Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lowerRowsLevel2Group0) (right := lowerRowsLevel2Group1)
    lowerRowsLevel2Group0_checked lowerRowsLevel2Group1_checked

private def lowerRowsLevel3Group1 : List (ℕ × Bool × ℕ) := lowerRowsLevel2Group2 ++ lowerRowsLevel2Group3

private theorem lowerRowsLevel3Group1_checked : lowerRowsLevel3Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lowerRowsLevel2Group2) (right := lowerRowsLevel2Group3)
    lowerRowsLevel2Group2_checked lowerRowsLevel2Group3_checked

private def lowerRowsLevel4Group0 : List (ℕ × Bool × ℕ) := lowerRowsLevel3Group0 ++ lowerRowsLevel3Group1

private theorem lowerRowsLevel4Group0_checked : lowerRowsLevel4Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lowerRowsLevel3Group0) (right := lowerRowsLevel3Group1)
    lowerRowsLevel3Group0_checked lowerRowsLevel3Group1_checked

/-- The 31 signed Fermat rows below the next half-index cutoff. -/
def lateLowerFermatRows : List (ℕ × Bool × ℕ) := lowerRowsLevel4Group0

theorem late_lower_signed_rows_checked :
    lateLowerFermatRows.all earlyFermatRowCheck = true :=
  lowerRowsLevel4Group0_checked

#print axioms late_lower_signed_rows_checked

end OMA.Erdos1052Z11NineThreeBinaryLateLowerFermatRows
