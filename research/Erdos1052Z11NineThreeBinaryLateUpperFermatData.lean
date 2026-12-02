import Erdos1052Z11NineThreeBinaryLateUpperFermatPart00
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart01
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart02
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart03
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart04
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart05
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart07
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart08
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart12
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart13
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart14
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart15
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart16
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart17
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart19
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart20
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart21
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart22
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart23
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart24
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart26
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart27
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart28
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart29
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart30
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart31
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart32
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart34
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart35
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart36
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart37
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart38
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart39
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart40
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart41
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart43
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart44
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart45
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart48
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart49
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart50
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart51
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart52
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart53
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart54
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart55
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart56
import Erdos1052Z11NineThreeBinaryLateUpperFermatPart57

namespace OMA.Erdos1052Z11NineThreeBinaryLateUpperFermatRows

open OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
  (earlyFermatRowCheck early_fermat_checked_append)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

private def upperRowsLevel1Group0 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart00 ++ lateUpperFermatRowsPart01

private theorem upperRowsLevel1Group0_checked : upperRowsLevel1Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart00) (right := lateUpperFermatRowsPart01)
    lateUpperFermatRowsPart00_checked lateUpperFermatRowsPart01_checked

private def upperRowsLevel1Group1 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart02 ++ lateUpperFermatRowsPart03

private theorem upperRowsLevel1Group1_checked : upperRowsLevel1Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart02) (right := lateUpperFermatRowsPart03)
    lateUpperFermatRowsPart02_checked lateUpperFermatRowsPart03_checked

private def upperRowsLevel1Group2 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart04 ++ lateUpperFermatRowsPart05

private theorem upperRowsLevel1Group2_checked : upperRowsLevel1Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart04) (right := lateUpperFermatRowsPart05)
    lateUpperFermatRowsPart04_checked lateUpperFermatRowsPart05_checked

private def upperRowsLevel1Group3 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart07 ++ lateUpperFermatRowsPart08

private theorem upperRowsLevel1Group3_checked : upperRowsLevel1Group3.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart07) (right := lateUpperFermatRowsPart08)
    lateUpperFermatRowsPart07_checked lateUpperFermatRowsPart08_checked

private def upperRowsLevel1Group4 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart12 ++ lateUpperFermatRowsPart13

private theorem upperRowsLevel1Group4_checked : upperRowsLevel1Group4.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart12) (right := lateUpperFermatRowsPart13)
    lateUpperFermatRowsPart12_checked lateUpperFermatRowsPart13_checked

private def upperRowsLevel1Group5 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart14 ++ lateUpperFermatRowsPart15

private theorem upperRowsLevel1Group5_checked : upperRowsLevel1Group5.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart14) (right := lateUpperFermatRowsPart15)
    lateUpperFermatRowsPart14_checked lateUpperFermatRowsPart15_checked

private def upperRowsLevel1Group6 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart16 ++ lateUpperFermatRowsPart17

private theorem upperRowsLevel1Group6_checked : upperRowsLevel1Group6.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart16) (right := lateUpperFermatRowsPart17)
    lateUpperFermatRowsPart16_checked lateUpperFermatRowsPart17_checked

private def upperRowsLevel1Group7 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart19 ++ lateUpperFermatRowsPart20

private theorem upperRowsLevel1Group7_checked : upperRowsLevel1Group7.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart19) (right := lateUpperFermatRowsPart20)
    lateUpperFermatRowsPart19_checked lateUpperFermatRowsPart20_checked

private def upperRowsLevel1Group8 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart21 ++ lateUpperFermatRowsPart22

private theorem upperRowsLevel1Group8_checked : upperRowsLevel1Group8.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart21) (right := lateUpperFermatRowsPart22)
    lateUpperFermatRowsPart21_checked lateUpperFermatRowsPart22_checked

private def upperRowsLevel1Group9 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart23 ++ lateUpperFermatRowsPart24

private theorem upperRowsLevel1Group9_checked : upperRowsLevel1Group9.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart23) (right := lateUpperFermatRowsPart24)
    lateUpperFermatRowsPart23_checked lateUpperFermatRowsPart24_checked

private def upperRowsLevel1Group10 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart26 ++ lateUpperFermatRowsPart27

private theorem upperRowsLevel1Group10_checked : upperRowsLevel1Group10.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart26) (right := lateUpperFermatRowsPart27)
    lateUpperFermatRowsPart26_checked lateUpperFermatRowsPart27_checked

private def upperRowsLevel1Group11 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart28 ++ lateUpperFermatRowsPart29

private theorem upperRowsLevel1Group11_checked : upperRowsLevel1Group11.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart28) (right := lateUpperFermatRowsPart29)
    lateUpperFermatRowsPart28_checked lateUpperFermatRowsPart29_checked

private def upperRowsLevel1Group12 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart30 ++ lateUpperFermatRowsPart31

private theorem upperRowsLevel1Group12_checked : upperRowsLevel1Group12.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart30) (right := lateUpperFermatRowsPart31)
    lateUpperFermatRowsPart30_checked lateUpperFermatRowsPart31_checked

private def upperRowsLevel1Group13 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart32 ++ lateUpperFermatRowsPart34

private theorem upperRowsLevel1Group13_checked : upperRowsLevel1Group13.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart32) (right := lateUpperFermatRowsPart34)
    lateUpperFermatRowsPart32_checked lateUpperFermatRowsPart34_checked

private def upperRowsLevel1Group14 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart35 ++ lateUpperFermatRowsPart36

private theorem upperRowsLevel1Group14_checked : upperRowsLevel1Group14.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart35) (right := lateUpperFermatRowsPart36)
    lateUpperFermatRowsPart35_checked lateUpperFermatRowsPart36_checked

private def upperRowsLevel1Group15 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart37 ++ lateUpperFermatRowsPart38

private theorem upperRowsLevel1Group15_checked : upperRowsLevel1Group15.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart37) (right := lateUpperFermatRowsPart38)
    lateUpperFermatRowsPart37_checked lateUpperFermatRowsPart38_checked

private def upperRowsLevel1Group16 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart39 ++ lateUpperFermatRowsPart40

private theorem upperRowsLevel1Group16_checked : upperRowsLevel1Group16.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart39) (right := lateUpperFermatRowsPart40)
    lateUpperFermatRowsPart39_checked lateUpperFermatRowsPart40_checked

private def upperRowsLevel1Group17 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart41 ++ lateUpperFermatRowsPart43

private theorem upperRowsLevel1Group17_checked : upperRowsLevel1Group17.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart41) (right := lateUpperFermatRowsPart43)
    lateUpperFermatRowsPart41_checked lateUpperFermatRowsPart43_checked

private def upperRowsLevel1Group18 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart44 ++ lateUpperFermatRowsPart45

private theorem upperRowsLevel1Group18_checked : upperRowsLevel1Group18.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart44) (right := lateUpperFermatRowsPart45)
    lateUpperFermatRowsPart44_checked lateUpperFermatRowsPart45_checked

private def upperRowsLevel1Group19 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart48 ++ lateUpperFermatRowsPart49

private theorem upperRowsLevel1Group19_checked : upperRowsLevel1Group19.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart48) (right := lateUpperFermatRowsPart49)
    lateUpperFermatRowsPart48_checked lateUpperFermatRowsPart49_checked

private def upperRowsLevel1Group20 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart50 ++ lateUpperFermatRowsPart51

private theorem upperRowsLevel1Group20_checked : upperRowsLevel1Group20.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart50) (right := lateUpperFermatRowsPart51)
    lateUpperFermatRowsPart50_checked lateUpperFermatRowsPart51_checked

private def upperRowsLevel1Group21 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart52 ++ lateUpperFermatRowsPart53

private theorem upperRowsLevel1Group21_checked : upperRowsLevel1Group21.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart52) (right := lateUpperFermatRowsPart53)
    lateUpperFermatRowsPart52_checked lateUpperFermatRowsPart53_checked

private def upperRowsLevel1Group22 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart54 ++ lateUpperFermatRowsPart55

private theorem upperRowsLevel1Group22_checked : upperRowsLevel1Group22.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart54) (right := lateUpperFermatRowsPart55)
    lateUpperFermatRowsPart54_checked lateUpperFermatRowsPart55_checked

private def upperRowsLevel1Group23 : List (ℕ × Bool × ℕ) := lateUpperFermatRowsPart56 ++ lateUpperFermatRowsPart57

private theorem upperRowsLevel1Group23_checked : upperRowsLevel1Group23.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := lateUpperFermatRowsPart56) (right := lateUpperFermatRowsPart57)
    lateUpperFermatRowsPart56_checked lateUpperFermatRowsPart57_checked

private def upperRowsLevel2Group0 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group0 ++ upperRowsLevel1Group1

private theorem upperRowsLevel2Group0_checked : upperRowsLevel2Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group0) (right := upperRowsLevel1Group1)
    upperRowsLevel1Group0_checked upperRowsLevel1Group1_checked

private def upperRowsLevel2Group1 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group2 ++ upperRowsLevel1Group3

private theorem upperRowsLevel2Group1_checked : upperRowsLevel2Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group2) (right := upperRowsLevel1Group3)
    upperRowsLevel1Group2_checked upperRowsLevel1Group3_checked

private def upperRowsLevel2Group2 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group4 ++ upperRowsLevel1Group5

private theorem upperRowsLevel2Group2_checked : upperRowsLevel2Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group4) (right := upperRowsLevel1Group5)
    upperRowsLevel1Group4_checked upperRowsLevel1Group5_checked

private def upperRowsLevel2Group3 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group6 ++ upperRowsLevel1Group7

private theorem upperRowsLevel2Group3_checked : upperRowsLevel2Group3.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group6) (right := upperRowsLevel1Group7)
    upperRowsLevel1Group6_checked upperRowsLevel1Group7_checked

private def upperRowsLevel2Group4 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group8 ++ upperRowsLevel1Group9

private theorem upperRowsLevel2Group4_checked : upperRowsLevel2Group4.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group8) (right := upperRowsLevel1Group9)
    upperRowsLevel1Group8_checked upperRowsLevel1Group9_checked

private def upperRowsLevel2Group5 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group10 ++ upperRowsLevel1Group11

private theorem upperRowsLevel2Group5_checked : upperRowsLevel2Group5.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group10) (right := upperRowsLevel1Group11)
    upperRowsLevel1Group10_checked upperRowsLevel1Group11_checked

private def upperRowsLevel2Group6 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group12 ++ upperRowsLevel1Group13

private theorem upperRowsLevel2Group6_checked : upperRowsLevel2Group6.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group12) (right := upperRowsLevel1Group13)
    upperRowsLevel1Group12_checked upperRowsLevel1Group13_checked

private def upperRowsLevel2Group7 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group14 ++ upperRowsLevel1Group15

private theorem upperRowsLevel2Group7_checked : upperRowsLevel2Group7.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group14) (right := upperRowsLevel1Group15)
    upperRowsLevel1Group14_checked upperRowsLevel1Group15_checked

private def upperRowsLevel2Group8 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group16 ++ upperRowsLevel1Group17

private theorem upperRowsLevel2Group8_checked : upperRowsLevel2Group8.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group16) (right := upperRowsLevel1Group17)
    upperRowsLevel1Group16_checked upperRowsLevel1Group17_checked

private def upperRowsLevel2Group9 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group18 ++ upperRowsLevel1Group19

private theorem upperRowsLevel2Group9_checked : upperRowsLevel2Group9.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group18) (right := upperRowsLevel1Group19)
    upperRowsLevel1Group18_checked upperRowsLevel1Group19_checked

private def upperRowsLevel2Group10 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group20 ++ upperRowsLevel1Group21

private theorem upperRowsLevel2Group10_checked : upperRowsLevel2Group10.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group20) (right := upperRowsLevel1Group21)
    upperRowsLevel1Group20_checked upperRowsLevel1Group21_checked

private def upperRowsLevel2Group11 : List (ℕ × Bool × ℕ) := upperRowsLevel1Group22 ++ upperRowsLevel1Group23

private theorem upperRowsLevel2Group11_checked : upperRowsLevel2Group11.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel1Group22) (right := upperRowsLevel1Group23)
    upperRowsLevel1Group22_checked upperRowsLevel1Group23_checked

private def upperRowsLevel3Group0 : List (ℕ × Bool × ℕ) := upperRowsLevel2Group0 ++ upperRowsLevel2Group1

private theorem upperRowsLevel3Group0_checked : upperRowsLevel3Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel2Group0) (right := upperRowsLevel2Group1)
    upperRowsLevel2Group0_checked upperRowsLevel2Group1_checked

private def upperRowsLevel3Group1 : List (ℕ × Bool × ℕ) := upperRowsLevel2Group2 ++ upperRowsLevel2Group3

private theorem upperRowsLevel3Group1_checked : upperRowsLevel3Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel2Group2) (right := upperRowsLevel2Group3)
    upperRowsLevel2Group2_checked upperRowsLevel2Group3_checked

private def upperRowsLevel3Group2 : List (ℕ × Bool × ℕ) := upperRowsLevel2Group4 ++ upperRowsLevel2Group5

private theorem upperRowsLevel3Group2_checked : upperRowsLevel3Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel2Group4) (right := upperRowsLevel2Group5)
    upperRowsLevel2Group4_checked upperRowsLevel2Group5_checked

private def upperRowsLevel3Group3 : List (ℕ × Bool × ℕ) := upperRowsLevel2Group6 ++ upperRowsLevel2Group7

private theorem upperRowsLevel3Group3_checked : upperRowsLevel3Group3.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel2Group6) (right := upperRowsLevel2Group7)
    upperRowsLevel2Group6_checked upperRowsLevel2Group7_checked

private def upperRowsLevel3Group4 : List (ℕ × Bool × ℕ) := upperRowsLevel2Group8 ++ upperRowsLevel2Group9

private theorem upperRowsLevel3Group4_checked : upperRowsLevel3Group4.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel2Group8) (right := upperRowsLevel2Group9)
    upperRowsLevel2Group8_checked upperRowsLevel2Group9_checked

private def upperRowsLevel3Group5 : List (ℕ × Bool × ℕ) := upperRowsLevel2Group10 ++ upperRowsLevel2Group11

private theorem upperRowsLevel3Group5_checked : upperRowsLevel3Group5.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel2Group10) (right := upperRowsLevel2Group11)
    upperRowsLevel2Group10_checked upperRowsLevel2Group11_checked

private def upperRowsLevel4Group0 : List (ℕ × Bool × ℕ) := upperRowsLevel3Group0 ++ upperRowsLevel3Group1

private theorem upperRowsLevel4Group0_checked : upperRowsLevel4Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel3Group0) (right := upperRowsLevel3Group1)
    upperRowsLevel3Group0_checked upperRowsLevel3Group1_checked

private def upperRowsLevel4Group1 : List (ℕ × Bool × ℕ) := upperRowsLevel3Group2 ++ upperRowsLevel3Group3

private theorem upperRowsLevel4Group1_checked : upperRowsLevel4Group1.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel3Group2) (right := upperRowsLevel3Group3)
    upperRowsLevel3Group2_checked upperRowsLevel3Group3_checked

private def upperRowsLevel4Group2 : List (ℕ × Bool × ℕ) := upperRowsLevel3Group4 ++ upperRowsLevel3Group5

private theorem upperRowsLevel4Group2_checked : upperRowsLevel4Group2.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel3Group4) (right := upperRowsLevel3Group5)
    upperRowsLevel3Group4_checked upperRowsLevel3Group5_checked

private def upperRowsLevel5Group0 : List (ℕ × Bool × ℕ) := upperRowsLevel4Group0 ++ upperRowsLevel4Group1

private theorem upperRowsLevel5Group0_checked : upperRowsLevel5Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel4Group0) (right := upperRowsLevel4Group1)
    upperRowsLevel4Group0_checked upperRowsLevel4Group1_checked

private def upperRowsLevel6Group0 : List (ℕ × Bool × ℕ) := upperRowsLevel5Group0 ++ upperRowsLevel4Group2

private theorem upperRowsLevel6Group0_checked : upperRowsLevel6Group0.all earlyFermatRowCheck = true :=
  early_fermat_checked_append (left := upperRowsLevel5Group0) (right := upperRowsLevel4Group2)
    upperRowsLevel5Group0_checked upperRowsLevel4Group2_checked

/-- The signed Fermat rows for the final binary half-index catalog. -/
def lateUpperFermatRows : List (ℕ × Bool × ℕ) := upperRowsLevel6Group0

theorem late_upper_signed_rows_checked :
    lateUpperFermatRows.all earlyFermatRowCheck = true :=
  upperRowsLevel6Group0_checked

#print axioms late_upper_signed_rows_checked

end OMA.Erdos1052Z11NineThreeBinaryLateUpperFermatRows
