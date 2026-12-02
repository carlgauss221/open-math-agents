import Erdos1052Z11NearElevenSmallDivisorDataPart00
import Erdos1052Z11NearElevenSmallDivisorDataPart01
import Erdos1052Z11NearElevenSmallDivisorDataPart02
import Erdos1052Z11NearElevenSmallDivisorDataPart03
import Erdos1052Z11NearElevenSmallDivisorDataPart04
import Erdos1052Z11NearElevenSmallDivisorDataPart05
import Erdos1052Z11NearElevenSmallDivisorDataPart06
import Erdos1052Z11NearElevenSmallDivisorDataPart07
import Erdos1052Z11NearElevenSmallDivisorDataPart08
import Erdos1052Z11NearElevenSmallDivisorDataPart09
import Erdos1052Z11NearElevenSmallDivisorDataPart10
import Erdos1052Z11NearElevenSmallDivisorDataPart11
import Erdos1052Z11NearElevenSmallDivisorDataPart12
import Erdos1052Z11NearElevenSmallDivisorDataPart13
import Erdos1052Z11NearElevenSmallDivisorDataPart14
import Erdos1052Z11NearElevenSmallDivisorDataPart15
import Erdos1052Z11NearElevenSmallDivisorDataPart16

namespace OMA.Erdos1052Z11NearElevenSmallDivisorData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def nearElevenSmallDivisorRowsLeftLeftLeft : DivisorBlock 191 21247 1024 :=
  divisorRowsPart00.append divisorRowsPart01 (by decide) (by decide)

private def nearElevenSmallDivisorRowsLeftLeftRight : DivisorBlock 21247 47497 1024 :=
  divisorRowsPart02.append divisorRowsPart03 (by decide) (by decide)

private def nearElevenSmallDivisorRowsLeftLeft : DivisorBlock 191 47497 2048 :=
  nearElevenSmallDivisorRowsLeftLeftLeft.append nearElevenSmallDivisorRowsLeftLeftRight (by decide) (by decide)

private def nearElevenSmallDivisorRowsLeftRightLeft : DivisorBlock 47497 76679 1024 :=
  divisorRowsPart04.append divisorRowsPart05 (by decide) (by decide)

private def nearElevenSmallDivisorRowsLeftRightRight : DivisorBlock 76679 107273 1024 :=
  divisorRowsPart06.append divisorRowsPart07 (by decide) (by decide)

private def nearElevenSmallDivisorRowsLeftRight : DivisorBlock 47497 107273 2048 :=
  nearElevenSmallDivisorRowsLeftRightLeft.append nearElevenSmallDivisorRowsLeftRightRight (by decide) (by decide)

private def nearElevenSmallDivisorRowsLeft : DivisorBlock 191 107273 4096 :=
  nearElevenSmallDivisorRowsLeftLeft.append nearElevenSmallDivisorRowsLeftRight (by decide) (by decide)

private def nearElevenSmallDivisorRowsRightLeftLeft : DivisorBlock 107273 138977 1024 :=
  divisorRowsPart08.append divisorRowsPart09 (by decide) (by decide)

private def nearElevenSmallDivisorRowsRightLeftRight : DivisorBlock 138977 173561 1024 :=
  divisorRowsPart10.append divisorRowsPart11 (by decide) (by decide)

private def nearElevenSmallDivisorRowsRightLeft : DivisorBlock 107273 173561 2048 :=
  nearElevenSmallDivisorRowsRightLeftLeft.append nearElevenSmallDivisorRowsRightLeftRight (by decide) (by decide)

private def nearElevenSmallDivisorRowsRightRightLeft : DivisorBlock 173561 206953 1024 :=
  divisorRowsPart12.append divisorRowsPart13 (by decide) (by decide)

private def nearElevenSmallDivisorRowsRightRightRightRight : DivisorBlock 224863 245818 639 :=
  divisorRowsPart15.append divisorRowsPart16 (by decide) (by decide)

private def nearElevenSmallDivisorRowsRightRightRight : DivisorBlock 206953 245818 1151 :=
  divisorRowsPart14.append nearElevenSmallDivisorRowsRightRightRightRight (by decide) (by decide)

private def nearElevenSmallDivisorRowsRightRight : DivisorBlock 173561 245818 2175 :=
  nearElevenSmallDivisorRowsRightRightLeft.append nearElevenSmallDivisorRowsRightRightRight (by decide) (by decide)

private def nearElevenSmallDivisorRowsRight : DivisorBlock 107273 245818 4223 :=
  nearElevenSmallDivisorRowsRightLeft.append nearElevenSmallDivisorRowsRightRight (by decide) (by decide)

def nearElevenSmallDivisorRows : DivisorBlock 191 245818 8319 :=
  nearElevenSmallDivisorRowsLeft.append nearElevenSmallDivisorRowsRight (by decide) (by decide)

#print axioms nearElevenSmallDivisorRows

end OMA.Erdos1052Z11NearElevenSmallDivisorData
