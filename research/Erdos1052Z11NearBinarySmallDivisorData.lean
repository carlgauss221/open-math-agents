import Erdos1052Z11NearBinarySmallDivisorDataPart00
import Erdos1052Z11NearBinarySmallDivisorDataPart01
import Erdos1052Z11NearBinarySmallDivisorDataPart02
import Erdos1052Z11NearBinarySmallDivisorDataPart03
import Erdos1052Z11NearBinarySmallDivisorDataPart04
import Erdos1052Z11NearBinarySmallDivisorDataPart05
import Erdos1052Z11NearBinarySmallDivisorDataPart06
import Erdos1052Z11NearBinarySmallDivisorDataPart07
import Erdos1052Z11NearBinarySmallDivisorDataPart08
import Erdos1052Z11NearBinarySmallDivisorDataPart09
import Erdos1052Z11NearBinarySmallDivisorDataPart10
import Erdos1052Z11NearBinarySmallDivisorDataPart11
import Erdos1052Z11NearBinarySmallDivisorDataPart12

namespace OMA.Erdos1052Z11NearBinarySmallDivisorData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorCheck (binarySmallDivisorRowCheck)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def nearBinarySmallDivisorRowsLeftLeftRight : DivisorBlock 8693 23909 1024 binarySmallDivisorRowCheck :=
  divisorRowsPart01.append divisorRowsPart02 (by decide) (by decide)

private def nearBinarySmallDivisorRowsLeftLeft : DivisorBlock 2503 23909 1536 binarySmallDivisorRowCheck :=
  divisorRowsPart00.append nearBinarySmallDivisorRowsLeftLeftRight (by decide) (by decide)

private def nearBinarySmallDivisorRowsLeftRightRight : DivisorBlock 32159 49411 1024 binarySmallDivisorRowCheck :=
  divisorRowsPart04.append divisorRowsPart05 (by decide) (by decide)

private def nearBinarySmallDivisorRowsLeftRight : DivisorBlock 23909 49411 1536 binarySmallDivisorRowCheck :=
  divisorRowsPart03.append nearBinarySmallDivisorRowsLeftRightRight (by decide) (by decide)

private def nearBinarySmallDivisorRowsLeft : DivisorBlock 2503 49411 3072 binarySmallDivisorRowCheck :=
  nearBinarySmallDivisorRowsLeftLeft.append nearBinarySmallDivisorRowsLeftRight (by decide) (by decide)

private def nearBinarySmallDivisorRowsRightLeftRight : DivisorBlock 58367 75679 1024 binarySmallDivisorRowCheck :=
  divisorRowsPart07.append divisorRowsPart08 (by decide) (by decide)

private def nearBinarySmallDivisorRowsRightLeft : DivisorBlock 49411 75679 1536 binarySmallDivisorRowCheck :=
  divisorRowsPart06.append nearBinarySmallDivisorRowsRightLeftRight (by decide) (by decide)

private def nearBinarySmallDivisorRowsRightRightLeft : DivisorBlock 75679 95101 1024 binarySmallDivisorRowCheck :=
  divisorRowsPart09.append divisorRowsPart10 (by decide) (by decide)

private def nearBinarySmallDivisorRowsRightRightRight : DivisorBlock 95101 106836 618 binarySmallDivisorRowCheck :=
  divisorRowsPart11.append divisorRowsPart12 (by decide) (by decide)

private def nearBinarySmallDivisorRowsRightRight : DivisorBlock 75679 106836 1642 binarySmallDivisorRowCheck :=
  nearBinarySmallDivisorRowsRightRightLeft.append nearBinarySmallDivisorRowsRightRightRight (by decide) (by decide)

private def nearBinarySmallDivisorRowsRight : DivisorBlock 49411 106836 3178 binarySmallDivisorRowCheck :=
  nearBinarySmallDivisorRowsRightLeft.append nearBinarySmallDivisorRowsRightRight (by decide) (by decide)

def nearBinarySmallDivisorRows : DivisorBlock 2503 106836 6250 binarySmallDivisorRowCheck :=
  nearBinarySmallDivisorRowsLeft.append nearBinarySmallDivisorRowsRight (by decide) (by decide)

#print axioms nearBinarySmallDivisorRows

end OMA.Erdos1052Z11NearBinarySmallDivisorData
