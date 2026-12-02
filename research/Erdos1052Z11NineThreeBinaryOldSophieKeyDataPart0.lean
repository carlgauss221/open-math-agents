import Erdos1052Z11NineThreeBinaryOldSophieKeyCover
import Erdos1052Z11NineTwoBinarySophieCoverPart00
import Erdos1052Z11NineTwoBinarySophieCoverPart01
import Erdos1052Z11NineTwoBinarySophieCoverPart02
import Erdos1052Z11NineTwoBinarySophieCoverPart03
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys

set_option Elab.async false
set_option maxRecDepth 18000

open OMA.Erdos1052Z11NearBinarySmallDivisorData

namespace Part00

open private direct sophie direct_matches coverThrough6 from Erdos1052Z11NineTwoBinarySophieCoverPart00

def keyBlock : SophieKeyBlock 2503 8693 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart00) (sophie := sophie)
    direct_matches coverThrough6

end Part00

namespace Part01

open private direct sophie direct_matches coverThrough7 from Erdos1052Z11NineTwoBinarySophieCoverPart01

def keyBlock : SophieKeyBlock 8693 16141 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart01) (sophie := sophie)
    direct_matches coverThrough7

end Part01

namespace Part02

open private direct sophie direct_matches coverThrough7 from Erdos1052Z11NineTwoBinarySophieCoverPart02

def keyBlock : SophieKeyBlock 16141 23909 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart02) (sophie := sophie)
    direct_matches coverThrough7

end Part02

namespace Part03

open private direct sophie direct_matches coverThrough8 from Erdos1052Z11NineTwoBinarySophieCoverPart03

def keyBlock : SophieKeyBlock 23909 32159 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart03) (sophie := sophie)
    direct_matches coverThrough8

end Part03

def oldKeysGroup0 : SophieKeyBlock 2503 32159 :=
  (((Part00.keyBlock).append Part01.keyBlock).append Part02.keyBlock).append Part03.keyBlock

#print axioms oldKeysGroup0

end OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys
