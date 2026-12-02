import Erdos1052Z11NineThreeBinaryOldSophieKeyCover
import Erdos1052Z11NineTwoBinarySophieCoverPart09
import Erdos1052Z11NineTwoBinarySophieCoverPart10
import Erdos1052Z11NineTwoBinarySophieCoverPart11
import Erdos1052Z11NineTwoBinarySophieCoverPart12
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys

set_option Elab.async false
set_option maxRecDepth 18000

open OMA.Erdos1052Z11NearBinarySmallDivisorData

namespace Part09

open private direct sophie direct_matches coverThrough9 from Erdos1052Z11NineTwoBinarySophieCoverPart09

def keyBlock : SophieKeyBlock 75679 85361 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart09) (sophie := sophie)
    direct_matches coverThrough9

end Part09

namespace Part10

open private direct sophie direct_matches coverThrough9 from Erdos1052Z11NineTwoBinarySophieCoverPart10

def keyBlock : SophieKeyBlock 85361 95101 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart10) (sophie := sophie)
    direct_matches coverThrough9

end Part10

namespace Part11

open private direct sophie direct_matches coverThrough9 from Erdos1052Z11NineTwoBinarySophieCoverPart11

def keyBlock : SophieKeyBlock 95101 104701 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart11) (sophie := sophie)
    direct_matches coverThrough9

end Part11

namespace Part12

open private direct sophie direct_matches coverThrough2 from Erdos1052Z11NineTwoBinarySophieCoverPart12

def keyBlock : SophieKeyBlock 104701 106836 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart12) (sophie := sophie)
    direct_matches coverThrough2

end Part12

def oldKeysGroup2 : SophieKeyBlock 75679 106836 :=
  (((Part09.keyBlock).append Part10.keyBlock).append Part11.keyBlock).append Part12.keyBlock

#print axioms oldKeysGroup2

end OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys
