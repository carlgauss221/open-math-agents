import Erdos1052Z11NineThreeBinaryOldSophieKeyCover
import Erdos1052Z11NineTwoBinarySophieCoverPart04
import Erdos1052Z11NineTwoBinarySophieCoverPart05
import Erdos1052Z11NineTwoBinarySophieCoverPart06
import Erdos1052Z11NineTwoBinarySophieCoverPart07
import Erdos1052Z11NineTwoBinarySophieCoverPart08
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys

set_option Elab.async false
set_option maxRecDepth 18000

open OMA.Erdos1052Z11NearBinarySmallDivisorData

namespace Part04

open private direct sophie direct_matches coverThrough8 from Erdos1052Z11NineTwoBinarySophieCoverPart04

def keyBlock : SophieKeyBlock 32159 40927 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart04) (sophie := sophie)
    direct_matches coverThrough8

end Part04

namespace Part05

open private direct sophie direct_matches coverThrough8 from Erdos1052Z11NineTwoBinarySophieCoverPart05

def keyBlock : SophieKeyBlock 40927 49411 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart05) (sophie := sophie)
    direct_matches coverThrough8

end Part05

namespace Part06

open private direct sophie direct_matches coverThrough8 from Erdos1052Z11NineTwoBinarySophieCoverPart06

def keyBlock : SophieKeyBlock 49411 58367 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart06) (sophie := sophie)
    direct_matches coverThrough8

end Part06

namespace Part07

open private direct sophie direct_matches coverThrough8 from Erdos1052Z11NineTwoBinarySophieCoverPart07

def keyBlock : SophieKeyBlock 58367 66919 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart07) (sophie := sophie)
    direct_matches coverThrough8

end Part07

namespace Part08

open private direct sophie direct_matches coverThrough8 from Erdos1052Z11NineTwoBinarySophieCoverPart08

def keyBlock : SophieKeyBlock 66919 75679 :=
  SophieKeyBlock.ofCover (rows := divisorRowsPart08) (sophie := sophie)
    direct_matches coverThrough8

end Part08

def oldKeysGroup1 : SophieKeyBlock 32159 75679 :=
  ((((Part04.keyBlock).append Part05.keyBlock).append Part06.keyBlock).append Part07.keyBlock).append Part08.keyBlock

#print axioms oldKeysGroup1

end OMA.Erdos1052Z11NineThreeBinaryOldSophieKeys
