import Erdos1052Z11NearElevenLink1138DestinationData

namespace OMA.Erdos1052Z11NearElevenLink1138

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkParts)

def secondElevenPart000 : NearLinkParts := (.branch 2147483647
    (.leaf [1, 11, 121, 1331,
    14641, 161051, 1771561, 19487171,
    214358881, 907039141, 2147477503])
    (.leaf [2147483647, 2357947691, 2618044087, 3429742051,
    9977430551, 16240345087, 23622252533, 23622320117,
    25937424601, 27437936767, 28798484957]))

theorem secondElevenPart000_checked : secondElevenPart000.check (nearElevenCheckOddPart secondElevenCoefficients) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearElevenLink1138
