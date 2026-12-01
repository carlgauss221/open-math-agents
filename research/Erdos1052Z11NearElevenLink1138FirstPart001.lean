import Erdos1052Z11NearElevenLink1138DestinationData

namespace OMA.Erdos1052Z11NearElevenLink1138

set_option maxRecDepth 18000
set_option maxHeartbeats 20000000

open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkParts)

def firstElevenPart001 : NearLinkParts := (.branch 2078764168447
    (.leaf [109751736061, 165030587263, 259844777863, 259845521287,
    285311670611, 301817304437, 316783334527, 414998788171,
    1207269096671, 1815336459893, 1965081755647])
    (.leaf [2078764168447, 2858292556493, 2858300734157, 3138428376721,
    3319990348807, 3484616679797, 4564986669881, 13279960063381,
    19968701058823, 21615899312117, 22866405852917]))

theorem firstElevenPart001_checked : firstElevenPart001.check (nearElevenCheckOddPart firstElevenCoefficients) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearElevenLink1138
