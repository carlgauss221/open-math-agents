import Erdos1052Z11NearExactTwelveEighthWindowChecks
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear000
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear004
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear008
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear012
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear016
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear020
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear024
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear028
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear032
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear036
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear040
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear044
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear048
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear052
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear056
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear060
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear064
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondNear068

namespace OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks

open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (secondNearWindowBlocks)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem secondNearWindowsVerified : EighthWindowsVerified 57541523968855453 25364273089539473407 secondNearWindowBlocks := by
  have hb : 57541523968855453 ∈ partners := by decide
  have hc : 25364273089539473407 ∈ closePrimes := by decide
  have hLen : secondNearWindowBlocks.length = 304 := by decide +kernel
  have last : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 304) := by
    rw [← hLen, List.drop_length]
    exact eighth_windows_verified_empty 57541523968855453 25364273089539473407
  have at290 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 290) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 290) (count := 14)
      hb hc checked_windowCertSecondNear068At290 last
  have at284 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 284) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 284) (count := 6)
      hb hc checked_windowCertSecondNear064At284 at290
  have at282 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 282) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 282) (count := 2)
      hb hc checked_windowCertSecondNear064At282 at284
  have at275 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 275) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 275) (count := 7)
      hb hc checked_windowCertSecondNear064At275 at282
  have at268 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 268) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 268) (count := 7)
      hb hc checked_windowCertSecondNear064At268 at275
  have at265 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 265) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 265) (count := 3)
      hb hc checked_windowCertSecondNear060At265 at268
  have at263 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 263) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 263) (count := 2)
      hb hc checked_windowCertSecondNear060At263 at265
  have at255 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 255) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 255) (count := 8)
      hb hc checked_windowCertSecondNear060At255 at263
  have at247 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 247) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 247) (count := 8)
      hb hc checked_windowCertSecondNear060At247 at255
  have at241 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 241) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 241) (count := 6)
      hb hc checked_windowCertSecondNear056At241 at247
  have at238 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 238) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 238) (count := 3)
      hb hc checked_windowCertSecondNear056At238 at241
  have at236 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 236) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 236) (count := 2)
      hb hc checked_windowCertSecondNear056At236 at238
  have at229 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 229) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 229) (count := 7)
      hb hc checked_windowCertSecondNear056At229 at236
  have at220 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 220) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 220) (count := 9)
      hb hc checked_windowCertSecondNear052At220 at229
  have at214 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 214) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 214) (count := 6)
      hb hc checked_windowCertSecondNear052At214 at220
  have at208 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 208) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 208) (count := 6)
      hb hc checked_windowCertSecondNear052At208 at214
  have at205 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 205) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 205) (count := 3)
      hb hc checked_windowCertSecondNear052At205 at208
  have at199 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 199) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 199) (count := 6)
      hb hc checked_windowCertSecondNear048At199 at205
  have at196 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 196) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 196) (count := 3)
      hb hc checked_windowCertSecondNear048At196 at199
  have at191 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 191) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 191) (count := 5)
      hb hc checked_windowCertSecondNear048At191 at196
  have at188 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 188) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 188) (count := 3)
      hb hc checked_windowCertSecondNear048At188 at191
  have at186 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 186) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 186) (count := 2)
      hb hc checked_windowCertSecondNear044At186 at188
  have at181 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 181) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 181) (count := 5)
      hb hc checked_windowCertSecondNear044At181 at186
  have at178 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 178) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 178) (count := 3)
      hb hc checked_windowCertSecondNear044At178 at181
  have at176 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 176) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 176) (count := 2)
      hb hc checked_windowCertSecondNear044At176 at178
  have at174 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 174) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 174) (count := 2)
      hb hc checked_windowCertSecondNear040At174 at176
  have at168 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 168) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 168) (count := 6)
      hb hc checked_windowCertSecondNear040At168 at174
  have at165 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 165) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 165) (count := 3)
      hb hc checked_windowCertSecondNear040At165 at168
  have at162 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 162) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 162) (count := 3)
      hb hc checked_windowCertSecondNear040At162 at165
  have at155 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 155) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 155) (count := 7)
      hb hc checked_windowCertSecondNear036At155 at162
  have at153 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 153) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 153) (count := 2)
      hb hc checked_windowCertSecondNear036At153 at155
  have at151 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 151) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 151) (count := 2)
      hb hc checked_windowCertSecondNear036At151 at153
  have at147 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 147) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 147) (count := 4)
      hb hc checked_windowCertSecondNear036At147 at151
  have at137 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 137) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 137) (count := 10)
      hb hc checked_windowCertSecondNear032At137 at147
  have at127 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 127) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 127) (count := 10)
      hb hc checked_windowCertSecondNear032At127 at137
  have at124 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 124) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 124) (count := 3)
      hb hc checked_windowCertSecondNear032At124 at127
  have at122 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 122) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 122) (count := 2)
      hb hc checked_windowCertSecondNear032At122 at124
  have at115 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 115) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 115) (count := 7)
      hb hc checked_windowCertSecondNear028At115 at122
  have at108 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 108) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 108) (count := 7)
      hb hc checked_windowCertSecondNear028At108 at115
  have at105 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 105) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 105) (count := 3)
      hb hc checked_windowCertSecondNear028At105 at108
  have at100 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 100) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 100) (count := 5)
      hb hc checked_windowCertSecondNear028At100 at105
  have at96 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 96) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 96) (count := 4)
      hb hc checked_windowCertSecondNear024At96 at100
  have at94 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 94) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 94) (count := 2)
      hb hc checked_windowCertSecondNear024At94 at96
  have at89 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 89) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 89) (count := 5)
      hb hc checked_windowCertSecondNear024At89 at94
  have at86 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 86) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 86) (count := 3)
      hb hc checked_windowCertSecondNear024At86 at89
  have at83 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 83) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 83) (count := 3)
      hb hc checked_windowCertSecondNear020At83 at86
  have at78 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 78) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 78) (count := 5)
      hb hc checked_windowCertSecondNear020At78 at83
  have at76 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 76) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 76) (count := 2)
      hb hc checked_windowCertSecondNear020At76 at78
  have at73 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 73) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 73) (count := 3)
      hb hc checked_windowCertSecondNear020At73 at76
  have at71 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 71) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 71) (count := 2)
      hb hc checked_windowCertSecondNear016At71 at73
  have at70 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 70) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 70) (count := 1)
      hb hc checked_windowCertSecondNear016At70 at71
  have at66 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 66) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 66) (count := 4)
      hb hc checked_windowCertSecondNear016At66 at70
  have at63 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 63) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 63) (count := 3)
      hb hc checked_windowCertSecondNear016At63 at66
  have at58 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 58) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 58) (count := 5)
      hb hc checked_windowCertSecondNear012At58 at63
  have at55 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 55) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 55) (count := 3)
      hb hc checked_windowCertSecondNear012At55 at58
  have at51 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 51) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 51) (count := 4)
      hb hc checked_windowCertSecondNear012At51 at55
  have at44 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 44) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 44) (count := 7)
      hb hc checked_windowCertSecondNear012At44 at51
  have at41 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 41) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 41) (count := 3)
      hb hc checked_windowCertSecondNear008At41 at44
  have at36 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 36) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 36) (count := 5)
      hb hc checked_windowCertSecondNear008At36 at41
  have at34 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 34) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 34) (count := 2)
      hb hc checked_windowCertSecondNear008At34 at36
  have at30 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 30) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 30) (count := 4)
      hb hc checked_windowCertSecondNear008At30 at34
  have at29 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 29) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 29) (count := 1)
      hb hc checked_windowCertSecondNear004At29 at30
  have at28 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 28) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 28) (count := 1)
      hb hc checked_windowCertSecondNear004At28 at29
  have at21 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 21) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 21) (count := 7)
      hb hc checked_windowCertSecondNear004At21 at28
  have at15 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 15) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 15) (count := 6)
      hb hc checked_windowCertSecondNear004At15 at21
  have at11 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 11) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 11) (count := 4)
      hb hc checked_windowCertSecondNear000At11 at15
  have at9 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 9) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 9) (count := 2)
      hb hc checked_windowCertSecondNear000At9 at11
  have at4 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 4) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 4) (count := 5)
      hb hc checked_windowCertSecondNear000At4 at9
  have at0 : EighthWindowsVerified 57541523968855453 25364273089539473407 (secondNearWindowBlocks.drop 0) :=
    eighth_windows_verified_prepend (blocks := secondNearWindowBlocks) (start := 0) (count := 4)
      hb hc checked_windowCertSecondNear000At0 at4
  simpa only [List.drop_zero] using at0

end OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks
