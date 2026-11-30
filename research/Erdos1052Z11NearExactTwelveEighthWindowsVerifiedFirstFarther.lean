import Erdos1052Z11NearExactTwelveEighthWindowChecks
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther000
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther004
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther008
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther012
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther016
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther020
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther024
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther028
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther032
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther036
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther040
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther044
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther048
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther052
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther056
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther060
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther064
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther068
import Erdos1052Z11NearExactTwelveEighthWindowCertFirstFarther072

namespace OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks

open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (firstFartherWindowBlocks)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem firstFartherWindowsVerified : EighthWindowsVerified 57541523965341613 40509232342592651263 firstFartherWindowBlocks := by
  have hb : 57541523965341613 ∈ partners := by decide
  have hc : 40509232342592651263 ∈ closePrimes := by decide
  have hLen : firstFartherWindowBlocks.length = 222 := by decide +kernel
  have last : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 222) := by
    rw [← hLen, List.drop_length]
    exact eighth_windows_verified_empty 57541523965341613 40509232342592651263
  have at216 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 216) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 216) (count := 6)
      hb hc checked_windowCertFirstFarther072At216 last
  have at212 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 212) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 212) (count := 4)
      hb hc checked_windowCertFirstFarther072At212 at216
  have at211 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 211) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 211) (count := 1)
      hb hc checked_windowCertFirstFarther072At211 at212
  have at206 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 206) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 206) (count := 5)
      hb hc checked_windowCertFirstFarther068At206 at211
  have at202 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 202) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 202) (count := 4)
      hb hc checked_windowCertFirstFarther068At202 at206
  have at201 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 201) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 201) (count := 1)
      hb hc checked_windowCertFirstFarther068At201 at202
  have at197 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 197) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 197) (count := 4)
      hb hc checked_windowCertFirstFarther068At197 at201
  have at196 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 196) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 196) (count := 1)
      hb hc checked_windowCertFirstFarther064At196 at197
  have at195 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 195) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 195) (count := 1)
      hb hc checked_windowCertFirstFarther064At195 at196
  have at194 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 194) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 194) (count := 1)
      hb hc checked_windowCertFirstFarther064At194 at195
  have at193 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 193) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 193) (count := 1)
      hb hc checked_windowCertFirstFarther064At193 at194
  have at185 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 185) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 185) (count := 8)
      hb hc checked_windowCertFirstFarther060At185 at193
  have at180 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 180) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 180) (count := 5)
      hb hc checked_windowCertFirstFarther060At180 at185
  have at175 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 175) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 175) (count := 5)
      hb hc checked_windowCertFirstFarther060At175 at180
  have at173 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 173) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 173) (count := 2)
      hb hc checked_windowCertFirstFarther060At173 at175
  have at170 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 170) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 170) (count := 3)
      hb hc checked_windowCertFirstFarther056At170 at173
  have at166 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 166) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 166) (count := 4)
      hb hc checked_windowCertFirstFarther056At166 at170
  have at163 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 163) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 163) (count := 3)
      hb hc checked_windowCertFirstFarther056At163 at166
  have at162 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 162) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 162) (count := 1)
      hb hc checked_windowCertFirstFarther056At162 at163
  have at154 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 154) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 154) (count := 8)
      hb hc checked_windowCertFirstFarther052At154 at162
  have at151 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 151) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 151) (count := 3)
      hb hc checked_windowCertFirstFarther052At151 at154
  have at150 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 150) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 150) (count := 1)
      hb hc checked_windowCertFirstFarther052At150 at151
  have at146 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 146) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 146) (count := 4)
      hb hc checked_windowCertFirstFarther052At146 at150
  have at145 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 145) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 145) (count := 1)
      hb hc checked_windowCertFirstFarther048At145 at146
  have at144 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 144) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 144) (count := 1)
      hb hc checked_windowCertFirstFarther048At144 at145
  have at143 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 143) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 143) (count := 1)
      hb hc checked_windowCertFirstFarther048At143 at144
  have at142 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 142) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 142) (count := 1)
      hb hc checked_windowCertFirstFarther048At142 at143
  have at137 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 137) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 137) (count := 5)
      hb hc checked_windowCertFirstFarther044At137 at142
  have at136 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 136) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 136) (count := 1)
      hb hc checked_windowCertFirstFarther044At136 at137
  have at134 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 134) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 134) (count := 2)
      hb hc checked_windowCertFirstFarther044At134 at136
  have at133 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 133) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 133) (count := 1)
      hb hc checked_windowCertFirstFarther044At133 at134
  have at132 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 132) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 132) (count := 1)
      hb hc checked_windowCertFirstFarther040At132 at133
  have at131 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 131) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 131) (count := 1)
      hb hc checked_windowCertFirstFarther040At131 at132
  have at129 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 129) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 129) (count := 2)
      hb hc checked_windowCertFirstFarther040At129 at131
  have at123 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 123) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 123) (count := 6)
      hb hc checked_windowCertFirstFarther040At123 at129
  have at120 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 120) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 120) (count := 3)
      hb hc checked_windowCertFirstFarther036At120 at123
  have at113 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 113) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 113) (count := 7)
      hb hc checked_windowCertFirstFarther036At113 at120
  have at107 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 107) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 107) (count := 6)
      hb hc checked_windowCertFirstFarther036At107 at113
  have at96 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 96) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 96) (count := 11)
      hb hc checked_windowCertFirstFarther036At96 at107
  have at94 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 94) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 94) (count := 2)
      hb hc checked_windowCertFirstFarther032At94 at96
  have at93 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 93) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 93) (count := 1)
      hb hc checked_windowCertFirstFarther032At93 at94
  have at92 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 92) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 92) (count := 1)
      hb hc checked_windowCertFirstFarther032At92 at93
  have at87 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 87) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 87) (count := 5)
      hb hc checked_windowCertFirstFarther032At87 at92
  have at85 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 85) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 85) (count := 2)
      hb hc checked_windowCertFirstFarther028At85 at87
  have at80 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 80) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 80) (count := 5)
      hb hc checked_windowCertFirstFarther028At80 at85
  have at78 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 78) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 78) (count := 2)
      hb hc checked_windowCertFirstFarther028At78 at80
  have at77 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 77) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 77) (count := 1)
      hb hc checked_windowCertFirstFarther028At77 at78
  have at76 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 76) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 76) (count := 1)
      hb hc checked_windowCertFirstFarther024At76 at77
  have at75 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 75) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 75) (count := 1)
      hb hc checked_windowCertFirstFarther024At75 at76
  have at74 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 74) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 74) (count := 1)
      hb hc checked_windowCertFirstFarther024At74 at75
  have at70 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 70) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 70) (count := 4)
      hb hc checked_windowCertFirstFarther024At70 at74
  have at69 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 69) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 69) (count := 1)
      hb hc checked_windowCertFirstFarther020At69 at70
  have at67 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 67) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 67) (count := 2)
      hb hc checked_windowCertFirstFarther020At67 at69
  have at66 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 66) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 66) (count := 1)
      hb hc checked_windowCertFirstFarther020At66 at67
  have at65 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 65) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 65) (count := 1)
      hb hc checked_windowCertFirstFarther020At65 at66
  have at64 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 64) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 64) (count := 1)
      hb hc checked_windowCertFirstFarther016At64 at65
  have at63 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 63) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 63) (count := 1)
      hb hc checked_windowCertFirstFarther016At63 at64
  have at61 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 61) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 61) (count := 2)
      hb hc checked_windowCertFirstFarther016At61 at63
  have at60 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 60) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 60) (count := 1)
      hb hc checked_windowCertFirstFarther016At60 at61
  have at59 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 59) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 59) (count := 1)
      hb hc checked_windowCertFirstFarther012At59 at60
  have at58 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 58) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 58) (count := 1)
      hb hc checked_windowCertFirstFarther012At58 at59
  have at56 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 56) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 56) (count := 2)
      hb hc checked_windowCertFirstFarther012At56 at58
  have at50 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 50) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 50) (count := 6)
      hb hc checked_windowCertFirstFarther012At50 at56
  have at40 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 40) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 40) (count := 10)
      hb hc checked_windowCertFirstFarther008At40 at50
  have at35 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 35) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 35) (count := 5)
      hb hc checked_windowCertFirstFarther008At35 at40
  have at32 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 32) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 32) (count := 3)
      hb hc checked_windowCertFirstFarther008At32 at35
  have at26 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 26) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 26) (count := 6)
      hb hc checked_windowCertFirstFarther008At26 at32
  have at24 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 24) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 24) (count := 2)
      hb hc checked_windowCertFirstFarther004At24 at26
  have at19 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 19) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 19) (count := 5)
      hb hc checked_windowCertFirstFarther004At19 at24
  have at17 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 17) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 17) (count := 2)
      hb hc checked_windowCertFirstFarther004At17 at19
  have at15 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 15) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 15) (count := 2)
      hb hc checked_windowCertFirstFarther004At15 at17
  have at13 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 13) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 13) (count := 2)
      hb hc checked_windowCertFirstFarther000At13 at15
  have at7 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 7) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 7) (count := 6)
      hb hc checked_windowCertFirstFarther000At7 at13
  have at4 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 4) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 4) (count := 3)
      hb hc checked_windowCertFirstFarther000At4 at7
  have at0 : EighthWindowsVerified 57541523965341613 40509232342592651263 (firstFartherWindowBlocks.drop 0) :=
    eighth_windows_verified_prepend (blocks := firstFartherWindowBlocks) (start := 0) (count := 4)
      hb hc checked_windowCertFirstFarther000At0 at4
  simpa only [List.drop_zero] using at0

end OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks
