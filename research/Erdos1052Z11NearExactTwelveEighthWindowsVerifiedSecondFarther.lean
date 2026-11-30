import Erdos1052Z11NearExactTwelveEighthWindowChecks
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther000
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther004
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther008
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther012
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther016
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther020
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther024
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther028
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther032
import Erdos1052Z11NearExactTwelveEighthWindowCertSecondFarther036

namespace OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks

open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (secondFartherWindowBlocks)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem secondFartherWindowsVerified : EighthWindowsVerified 57541523968855453 40509232342592651263 secondFartherWindowBlocks := by
  have hb : 57541523968855453 ∈ partners := by decide
  have hc : 40509232342592651263 ∈ closePrimes := by decide
  have hLen : secondFartherWindowBlocks.length = 148 := by decide +kernel
  have last : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 148) := by
    rw [← hLen, List.drop_length]
    exact eighth_windows_verified_empty 57541523968855453 40509232342592651263
  have at144 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 144) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 144) (count := 4)
      hb hc checked_windowCertSecondFarther036At144 last
  have at140 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 140) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 140) (count := 4)
      hb hc checked_windowCertSecondFarther036At140 at144
  have at139 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 139) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 139) (count := 1)
      hb hc checked_windowCertSecondFarther036At139 at140
  have at130 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 130) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 130) (count := 9)
      hb hc checked_windowCertSecondFarther032At130 at139
  have at126 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 126) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 126) (count := 4)
      hb hc checked_windowCertSecondFarther032At126 at130
  have at123 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 123) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 123) (count := 3)
      hb hc checked_windowCertSecondFarther032At123 at126
  have at114 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 114) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 114) (count := 9)
      hb hc checked_windowCertSecondFarther032At114 at123
  have at112 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 112) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 112) (count := 2)
      hb hc checked_windowCertSecondFarther028At112 at114
  have at108 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 108) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 108) (count := 4)
      hb hc checked_windowCertSecondFarther028At108 at112
  have at107 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 107) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 107) (count := 1)
      hb hc checked_windowCertSecondFarther028At107 at108
  have at106 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 106) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 106) (count := 1)
      hb hc checked_windowCertSecondFarther028At106 at107
  have at105 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 105) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 105) (count := 1)
      hb hc checked_windowCertSecondFarther024At105 at106
  have at101 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 101) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 101) (count := 4)
      hb hc checked_windowCertSecondFarther024At101 at105
  have at99 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 99) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 99) (count := 2)
      hb hc checked_windowCertSecondFarther024At99 at101
  have at97 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 97) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 97) (count := 2)
      hb hc checked_windowCertSecondFarther024At97 at99
  have at95 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 95) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 95) (count := 2)
      hb hc checked_windowCertSecondFarther020At95 at97
  have at93 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 93) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 93) (count := 2)
      hb hc checked_windowCertSecondFarther020At93 at95
  have at85 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 85) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 85) (count := 8)
      hb hc checked_windowCertSecondFarther020At85 at93
  have at75 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 75) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 75) (count := 10)
      hb hc checked_windowCertSecondFarther020At75 at85
  have at74 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 74) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 74) (count := 1)
      hb hc checked_windowCertSecondFarther016At74 at75
  have at73 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 73) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 73) (count := 1)
      hb hc checked_windowCertSecondFarther016At73 at74
  have at67 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 67) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 67) (count := 6)
      hb hc checked_windowCertSecondFarther016At67 at73
  have at61 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 61) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 61) (count := 6)
      hb hc checked_windowCertSecondFarther016At61 at67
  have at59 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 59) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 59) (count := 2)
      hb hc checked_windowCertSecondFarther012At59 at61
  have at58 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 58) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 58) (count := 1)
      hb hc checked_windowCertSecondFarther012At58 at59
  have at57 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 57) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 57) (count := 1)
      hb hc checked_windowCertSecondFarther012At57 at58
  have at54 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 54) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 54) (count := 3)
      hb hc checked_windowCertSecondFarther012At54 at57
  have at52 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 52) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 52) (count := 2)
      hb hc checked_windowCertSecondFarther008At52 at54
  have at50 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 50) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 50) (count := 2)
      hb hc checked_windowCertSecondFarther008At50 at52
  have at49 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 49) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 49) (count := 1)
      hb hc checked_windowCertSecondFarther008At49 at50
  have at48 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 48) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 48) (count := 1)
      hb hc checked_windowCertSecondFarther008At48 at49
  have at41 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 41) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 41) (count := 7)
      hb hc checked_windowCertSecondFarther004At41 at48
  have at30 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 30) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 30) (count := 11)
      hb hc checked_windowCertSecondFarther004At30 at41
  have at23 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 23) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 23) (count := 7)
      hb hc checked_windowCertSecondFarther004At23 at30
  have at17 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 17) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 17) (count := 6)
      hb hc checked_windowCertSecondFarther004At17 at23
  have at14 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 14) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 14) (count := 3)
      hb hc checked_windowCertSecondFarther000At14 at17
  have at11 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 11) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 11) (count := 3)
      hb hc checked_windowCertSecondFarther000At11 at14
  have at5 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 5) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 5) (count := 6)
      hb hc checked_windowCertSecondFarther000At5 at11
  have at0 : EighthWindowsVerified 57541523968855453 40509232342592651263 (secondFartherWindowBlocks.drop 0) :=
    eighth_windows_verified_prepend (blocks := secondFartherWindowBlocks) (start := 0) (count := 5)
      hb hc checked_windowCertSecondFarther000At0 at5
  simpa only [List.drop_zero] using at0

end OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks
