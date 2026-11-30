import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0000
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0001
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0002
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0003
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0004
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0005
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0006
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0007
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0008
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0009
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0010
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0011
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0012
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0013
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0014
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0015
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0016
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0017
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0018
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0019
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0020
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0021
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0022
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0023
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0024
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0025
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0026
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0027
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0028
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0029
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0030
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0031
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0032
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0033
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0034
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0035
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0036
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0037
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0038
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0039
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0040
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherCheck0041
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadCover

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem all_append_checked {α : Type} {xs ys : List α} {test : α → Bool}
    (hX : xs.all test = true) (hY : ys.all test = true) : (xs ++ ys).all test = true := by
  simp only [List.all_append, hX, hY, Bool.and_self]

theorem secondFartherHeadsP0OK :
    secondFartherHeadsP0.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP0
  exact all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (secondFartherHeadBlock0OK) secondFartherHeadBlock1OK) secondFartherHeadBlock2OK) secondFartherHeadBlock3OK) secondFartherHeadBlock4OK) secondFartherHeadBlock5OK) secondFartherHeadBlock6OK) secondFartherHeadBlock7OK) secondFartherHeadBlock8OK) secondFartherHeadBlock9OK) secondFartherHeadBlock10OK) secondFartherHeadBlock11OK) secondFartherHeadBlock12OK) secondFartherHeadBlock13OK) secondFartherHeadBlock14OK) secondFartherHeadBlock15OK) secondFartherHeadBlock16OK) secondFartherHeadBlock17OK) secondFartherHeadBlock18OK) secondFartherHeadBlock19OK) secondFartherHeadBlock20OK) secondFartherHeadBlock21OK) secondFartherHeadBlock22OK) secondFartherHeadBlock23OK) secondFartherHeadBlock24OK) secondFartherHeadBlock25OK) secondFartherHeadBlock26OK) secondFartherHeadBlock27OK) secondFartherHeadBlock28OK) secondFartherHeadBlock29OK) secondFartherHeadBlock30OK) secondFartherHeadBlock31OK

theorem secondFartherHeadsP1OK :
    secondFartherHeadsP1.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP1
  exact all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (secondFartherHeadBlock32OK) secondFartherHeadBlock33OK) secondFartherHeadBlock34OK) secondFartherHeadBlock35OK) secondFartherHeadBlock36OK) secondFartherHeadBlock37OK) secondFartherHeadBlock38OK) secondFartherHeadBlock39OK) secondFartherHeadBlock40OK) secondFartherHeadBlock41OK) secondFartherHeadBlock42OK) secondFartherHeadBlock43OK) secondFartherHeadBlock44OK) secondFartherHeadBlock45OK) secondFartherHeadBlock46OK) secondFartherHeadBlock47OK) secondFartherHeadBlock48OK) secondFartherHeadBlock49OK) secondFartherHeadBlock50OK) secondFartherHeadBlock51OK) secondFartherHeadBlock52OK) secondFartherHeadBlock53OK) secondFartherHeadBlock54OK) secondFartherHeadBlock55OK) secondFartherHeadBlock56OK) secondFartherHeadBlock57OK) secondFartherHeadBlock58OK) secondFartherHeadBlock59OK) secondFartherHeadBlock60OK) secondFartherHeadBlock61OK) secondFartherHeadBlock62OK) secondFartherHeadBlock63OK) secondFartherHeadBlock64OK) secondFartherHeadBlock65OK) secondFartherHeadBlock66OK) secondFartherHeadBlock67OK) secondFartherHeadBlock68OK

theorem secondFartherHeadsP2OK :
    secondFartherHeadsP2.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP2
  exact all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (secondFartherHeadBlock69OK) secondFartherHeadBlock70OK) secondFartherHeadBlock71OK) secondFartherHeadBlock72OK) secondFartherHeadBlock73OK) secondFartherHeadBlock74OK) secondFartherHeadBlock75OK) secondFartherHeadBlock76OK) secondFartherHeadBlock77OK) secondFartherHeadBlock78OK) secondFartherHeadBlock79OK) secondFartherHeadBlock80OK) secondFartherHeadBlock81OK) secondFartherHeadBlock82OK) secondFartherHeadBlock83OK) secondFartherHeadBlock84OK) secondFartherHeadBlock85OK) secondFartherHeadBlock86OK) secondFartherHeadBlock87OK) secondFartherHeadBlock88OK) secondFartherHeadBlock89OK) secondFartherHeadBlock90OK) secondFartherHeadBlock91OK) secondFartherHeadBlock92OK) secondFartherHeadBlock93OK) secondFartherHeadBlock94OK) secondFartherHeadBlock95OK) secondFartherHeadBlock96OK) secondFartherHeadBlock97OK) secondFartherHeadBlock98OK) secondFartherHeadBlock99OK

theorem secondFartherHeadsP3OK :
    secondFartherHeadsP3.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP3
  exact all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (secondFartherHeadBlock100OK) secondFartherHeadBlock101OK) secondFartherHeadBlock102OK) secondFartherHeadBlock103OK) secondFartherHeadBlock104OK) secondFartherHeadBlock105OK) secondFartherHeadBlock106OK) secondFartherHeadBlock107OK) secondFartherHeadBlock108OK) secondFartherHeadBlock109OK) secondFartherHeadBlock110OK) secondFartherHeadBlock111OK) secondFartherHeadBlock112OK) secondFartherHeadBlock113OK

theorem secondFartherHeadsP4OK :
    secondFartherHeadsP4.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP4
  exact all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked (secondFartherHeadBlock114OK) secondFartherHeadBlock115OK) secondFartherHeadBlock116OK) secondFartherHeadBlock117OK) secondFartherHeadBlock118OK) secondFartherHeadBlock119OK) secondFartherHeadBlock120OK

theorem secondFartherHeadsP5OK :
    secondFartherHeadsP5.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP5
  exact secondFartherHeadBlock121OK

theorem secondFartherHeadsP6OK :
    secondFartherHeadsP6.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP6
  exact secondFartherHeadBlock122OK

theorem secondFartherHeadsP7OK :
    secondFartherHeadsP7.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  unfold secondFartherHeadsP7
  exact secondFartherHeadBlock123OK

theorem secondFarther_critical_profile_check :
    criticalProfileCheck 57541523968855453 40509232342592651263 = true := by
  unfold criticalProfileCheck
  apply List.all_eq_true.mpr
  intro row hRow
  unfold criticalHeads at hRow
  obtain ⟨p, hp, hIn⟩ := List.mem_flatMap.mp hRow
  rw [secondFartherFirstChoices] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [secondFartherHeadsP0Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP0OK row hIn
  · rw [secondFartherHeadsP1Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP1OK row hIn
  · rw [secondFartherHeadsP2Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP2OK row hIn
  · rw [secondFartherHeadsP3Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP3OK row hIn
  · rw [secondFartherHeadsP4Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP4OK row hIn
  · rw [secondFartherHeadsP5Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP5OK row hIn
  · rw [secondFartherHeadsP6Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP6OK row hIn
  · rw [secondFartherHeadsP7Eq] at hIn
    exact List.all_eq_true.mp secondFartherHeadsP7OK row hIn
  · rw [secondFartherEmptyHeadP0Eq] at hIn
    exact (List.not_mem_nil hIn).elim

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
