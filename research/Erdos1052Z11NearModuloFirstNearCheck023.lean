import Erdos1052Z11NearModuloFirstNearCheck022
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstNearHeads16Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,6586324892829310687651,10884592478940280645777) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,6586324892829310687651,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,6586324892829310687651,17383762203182467708417) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,6586324892829310687651,18505519322966204489971) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,6586324892829310687651,19606468684492554823507) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,8439961874473915773151,9803234355530954362111) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,8439961874473915773151,10884592478940280645777) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,8439961874473915773151,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,8439961874473915773151,17383762203182467708417) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,8439961874473915773151,18505519322966204489971) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,8439961874473915773151,19606468684492554823507) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,9803234355530954362111,10884592478940280645777) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,9803234355530954362111,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,9803234355530954362111,17383762203182467708417) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,9803234355530954362111,18505519322966204489971) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,9803234355530954362111,19606468684492554823507) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,10884592478940280645777,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads16Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,10884592478940280645777,18505519322966204489971) = true := by
  decide +kernel

theorem squareFirstNearHeads16Checked :
    squareFirstNearHeads16.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads16, List.all_cons, List.all_nil, squareFirstNearHeads16Row0Complete, squareFirstNearHeads16Row1Complete, squareFirstNearHeads16Row2Complete, squareFirstNearHeads16Row3Complete, squareFirstNearHeads16Row4Complete, squareFirstNearHeads16Row5Complete, squareFirstNearHeads16Row6Complete, squareFirstNearHeads16Row7Complete, squareFirstNearHeads16Row8Complete, squareFirstNearHeads16Row9Complete, squareFirstNearHeads16Row10Complete, squareFirstNearHeads16Row11Complete, squareFirstNearHeads16Row12Complete, squareFirstNearHeads16Row13Complete, squareFirstNearHeads16Row14Complete, squareFirstNearHeads16Row15Complete, squareFirstNearHeads16Row16Complete, squareFirstNearHeads16Row17Complete, squareFirstNearHeads16Row18Complete, squareFirstNearHeads16Row19Complete, squareFirstNearHeads16Row20Complete, squareFirstNearHeads16Row21Complete, squareFirstNearHeads16Row22Complete, squareFirstNearHeads16Row23Complete, Bool.and_self]

theorem squareFirstNearHeads17Checked :
    squareFirstNearHeads17.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads18Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355525965987071 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1197513616878056488663,9803234355525965987071])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,1197513616878056488663,9803234355525965987071)) = true := by
  decide +kernel

theorem squareFirstNearHeads18Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355525965987071 (nearPrefixProducts 57541523965341613 25364273089539473407 [117845041088275939327,1197513616878056488663,9803234355525965987071])).drop 1).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (117845041088275939327,1197513616878056488663,9803234355525965987071)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
