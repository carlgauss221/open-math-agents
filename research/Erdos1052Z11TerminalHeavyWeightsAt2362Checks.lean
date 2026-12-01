import Erdos1052Z11TerminalHeavyWeightsAt2362W3995Left
import Erdos1052Z11TerminalHeavyWeightsAt2362W3995Right
import Erdos1052Z11TerminalHeavyWeightsAt2362W3996To3996
import Erdos1052Z11TerminalHeavyWeightsAt2362W3997Left
import Erdos1052Z11TerminalHeavyWeightsAt2362W3997Right
import Erdos1052Z11TerminalHeavyWeightsAt2362W3998To3998
import Erdos1052Z11TerminalHeavyWeightsAt2362W3999To3999
import Erdos1052Z11TerminalHeavyWeightsAt2362W4000To4000
import Erdos1052Z11TerminalHeavyWeightsAt2362W4001To4002
import Erdos1052Z11TerminalHeavyWeightsAt2362W4003To4005
import Erdos1052Z11TerminalHeavyWeightsAt2362W4006To4011
import Erdos1052Z11TerminalHeavyWeightsAt2362W4012To4019
import Erdos1052Z11TerminalHeavyWeightsAt2362W4020To4027
import Erdos1052Z11TerminalHeavyWeightsAt2362W4028To4035

namespace OMA.Erdos1052Z11TerminalHeavyWeightsAt2362

open OMA.Erdos1052Z11FarTerminalHeavySupportDataAt2362 (farTerminalHeavyMultiplierList)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem heavy_terminal_ranges_checked : heavyTerminalRangeCheck 3995 41 = true :=
  (heavy_terminal_range_append (w := 3995) (n := 1) (m := 40)
    (heavy_terminal_single_weight (heavy_terminal_weight_of_take_drop (w := 3995) (n := 119) (xs := farTerminalHeavyMultiplierList) heavy_terminal_checked_3995_left heavy_terminal_checked_3995_right))
    (heavy_terminal_range_append (w := 3996) (n := 1) (m := 39)
      heavy_terminal_checked_3996_3996
      (heavy_terminal_range_append (w := 3997) (n := 1) (m := 38)
        (heavy_terminal_single_weight (heavy_terminal_weight_of_take_drop (w := 3997) (n := 92) (xs := farTerminalHeavyMultiplierList) heavy_terminal_checked_3997_left heavy_terminal_checked_3997_right))
        (heavy_terminal_range_append (w := 3998) (n := 1) (m := 37)
          heavy_terminal_checked_3998_3998
          (heavy_terminal_range_append (w := 3999) (n := 1) (m := 36)
            heavy_terminal_checked_3999_3999
            (heavy_terminal_range_append (w := 4000) (n := 1) (m := 35)
              heavy_terminal_checked_4000_4000
              (heavy_terminal_range_append (w := 4001) (n := 2) (m := 33)
                heavy_terminal_checked_4001_4002
                (heavy_terminal_range_append (w := 4003) (n := 3) (m := 30)
                  heavy_terminal_checked_4003_4005
                  (heavy_terminal_range_append (w := 4006) (n := 6) (m := 24)
                    heavy_terminal_checked_4006_4011
                    (heavy_terminal_range_append (w := 4012) (n := 8) (m := 16)
                      heavy_terminal_checked_4012_4019
                      (heavy_terminal_range_append (w := 4020) (n := 8) (m := 8)
                        heavy_terminal_checked_4020_4027
                        heavy_terminal_checked_4028_4035)))))))))))

#print axioms heavy_terminal_ranges_checked

end OMA.Erdos1052Z11TerminalHeavyWeightsAt2362
