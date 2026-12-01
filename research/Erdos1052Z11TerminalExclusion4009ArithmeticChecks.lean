import Erdos1052Z11TerminalExclusion4009Weight4009
import Erdos1052Z11TerminalExclusion4009Weight4010
import Erdos1052Z11TerminalExclusion4009Weight4011
import Erdos1052Z11TerminalExclusion4009Weight4012
import Erdos1052Z11TerminalExclusion4009Weight4013
import Erdos1052Z11TerminalExclusion4009Weight4014
import Erdos1052Z11TerminalExclusion4009Weight4015
import Erdos1052Z11TerminalExclusion4009Weight4016
import Erdos1052Z11TerminalExclusion4009Weight4017

namespace OMA.Erdos1052Z11TerminalExclusion4009

set_option maxRecDepth 26000
set_option maxHeartbeats 10000000

theorem terminal_window_range_checked_4009 : terminalWindowRangeCheck4009 4009 9 = true :=
  (terminal_window_range_append_4009 (w := 4009) (n := 1) (m := 8)
    (terminal_window_single_weight_4009 terminal_window_weight_checked_4009)
    (terminal_window_range_append_4009 (w := 4010) (n := 1) (m := 7)
      (terminal_window_single_weight_4009 terminal_window_weight_checked_4010)
      (terminal_window_range_append_4009 (w := 4011) (n := 1) (m := 6)
        (terminal_window_single_weight_4009 terminal_window_weight_checked_4011)
        (terminal_window_range_append_4009 (w := 4012) (n := 1) (m := 5)
          (terminal_window_single_weight_4009 terminal_window_weight_checked_4012)
          (terminal_window_range_append_4009 (w := 4013) (n := 1) (m := 4)
            (terminal_window_single_weight_4009 terminal_window_weight_checked_4013)
            (terminal_window_range_append_4009 (w := 4014) (n := 1) (m := 3)
              (terminal_window_single_weight_4009 terminal_window_weight_checked_4014)
              (terminal_window_range_append_4009 (w := 4015) (n := 1) (m := 2)
                (terminal_window_single_weight_4009 terminal_window_weight_checked_4015)
                (terminal_window_range_append_4009 (w := 4016) (n := 1) (m := 1)
                  (terminal_window_single_weight_4009 terminal_window_weight_checked_4016)
                  (terminal_window_single_weight_4009 terminal_window_weight_checked_4017)))))))))

#print axioms terminal_window_range_checked_4009

end OMA.Erdos1052Z11TerminalExclusion4009
