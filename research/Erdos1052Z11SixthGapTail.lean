import Erdos1052Z11PureSuccessorTail
import Erdos1052Z11Without240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthGapTail

open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open private B from Erdos1052Z11Without240283

theorem tailDelta_6e27_lt_one :
    tailDelta 6000000000000000000000000000 27 < 1 := by
  decide +kernel

theorem sixth_prefix_gap_tail_cap :
    ((2 : ℚ) - 9 / 10 ^ 26) *
      (B 6000000000000000000000000000 ^ 23 *
        (1 / (1 - tailDelta 6000000000000000000000000000 27))) < 2 := by
  decide +kernel

end OMA.Erdos1052Z11SixthGapTail
