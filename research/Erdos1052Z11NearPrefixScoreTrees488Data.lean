import Erdos1052Z11NearPrefixScoreTreeRank5Data488
import Erdos1052Z11NearPrefixScoreTreeRank6Data488
import Erdos1052Z11NearPrefixScoreTreeRank7Data488
import Erdos1052Z11NearPrefixScoreTreeRank8Data488

namespace OMA.Erdos1052Z11NearPrefixWeightCheck488

def nearPrefixScoreTree488 : ℕ → PrefixScoreTree488
  | 5 => nearPrefixScoreTreeRank5488
  | 6 => nearPrefixScoreTreeRank6488
  | 7 => nearPrefixScoreTreeRank7488
  | 8 => nearPrefixScoreTreeRank8488
  | _ => .leaf ⟨0,0,0⟩ []

end OMA.Erdos1052Z11NearPrefixWeightCheck488
