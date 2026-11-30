import Erdos1052Z11NearExactTwelveEighthWindowFirstNear
import Erdos1052Z11NearExactTwelveEighthWindowFirstFarther
import Erdos1052Z11NearExactTwelveEighthWindowSecondNear
import Erdos1052Z11NearExactTwelveEighthWindowSecondFarther

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

/-- The critical windows, grouped by their first three choices. -/
def eighthWindowBlocks (b c : ℕ) : List EighthWindowBlock :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then firstNearWindowBlocks
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then firstFartherWindowBlocks
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then secondNearWindowBlocks
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then secondFartherWindowBlocks
  else []

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
