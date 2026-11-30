import Erdos1052Z11NearExactTenSeventhExceptionFirstNear
import Erdos1052Z11NearExactTenSeventhExceptionFirstFarther
import Erdos1052Z11NearExactTenSeventhExceptionSecondNear
import Erdos1052Z11NearExactTenSeventhExceptionSecondFarther

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

/-- The certificate rows are grouped by their first two exterior primes. -/
def exceptionBlocks (b c : ℕ) : List SeventhExceptionBlock :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then firstNearExceptionBlocks
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then firstFartherExceptionBlocks
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then secondNearExceptionBlocks
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then secondFartherExceptionBlocks
  else
    []

def exceptionPrefixes (b c : ℕ) : List SeventhCutoffRow :=
  (exceptionBlocks b c).flatMap SeventhExceptionBlock.rows

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
