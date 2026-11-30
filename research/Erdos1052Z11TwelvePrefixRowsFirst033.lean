import Erdos1052Z11TwelvePrefixStages

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

/-- Verified comparisons for consecutive heads beginning at index 33. -/
theorem first_rows_033 :
    (List.range 1).all (fun j => headAt 57541523965341613 (33 + j)) = true := by
  decide +kernel

end OMA.Erdos1052Z11TwelvePrefixRows
