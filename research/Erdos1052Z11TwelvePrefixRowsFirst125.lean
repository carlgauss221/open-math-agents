import Erdos1052Z11TwelvePrefixStages

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

/-- Verified comparisons for consecutive heads beginning at index 125. -/
theorem first_rows_125 :
    (List.range 16).all (fun j => headAt 57541523965341613 (125 + j)) = true := by
  decide +kernel

end OMA.Erdos1052Z11TwelvePrefixRows
