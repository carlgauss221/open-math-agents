import Erdos1052Z11TwelvePrefixStages

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

/-- Verified comparisons for consecutive heads beginning at index 26. -/
theorem first_rows_026 :
    (List.range 7).all (fun j => headAt 57541523965341613 (26 + j)) = true := by
  decide +kernel

end OMA.Erdos1052Z11TwelvePrefixRows
