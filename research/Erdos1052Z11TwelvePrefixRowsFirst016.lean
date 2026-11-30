import Erdos1052Z11TwelvePrefixStages

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

/-- Verified comparisons for consecutive heads beginning at index 16. -/
theorem first_rows_016 :
    (List.range 7).all (fun j => headAt 57541523965341613 (16 + j)) = true := by
  decide +kernel

end OMA.Erdos1052Z11TwelvePrefixRows
