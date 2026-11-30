import Erdos1052Z11TwelvePrefixStages

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

/-- Verified comparisons for consecutive heads beginning at index 13. -/
theorem second_rows_013 :
    (List.range 7).all (fun j => headAt 57541523968855453 (13 + j)) = true := by
  decide +kernel

end OMA.Erdos1052Z11TwelvePrefixRows
