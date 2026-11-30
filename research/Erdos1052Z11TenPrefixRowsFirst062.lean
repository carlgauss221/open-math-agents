import Erdos1052Z11TenPrefixRowsCommon

namespace OMA.Erdos1052Z11TenPrefixRows

open OMA.Erdos1052Z11TenPrefixTraversal (headCheck)

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem first_rows_062 (i : Fin 14) :
    headCheck 57541523965341613 (headAt 57541523965341613 (62 + i.val)) = true := by
  fin_cases i <;> decide +kernel

end OMA.Erdos1052Z11TenPrefixRows
