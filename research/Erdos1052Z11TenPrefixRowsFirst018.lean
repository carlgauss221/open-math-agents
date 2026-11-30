import Erdos1052Z11TenPrefixRowsCommon

namespace OMA.Erdos1052Z11TenPrefixRows

open OMA.Erdos1052Z11TenPrefixTraversal (headCheck)

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem first_rows_018 (i : Fin 1) :
    headCheck 57541523965341613 (headAt 57541523965341613 (18 + i.val)) = true := by
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi]
  decide +kernel

end OMA.Erdos1052Z11TenPrefixRows
