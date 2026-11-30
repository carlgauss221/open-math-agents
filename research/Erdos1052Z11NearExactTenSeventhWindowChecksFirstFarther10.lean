import Erdos1052Z11NearExactTenSeventhWindowCheckGroups

namespace OMA.Erdos1052Z11NearExactTenSeventhWindowChecks

set_option maxRecDepth 36000
set_option maxHeartbeats 0

theorem first_farther_windows_10 : seventhWindowGroupCheck 57541523965341613 40509232342592651263 18 3 = true := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTenSeventhWindowChecks
