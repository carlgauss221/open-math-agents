import Erdos1052Z11NearResidualSophieFermatSupport
import Erdos1052Z11NearResidualSophieFermatS54193Plus
import Erdos1052Z11NearResidualSophieFermatS54721Plus

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 56000

theorem composite_S54193Plus : ¬ (sophieNormalizedBlock 54193 true).Prime := by
  exact composite_of_checked_residues (s := 54193) (sign := true)
    (q := S54193Plus.modulus) (u := S54193Plus.finalResidue) (v := S54193Plus.midpointResidue)
    (midpointSteps := 27097) (finalSteps := 27096)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S54193Plus.toMidpoint S54193Plus.fromMidpoint (by decide +kernel)

theorem composite_S54721Plus : ¬ (sophieNormalizedBlock 54721 true).Prime := by
  exact composite_of_checked_residues (s := 54721) (sign := true)
    (q := S54721Plus.modulus) (u := S54721Plus.finalResidue) (v := S54721Plus.midpointResidue)
    (midpointSteps := 27361) (finalSteps := 27360)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S54721Plus.toMidpoint S54721Plus.fromMidpoint (by decide +kernel)

end OMA.Erdos1052Z11NearResidualSophieFermat
