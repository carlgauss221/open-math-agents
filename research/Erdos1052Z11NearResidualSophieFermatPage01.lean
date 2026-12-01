import Erdos1052Z11NearResidualSophieFermatSupport
import Erdos1052Z11NearResidualSophieFermatS21713Plus
import Erdos1052Z11NearResidualSophieFermatS21817Plus
import Erdos1052Z11NearResidualSophieFermatS21841Plus
import Erdos1052Z11NearResidualSophieFermatS22291Minus
import Erdos1052Z11NearResidualSophieFermatS22643Minus
import Erdos1052Z11NearResidualSophieFermatS23297Plus
import Erdos1052Z11NearResidualSophieFermatS24049Minus
import Erdos1052Z11NearResidualSophieFermatS25097Plus
import Erdos1052Z11NearResidualSophieFermatS25793Plus
import Erdos1052Z11NearResidualSophieFermatS25873Plus
import Erdos1052Z11NearResidualSophieFermatS26041Plus
import Erdos1052Z11NearResidualSophieFermatS26177Minus

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 56000

theorem composite_S21713Plus : ¬ (sophieNormalizedBlock 21713 true).Prime := by
  exact composite_of_checked_residues (s := 21713) (sign := true)
    (q := S21713Plus.modulus) (u := S21713Plus.finalResidue) (v := S21713Plus.midpointResidue)
    (midpointSteps := 10857) (finalSteps := 10856)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S21713Plus.toMidpoint S21713Plus.fromMidpoint (by decide +kernel)

theorem composite_S21817Plus : ¬ (sophieNormalizedBlock 21817 true).Prime := by
  exact composite_of_checked_residues (s := 21817) (sign := true)
    (q := S21817Plus.modulus) (u := S21817Plus.finalResidue) (v := S21817Plus.midpointResidue)
    (midpointSteps := 10909) (finalSteps := 10908)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S21817Plus.toMidpoint S21817Plus.fromMidpoint (by decide +kernel)

theorem composite_S21841Plus : ¬ (sophieNormalizedBlock 21841 true).Prime := by
  exact composite_of_checked_residues (s := 21841) (sign := true)
    (q := S21841Plus.modulus) (u := S21841Plus.finalResidue) (v := S21841Plus.midpointResidue)
    (midpointSteps := 10921) (finalSteps := 10920)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S21841Plus.toMidpoint S21841Plus.fromMidpoint (by decide +kernel)

theorem composite_S22291Minus : ¬ (sophieNormalizedBlock 22291 false).Prime := by
  exact composite_of_checked_residues (s := 22291) (sign := false)
    (q := S22291Minus.modulus) (u := S22291Minus.finalResidue) (v := S22291Minus.midpointResidue)
    (midpointSteps := 11146) (finalSteps := 11145)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S22291Minus.toMidpoint S22291Minus.fromMidpoint (by decide +kernel)

theorem composite_S22643Minus : ¬ (sophieNormalizedBlock 22643 false).Prime := by
  exact composite_of_checked_residues (s := 22643) (sign := false)
    (q := S22643Minus.modulus) (u := S22643Minus.finalResidue) (v := S22643Minus.midpointResidue)
    (midpointSteps := 11322) (finalSteps := 11321)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S22643Minus.toMidpoint S22643Minus.fromMidpoint (by decide +kernel)

theorem composite_S23297Plus : ¬ (sophieNormalizedBlock 23297 true).Prime := by
  exact composite_of_checked_residues (s := 23297) (sign := true)
    (q := S23297Plus.modulus) (u := S23297Plus.finalResidue) (v := S23297Plus.midpointResidue)
    (midpointSteps := 11649) (finalSteps := 11648)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S23297Plus.toMidpoint S23297Plus.fromMidpoint (by decide +kernel)

theorem composite_S24049Minus : ¬ (sophieNormalizedBlock 24049 false).Prime := by
  exact composite_of_checked_residues (s := 24049) (sign := false)
    (q := S24049Minus.modulus) (u := S24049Minus.finalResidue) (v := S24049Minus.midpointResidue)
    (midpointSteps := 12025) (finalSteps := 12024)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S24049Minus.toMidpoint S24049Minus.fromMidpoint (by decide +kernel)

theorem composite_S25097Plus : ¬ (sophieNormalizedBlock 25097 true).Prime := by
  exact composite_of_checked_residues (s := 25097) (sign := true)
    (q := S25097Plus.modulus) (u := S25097Plus.finalResidue) (v := S25097Plus.midpointResidue)
    (midpointSteps := 12549) (finalSteps := 12548)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S25097Plus.toMidpoint S25097Plus.fromMidpoint (by decide +kernel)

theorem composite_S25793Plus : ¬ (sophieNormalizedBlock 25793 true).Prime := by
  exact composite_of_checked_residues (s := 25793) (sign := true)
    (q := S25793Plus.modulus) (u := S25793Plus.finalResidue) (v := S25793Plus.midpointResidue)
    (midpointSteps := 12897) (finalSteps := 12896)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S25793Plus.toMidpoint S25793Plus.fromMidpoint (by decide +kernel)

theorem composite_S25873Plus : ¬ (sophieNormalizedBlock 25873 true).Prime := by
  exact composite_of_checked_residues (s := 25873) (sign := true)
    (q := S25873Plus.modulus) (u := S25873Plus.finalResidue) (v := S25873Plus.midpointResidue)
    (midpointSteps := 12937) (finalSteps := 12936)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S25873Plus.toMidpoint S25873Plus.fromMidpoint (by decide +kernel)

theorem composite_S26041Plus : ¬ (sophieNormalizedBlock 26041 true).Prime := by
  exact composite_of_checked_residues (s := 26041) (sign := true)
    (q := S26041Plus.modulus) (u := S26041Plus.finalResidue) (v := S26041Plus.midpointResidue)
    (midpointSteps := 13021) (finalSteps := 13020)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S26041Plus.toMidpoint S26041Plus.fromMidpoint (by decide +kernel)

theorem composite_S26177Minus : ¬ (sophieNormalizedBlock 26177 false).Prime := by
  exact composite_of_checked_residues (s := 26177) (sign := false)
    (q := S26177Minus.modulus) (u := S26177Minus.finalResidue) (v := S26177Minus.midpointResidue)
    (midpointSteps := 13089) (finalSteps := 13088)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S26177Minus.toMidpoint S26177Minus.fromMidpoint (by decide +kernel)

end OMA.Erdos1052Z11NearResidualSophieFermat
