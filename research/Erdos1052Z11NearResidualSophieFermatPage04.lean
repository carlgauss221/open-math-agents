import Erdos1052Z11NearResidualSophieFermatSupport
import Erdos1052Z11NearResidualSophieFermatS40961Minus
import Erdos1052Z11NearResidualSophieFermatS42131Minus
import Erdos1052Z11NearResidualSophieFermatS42257Plus
import Erdos1052Z11NearResidualSophieFermatS42379Minus
import Erdos1052Z11NearResidualSophieFermatS42499Minus
import Erdos1052Z11NearResidualSophieFermatS43003Minus
import Erdos1052Z11NearResidualSophieFermatS44257Plus
import Erdos1052Z11NearResidualSophieFermatS45433Plus
import Erdos1052Z11NearResidualSophieFermatS48073Plus
import Erdos1052Z11NearResidualSophieFermatS49193Plus
import Erdos1052Z11NearResidualSophieFermatS52673Minus
import Erdos1052Z11NearResidualSophieFermatS53161Plus

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 56000

theorem composite_S40961Minus : ¬ (sophieNormalizedBlock 40961 false).Prime := by
  exact composite_of_checked_residues (s := 40961) (sign := false)
    (q := S40961Minus.modulus) (u := S40961Minus.finalResidue) (v := S40961Minus.midpointResidue)
    (midpointSteps := 20481) (finalSteps := 20480)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S40961Minus.toMidpoint S40961Minus.fromMidpoint (by decide +kernel)

theorem composite_S42131Minus : ¬ (sophieNormalizedBlock 42131 false).Prime := by
  exact composite_of_checked_residues (s := 42131) (sign := false)
    (q := S42131Minus.modulus) (u := S42131Minus.finalResidue) (v := S42131Minus.midpointResidue)
    (midpointSteps := 21066) (finalSteps := 21065)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S42131Minus.toMidpoint S42131Minus.fromMidpoint (by decide +kernel)

theorem composite_S42257Plus : ¬ (sophieNormalizedBlock 42257 true).Prime := by
  exact composite_of_checked_residues (s := 42257) (sign := true)
    (q := S42257Plus.modulus) (u := S42257Plus.finalResidue) (v := S42257Plus.midpointResidue)
    (midpointSteps := 21129) (finalSteps := 21128)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S42257Plus.toMidpoint S42257Plus.fromMidpoint (by decide +kernel)

theorem composite_S42379Minus : ¬ (sophieNormalizedBlock 42379 false).Prime := by
  exact composite_of_checked_residues (s := 42379) (sign := false)
    (q := S42379Minus.modulus) (u := S42379Minus.finalResidue) (v := S42379Minus.midpointResidue)
    (midpointSteps := 21190) (finalSteps := 21189)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S42379Minus.toMidpoint S42379Minus.fromMidpoint (by decide +kernel)

theorem composite_S42499Minus : ¬ (sophieNormalizedBlock 42499 false).Prime := by
  exact composite_of_checked_residues (s := 42499) (sign := false)
    (q := S42499Minus.modulus) (u := S42499Minus.finalResidue) (v := S42499Minus.midpointResidue)
    (midpointSteps := 21250) (finalSteps := 21249)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S42499Minus.toMidpoint S42499Minus.fromMidpoint (by decide +kernel)

theorem composite_S43003Minus : ¬ (sophieNormalizedBlock 43003 false).Prime := by
  exact composite_of_checked_residues (s := 43003) (sign := false)
    (q := S43003Minus.modulus) (u := S43003Minus.finalResidue) (v := S43003Minus.midpointResidue)
    (midpointSteps := 21502) (finalSteps := 21501)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S43003Minus.toMidpoint S43003Minus.fromMidpoint (by decide +kernel)

theorem composite_S44257Plus : ¬ (sophieNormalizedBlock 44257 true).Prime := by
  exact composite_of_checked_residues (s := 44257) (sign := true)
    (q := S44257Plus.modulus) (u := S44257Plus.finalResidue) (v := S44257Plus.midpointResidue)
    (midpointSteps := 22129) (finalSteps := 22128)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S44257Plus.toMidpoint S44257Plus.fromMidpoint (by decide +kernel)

theorem composite_S45433Plus : ¬ (sophieNormalizedBlock 45433 true).Prime := by
  exact composite_of_checked_residues (s := 45433) (sign := true)
    (q := S45433Plus.modulus) (u := S45433Plus.finalResidue) (v := S45433Plus.midpointResidue)
    (midpointSteps := 22717) (finalSteps := 22716)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S45433Plus.toMidpoint S45433Plus.fromMidpoint (by decide +kernel)

theorem composite_S48073Plus : ¬ (sophieNormalizedBlock 48073 true).Prime := by
  exact composite_of_checked_residues (s := 48073) (sign := true)
    (q := S48073Plus.modulus) (u := S48073Plus.finalResidue) (v := S48073Plus.midpointResidue)
    (midpointSteps := 24037) (finalSteps := 24036)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S48073Plus.toMidpoint S48073Plus.fromMidpoint (by decide +kernel)

theorem composite_S49193Plus : ¬ (sophieNormalizedBlock 49193 true).Prime := by
  exact composite_of_checked_residues (s := 49193) (sign := true)
    (q := S49193Plus.modulus) (u := S49193Plus.finalResidue) (v := S49193Plus.midpointResidue)
    (midpointSteps := 24597) (finalSteps := 24596)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S49193Plus.toMidpoint S49193Plus.fromMidpoint (by decide +kernel)

theorem composite_S52673Minus : ¬ (sophieNormalizedBlock 52673 false).Prime := by
  exact composite_of_checked_residues (s := 52673) (sign := false)
    (q := S52673Minus.modulus) (u := S52673Minus.finalResidue) (v := S52673Minus.midpointResidue)
    (midpointSteps := 26337) (finalSteps := 26336)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S52673Minus.toMidpoint S52673Minus.fromMidpoint (by decide +kernel)

theorem composite_S53161Plus : ¬ (sophieNormalizedBlock 53161 true).Prime := by
  exact composite_of_checked_residues (s := 53161) (sign := true)
    (q := S53161Plus.modulus) (u := S53161Plus.finalResidue) (v := S53161Plus.midpointResidue)
    (midpointSteps := 26581) (finalSteps := 26580)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S53161Plus.toMidpoint S53161Plus.fromMidpoint (by decide +kernel)

end OMA.Erdos1052Z11NearResidualSophieFermat
