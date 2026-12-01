import Erdos1052Z11NearResidualSophieFermatSupport
import Erdos1052Z11NearResidualSophieFermatS27961Plus
import Erdos1052Z11NearResidualSophieFermatS28657Minus
import Erdos1052Z11NearResidualSophieFermatS29179Minus
import Erdos1052Z11NearResidualSophieFermatS30859Minus
import Erdos1052Z11NearResidualSophieFermatS31321Plus
import Erdos1052Z11NearResidualSophieFermatS31337Plus
import Erdos1052Z11NearResidualSophieFermatS31393Minus
import Erdos1052Z11NearResidualSophieFermatS31721Plus
import Erdos1052Z11NearResidualSophieFermatS32843Minus
import Erdos1052Z11NearResidualSophieFermatS33161Plus
import Erdos1052Z11NearResidualSophieFermatS33211Minus
import Erdos1052Z11NearResidualSophieFermatS34171Minus

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 56000

theorem composite_S27961Plus : ¬ (sophieNormalizedBlock 27961 true).Prime := by
  exact composite_of_checked_residues (s := 27961) (sign := true)
    (q := S27961Plus.modulus) (u := S27961Plus.finalResidue) (v := S27961Plus.midpointResidue)
    (midpointSteps := 13981) (finalSteps := 13980)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S27961Plus.toMidpoint S27961Plus.fromMidpoint (by decide +kernel)

theorem composite_S28657Minus : ¬ (sophieNormalizedBlock 28657 false).Prime := by
  exact composite_of_checked_residues (s := 28657) (sign := false)
    (q := S28657Minus.modulus) (u := S28657Minus.finalResidue) (v := S28657Minus.midpointResidue)
    (midpointSteps := 14329) (finalSteps := 14328)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S28657Minus.toMidpoint S28657Minus.fromMidpoint (by decide +kernel)

theorem composite_S29179Minus : ¬ (sophieNormalizedBlock 29179 false).Prime := by
  exact composite_of_checked_residues (s := 29179) (sign := false)
    (q := S29179Minus.modulus) (u := S29179Minus.finalResidue) (v := S29179Minus.midpointResidue)
    (midpointSteps := 14590) (finalSteps := 14589)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S29179Minus.toMidpoint S29179Minus.fromMidpoint (by decide +kernel)

theorem composite_S30859Minus : ¬ (sophieNormalizedBlock 30859 false).Prime := by
  exact composite_of_checked_residues (s := 30859) (sign := false)
    (q := S30859Minus.modulus) (u := S30859Minus.finalResidue) (v := S30859Minus.midpointResidue)
    (midpointSteps := 15430) (finalSteps := 15429)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S30859Minus.toMidpoint S30859Minus.fromMidpoint (by decide +kernel)

theorem composite_S31321Plus : ¬ (sophieNormalizedBlock 31321 true).Prime := by
  exact composite_of_checked_residues (s := 31321) (sign := true)
    (q := S31321Plus.modulus) (u := S31321Plus.finalResidue) (v := S31321Plus.midpointResidue)
    (midpointSteps := 15661) (finalSteps := 15660)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S31321Plus.toMidpoint S31321Plus.fromMidpoint (by decide +kernel)

theorem composite_S31337Plus : ¬ (sophieNormalizedBlock 31337 true).Prime := by
  exact composite_of_checked_residues (s := 31337) (sign := true)
    (q := S31337Plus.modulus) (u := S31337Plus.finalResidue) (v := S31337Plus.midpointResidue)
    (midpointSteps := 15669) (finalSteps := 15668)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S31337Plus.toMidpoint S31337Plus.fromMidpoint (by decide +kernel)

theorem composite_S31393Minus : ¬ (sophieNormalizedBlock 31393 false).Prime := by
  exact composite_of_checked_residues (s := 31393) (sign := false)
    (q := S31393Minus.modulus) (u := S31393Minus.finalResidue) (v := S31393Minus.midpointResidue)
    (midpointSteps := 15697) (finalSteps := 15696)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S31393Minus.toMidpoint S31393Minus.fromMidpoint (by decide +kernel)

theorem composite_S31721Plus : ¬ (sophieNormalizedBlock 31721 true).Prime := by
  exact composite_of_checked_residues (s := 31721) (sign := true)
    (q := S31721Plus.modulus) (u := S31721Plus.finalResidue) (v := S31721Plus.midpointResidue)
    (midpointSteps := 15861) (finalSteps := 15860)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S31721Plus.toMidpoint S31721Plus.fromMidpoint (by decide +kernel)

theorem composite_S32843Minus : ¬ (sophieNormalizedBlock 32843 false).Prime := by
  exact composite_of_checked_residues (s := 32843) (sign := false)
    (q := S32843Minus.modulus) (u := S32843Minus.finalResidue) (v := S32843Minus.midpointResidue)
    (midpointSteps := 16422) (finalSteps := 16421)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S32843Minus.toMidpoint S32843Minus.fromMidpoint (by decide +kernel)

theorem composite_S33161Plus : ¬ (sophieNormalizedBlock 33161 true).Prime := by
  exact composite_of_checked_residues (s := 33161) (sign := true)
    (q := S33161Plus.modulus) (u := S33161Plus.finalResidue) (v := S33161Plus.midpointResidue)
    (midpointSteps := 16581) (finalSteps := 16580)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S33161Plus.toMidpoint S33161Plus.fromMidpoint (by decide +kernel)

theorem composite_S33211Minus : ¬ (sophieNormalizedBlock 33211 false).Prime := by
  exact composite_of_checked_residues (s := 33211) (sign := false)
    (q := S33211Minus.modulus) (u := S33211Minus.finalResidue) (v := S33211Minus.midpointResidue)
    (midpointSteps := 16606) (finalSteps := 16605)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S33211Minus.toMidpoint S33211Minus.fromMidpoint (by decide +kernel)

theorem composite_S34171Minus : ¬ (sophieNormalizedBlock 34171 false).Prime := by
  exact composite_of_checked_residues (s := 34171) (sign := false)
    (q := S34171Minus.modulus) (u := S34171Minus.finalResidue) (v := S34171Minus.midpointResidue)
    (midpointSteps := 17086) (finalSteps := 17085)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S34171Minus.toMidpoint S34171Minus.fromMidpoint (by decide +kernel)

end OMA.Erdos1052Z11NearResidualSophieFermat
