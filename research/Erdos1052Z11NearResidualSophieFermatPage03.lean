import Erdos1052Z11NearResidualSophieFermatSupport
import Erdos1052Z11NearResidualSophieFermatS34819Minus
import Erdos1052Z11NearResidualSophieFermatS34939Minus
import Erdos1052Z11NearResidualSophieFermatS35603Minus
import Erdos1052Z11NearResidualSophieFermatS35993Plus
import Erdos1052Z11NearResidualSophieFermatS36299Minus
import Erdos1052Z11NearResidualSophieFermatS36353Minus
import Erdos1052Z11NearResidualSophieFermatS36697Plus
import Erdos1052Z11NearResidualSophieFermatS37619Minus
import Erdos1052Z11NearResidualSophieFermatS37993Plus
import Erdos1052Z11NearResidualSophieFermatS38281Plus
import Erdos1052Z11NearResidualSophieFermatS38737Plus
import Erdos1052Z11NearResidualSophieFermatS40609Minus

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 56000

theorem composite_S34819Minus : ¬ (sophieNormalizedBlock 34819 false).Prime := by
  exact composite_of_checked_residues (s := 34819) (sign := false)
    (q := S34819Minus.modulus) (u := S34819Minus.finalResidue) (v := S34819Minus.midpointResidue)
    (midpointSteps := 17410) (finalSteps := 17409)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S34819Minus.toMidpoint S34819Minus.fromMidpoint (by decide +kernel)

theorem composite_S34939Minus : ¬ (sophieNormalizedBlock 34939 false).Prime := by
  exact composite_of_checked_residues (s := 34939) (sign := false)
    (q := S34939Minus.modulus) (u := S34939Minus.finalResidue) (v := S34939Minus.midpointResidue)
    (midpointSteps := 17470) (finalSteps := 17469)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S34939Minus.toMidpoint S34939Minus.fromMidpoint (by decide +kernel)

theorem composite_S35603Minus : ¬ (sophieNormalizedBlock 35603 false).Prime := by
  exact composite_of_checked_residues (s := 35603) (sign := false)
    (q := S35603Minus.modulus) (u := S35603Minus.finalResidue) (v := S35603Minus.midpointResidue)
    (midpointSteps := 17802) (finalSteps := 17801)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S35603Minus.toMidpoint S35603Minus.fromMidpoint (by decide +kernel)

theorem composite_S35993Plus : ¬ (sophieNormalizedBlock 35993 true).Prime := by
  exact composite_of_checked_residues (s := 35993) (sign := true)
    (q := S35993Plus.modulus) (u := S35993Plus.finalResidue) (v := S35993Plus.midpointResidue)
    (midpointSteps := 17997) (finalSteps := 17996)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S35993Plus.toMidpoint S35993Plus.fromMidpoint (by decide +kernel)

theorem composite_S36299Minus : ¬ (sophieNormalizedBlock 36299 false).Prime := by
  exact composite_of_checked_residues (s := 36299) (sign := false)
    (q := S36299Minus.modulus) (u := S36299Minus.finalResidue) (v := S36299Minus.midpointResidue)
    (midpointSteps := 18150) (finalSteps := 18149)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S36299Minus.toMidpoint S36299Minus.fromMidpoint (by decide +kernel)

theorem composite_S36353Minus : ¬ (sophieNormalizedBlock 36353 false).Prime := by
  exact composite_of_checked_residues (s := 36353) (sign := false)
    (q := S36353Minus.modulus) (u := S36353Minus.finalResidue) (v := S36353Minus.midpointResidue)
    (midpointSteps := 18177) (finalSteps := 18176)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S36353Minus.toMidpoint S36353Minus.fromMidpoint (by decide +kernel)

theorem composite_S36697Plus : ¬ (sophieNormalizedBlock 36697 true).Prime := by
  exact composite_of_checked_residues (s := 36697) (sign := true)
    (q := S36697Plus.modulus) (u := S36697Plus.finalResidue) (v := S36697Plus.midpointResidue)
    (midpointSteps := 18349) (finalSteps := 18348)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S36697Plus.toMidpoint S36697Plus.fromMidpoint (by decide +kernel)

theorem composite_S37619Minus : ¬ (sophieNormalizedBlock 37619 false).Prime := by
  exact composite_of_checked_residues (s := 37619) (sign := false)
    (q := S37619Minus.modulus) (u := S37619Minus.finalResidue) (v := S37619Minus.midpointResidue)
    (midpointSteps := 18810) (finalSteps := 18809)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S37619Minus.toMidpoint S37619Minus.fromMidpoint (by decide +kernel)

theorem composite_S37993Plus : ¬ (sophieNormalizedBlock 37993 true).Prime := by
  exact composite_of_checked_residues (s := 37993) (sign := true)
    (q := S37993Plus.modulus) (u := S37993Plus.finalResidue) (v := S37993Plus.midpointResidue)
    (midpointSteps := 18997) (finalSteps := 18996)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S37993Plus.toMidpoint S37993Plus.fromMidpoint (by decide +kernel)

theorem composite_S38281Plus : ¬ (sophieNormalizedBlock 38281 true).Prime := by
  exact composite_of_checked_residues (s := 38281) (sign := true)
    (q := S38281Plus.modulus) (u := S38281Plus.finalResidue) (v := S38281Plus.midpointResidue)
    (midpointSteps := 19141) (finalSteps := 19140)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S38281Plus.toMidpoint S38281Plus.fromMidpoint (by decide +kernel)

theorem composite_S38737Plus : ¬ (sophieNormalizedBlock 38737 true).Prime := by
  exact composite_of_checked_residues (s := 38737) (sign := true)
    (q := S38737Plus.modulus) (u := S38737Plus.finalResidue) (v := S38737Plus.midpointResidue)
    (midpointSteps := 19369) (finalSteps := 19368)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S38737Plus.toMidpoint S38737Plus.fromMidpoint (by decide +kernel)

theorem composite_S40609Minus : ¬ (sophieNormalizedBlock 40609 false).Prime := by
  exact composite_of_checked_residues (s := 40609) (sign := false)
    (q := S40609Minus.modulus) (u := S40609Minus.finalResidue) (v := S40609Minus.midpointResidue)
    (midpointSteps := 20305) (finalSteps := 20304)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S40609Minus.toMidpoint S40609Minus.fromMidpoint (by decide +kernel)

end OMA.Erdos1052Z11NearResidualSophieFermat
