import Erdos1052Z11NearResidualSophieFermatSupport
import Erdos1052Z11NearResidualSophieFermatS14401Minus
import Erdos1052Z11NearResidualSophieFermatS14657Minus
import Erdos1052Z11NearResidualSophieFermatS14699Minus
import Erdos1052Z11NearResidualSophieFermatS15497Plus
import Erdos1052Z11NearResidualSophieFermatS15641Plus
import Erdos1052Z11NearResidualSophieFermatS15739Minus
import Erdos1052Z11NearResidualSophieFermatS16033Plus
import Erdos1052Z11NearResidualSophieFermatS16481Plus
import Erdos1052Z11NearResidualSophieFermatS17683Minus
import Erdos1052Z11NearResidualSophieFermatS20563Minus
import Erdos1052Z11NearResidualSophieFermatS21577Plus
import Erdos1052Z11NearResidualSophieFermatS21601Minus

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 56000

theorem composite_S14401Minus : ¬ (sophieNormalizedBlock 14401 false).Prime := by
  exact composite_of_checked_residues (s := 14401) (sign := false)
    (q := S14401Minus.modulus) (u := S14401Minus.finalResidue) (v := S14401Minus.midpointResidue)
    (midpointSteps := 7201) (finalSteps := 7200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S14401Minus.toMidpoint S14401Minus.fromMidpoint (by decide +kernel)

theorem composite_S14657Minus : ¬ (sophieNormalizedBlock 14657 false).Prime := by
  exact composite_of_checked_residues (s := 14657) (sign := false)
    (q := S14657Minus.modulus) (u := S14657Minus.finalResidue) (v := S14657Minus.midpointResidue)
    (midpointSteps := 7329) (finalSteps := 7328)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S14657Minus.toMidpoint S14657Minus.fromMidpoint (by decide +kernel)

theorem composite_S14699Minus : ¬ (sophieNormalizedBlock 14699 false).Prime := by
  exact composite_of_checked_residues (s := 14699) (sign := false)
    (q := S14699Minus.modulus) (u := S14699Minus.finalResidue) (v := S14699Minus.midpointResidue)
    (midpointSteps := 7350) (finalSteps := 7349)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S14699Minus.toMidpoint S14699Minus.fromMidpoint (by decide +kernel)

theorem composite_S15497Plus : ¬ (sophieNormalizedBlock 15497 true).Prime := by
  exact composite_of_checked_residues (s := 15497) (sign := true)
    (q := S15497Plus.modulus) (u := S15497Plus.finalResidue) (v := S15497Plus.midpointResidue)
    (midpointSteps := 7749) (finalSteps := 7748)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S15497Plus.toMidpoint S15497Plus.fromMidpoint (by decide +kernel)

theorem composite_S15641Plus : ¬ (sophieNormalizedBlock 15641 true).Prime := by
  exact composite_of_checked_residues (s := 15641) (sign := true)
    (q := S15641Plus.modulus) (u := S15641Plus.finalResidue) (v := S15641Plus.midpointResidue)
    (midpointSteps := 7821) (finalSteps := 7820)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S15641Plus.toMidpoint S15641Plus.fromMidpoint (by decide +kernel)

theorem composite_S15739Minus : ¬ (sophieNormalizedBlock 15739 false).Prime := by
  exact composite_of_checked_residues (s := 15739) (sign := false)
    (q := S15739Minus.modulus) (u := S15739Minus.finalResidue) (v := S15739Minus.midpointResidue)
    (midpointSteps := 7870) (finalSteps := 7869)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S15739Minus.toMidpoint S15739Minus.fromMidpoint (by decide +kernel)

theorem composite_S16033Plus : ¬ (sophieNormalizedBlock 16033 true).Prime := by
  exact composite_of_checked_residues (s := 16033) (sign := true)
    (q := S16033Plus.modulus) (u := S16033Plus.finalResidue) (v := S16033Plus.midpointResidue)
    (midpointSteps := 8017) (finalSteps := 8016)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S16033Plus.toMidpoint S16033Plus.fromMidpoint (by decide +kernel)

theorem composite_S16481Plus : ¬ (sophieNormalizedBlock 16481 true).Prime := by
  exact composite_of_checked_residues (s := 16481) (sign := true)
    (q := S16481Plus.modulus) (u := S16481Plus.finalResidue) (v := S16481Plus.midpointResidue)
    (midpointSteps := 8241) (finalSteps := 8240)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S16481Plus.toMidpoint S16481Plus.fromMidpoint (by decide +kernel)

theorem composite_S17683Minus : ¬ (sophieNormalizedBlock 17683 false).Prime := by
  exact composite_of_checked_residues (s := 17683) (sign := false)
    (q := S17683Minus.modulus) (u := S17683Minus.finalResidue) (v := S17683Minus.midpointResidue)
    (midpointSteps := 8842) (finalSteps := 8841)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S17683Minus.toMidpoint S17683Minus.fromMidpoint (by decide +kernel)

theorem composite_S20563Minus : ¬ (sophieNormalizedBlock 20563 false).Prime := by
  exact composite_of_checked_residues (s := 20563) (sign := false)
    (q := S20563Minus.modulus) (u := S20563Minus.finalResidue) (v := S20563Minus.midpointResidue)
    (midpointSteps := 10282) (finalSteps := 10281)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S20563Minus.toMidpoint S20563Minus.fromMidpoint (by decide +kernel)

theorem composite_S21577Plus : ¬ (sophieNormalizedBlock 21577 true).Prime := by
  exact composite_of_checked_residues (s := 21577) (sign := true)
    (q := S21577Plus.modulus) (u := S21577Plus.finalResidue) (v := S21577Plus.midpointResidue)
    (midpointSteps := 10789) (finalSteps := 10788)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S21577Plus.toMidpoint S21577Plus.fromMidpoint (by decide +kernel)

theorem composite_S21601Minus : ¬ (sophieNormalizedBlock 21601 false).Prime := by
  exact composite_of_checked_residues (s := 21601) (sign := false)
    (q := S21601Minus.modulus) (u := S21601Minus.finalResidue) (v := S21601Minus.midpointResidue)
    (midpointSteps := 10801) (finalSteps := 10800)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl S21601Minus.toMidpoint S21601Minus.fromMidpoint (by decide +kernel)

end OMA.Erdos1052Z11NearResidualSophieFermat
