import Erdos1052Z11NineThreeBinaryEarlyFermatRows

namespace OMA.Erdos1052Z11NineThreeBinaryFermatCheckpoints

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11NearSophieFermatSign (sophieFermatResidueCheck)
open OMA.Erdos1052Z11PowTwoMod (powTwoMod)
open OMA.Erdos1052Z11NineTwoBinarySophieCover (sophieWitnessCheck)
open OMA.Erdos1052Z11NineThreeBinarySophieFermatCheck (sophieFermatCheck)
open OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows (earlyFermatRowCheck)

set_option Elab.async false

/-- Combine independently checked modular squaring checkpoints with the
existing signed Fermat and successor tests. -/
theorem early_fermat_row_check_of_checkpoints {s r v u : ℕ} {sign : Bool}
    (hPrior : sophieWitnessCheck (s,!sign,r) = true)
    (hDomain : (s % 8 = 1 ∨ s % 8 = 3) ∧ 3 < sophieNormalizedBlock s sign)
    (hMid : powTwoMod (sophieNormalizedBlock s sign) ((s + 1) / 2) 3 = v)
    (hEnd : powTwoMod (sophieNormalizedBlock s sign) (s - (s + 1) / 2) v = u)
    (hMismatch : sophieFermatResidueCheck s sign u v = true) :
    earlyFermatRowCheck (s,sign,r) = true := by
  have hCheck : sophieFermatCheck s sign = true := by
    unfold sophieFermatCheck
    dsimp only
    rw [hMid,hEnd]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hDomain,hMismatch⟩
  exact Bool.and_eq_true_iff.mpr ⟨hPrior,hCheck⟩

#print axioms early_fermat_row_check_of_checkpoints

end OMA.Erdos1052Z11NineThreeBinaryFermatCheckpoints
