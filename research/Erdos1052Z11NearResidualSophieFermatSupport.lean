import Erdos1052Z11PowTwoMod
import Erdos1052Z11NearSophieFermatSign

namespace OMA.Erdos1052Z11NearResidualSophieFermat

open OMA.Erdos1052Z11PowTwoMod (powTwoMod pow_two_mod_modEq pow_two_mod_extend)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11NearSophieFermatSign
  (sophieFermatResidueCheck not_prime_of_sophie_fermat_residue_check)

theorem composite_of_checked_residues {s q u v midpointSteps finalSteps : ℕ} {sign : Bool}
    (hs : s % 8 = 1 ∨ s % 8 = 3)
    (hQ : q = sophieNormalizedBlock s sign) (hSize : 3 < q)
    (hMidSteps : midpointSteps = (s + 1) / 2)
    (hSteps : midpointSteps + finalSteps = s)
    (hMid : powTwoMod q midpointSteps 3 = v) (hEnd : powTwoMod q finalSteps v = u)
    (hCheck : sophieFermatResidueCheck s sign u v = true) :
    ¬ (sophieNormalizedBlock s sign).Prime := by
  subst q
  have hV := pow_two_mod_modEq (sophieNormalizedBlock s sign) midpointSteps 3
  rw [hMid] at hV
  have hU := pow_two_mod_extend hV finalSteps
  rw [hEnd, hSteps] at hU
  rw [hMidSteps] at hV
  exact not_prime_of_sophie_fermat_residue_check hs hSize hU hV hCheck

#print axioms composite_of_checked_residues

end OMA.Erdos1052Z11NearResidualSophieFermat
