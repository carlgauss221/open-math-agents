import Erdos1052Z11NearSophieFermatSign
import Erdos1052Z11PowTwoMod

namespace OMA.Erdos1052Z11NineThreeBinarySophieFermatCheck

open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock)
open OMA.Erdos1052Z11NearSophieFermatSign
  (sophieFermatResidueCheck not_prime_of_sophie_fermat_residue_check)
open OMA.Erdos1052Z11PowTwoMod (powTwoMod pow_two_mod_modEq pow_two_mod_extend)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

/-- Check the Sophie sign and the base-three residues using one initial
squaring interval followed by the remaining steps. -/
def sophieFermatCheck (s : ℕ) (sign : Bool) : Bool :=
  let q := sophieNormalizedBlock s sign
  let k := (s + 1) / 2
  let v := powTwoMod q k 3
  let u := powTwoMod q (s - k) v
  decide ((s % 8 = 1 ∨ s % 8 = 3) ∧ 3 < q) && sophieFermatResidueCheck s sign u v

/-- A checked signed Fermat mismatch proves the normalized block is composite. -/
theorem sophie_fermat_not_prime_of_check {s : ℕ} {sign : Bool}
    (h : sophieFermatCheck s sign = true) : ¬ (sophieNormalizedBlock s sign).Prime := by
  let q := sophieNormalizedBlock s sign
  let k := (s + 1) / 2
  let v := powTwoMod q k 3
  let u := powTwoMod q (s - k) v
  change (decide ((s % 8 = 1 ∨ s % 8 = 3) ∧ 3 < q) &&
    sophieFermatResidueCheck s sign u v) = true at h
  obtain ⟨hDomain, hCheck⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hs, hSize⟩ := of_decide_eq_true hDomain
  have hSteps : k + (s - k) = s := by dsimp only [k]; omega
  have hMidpoint := pow_two_mod_modEq q k 3
  have hFinal := pow_two_mod_extend hMidpoint (s - k)
  rw [hSteps] at hFinal
  exact not_prime_of_sophie_fermat_residue_check hs hSize hFinal hMidpoint hCheck

#print axioms sophie_fermat_not_prime_of_check

end OMA.Erdos1052Z11NineThreeBinarySophieFermatCheck
