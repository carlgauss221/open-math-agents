import Erdos1052Z11NineThreeBinarySophieFermatCheck
import Erdos1052Z11NineTwoBinarySophieCover
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows

open OMA.Erdos1052Z11NineTwoBinarySophieCover (sophieWitnessCheck)
open OMA.Erdos1052Z11NineThreeBinarySophieFermatCheck
  (sophieFermatCheck sophie_fermat_not_prime_of_check)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieSuccessorRowCheck sophieNormalizedBlock)
open private sophie_witness_check_sound from Erdos1052Z11NineTwoBinarySophieCover

set_option Elab.async false

/-- The sampled block is composite and the other sign has a checked successor divisor. -/
def earlyFermatRowCheck (row : ℕ × Bool × ℕ) : Bool :=
  let (s,sign,r) := row
  sophieWitnessCheck (s,!sign,r) && sophieFermatCheck s sign

theorem early_fermat_row_sound {s r : ℕ} {sign : Bool}
    (h : earlyFermatRowCheck (s,sign,r) = true) :
    sophieSuccessorRowCheck s (!sign) r = true ∧ ¬ (sophieNormalizedBlock s sign).Prime := by
  obtain ⟨hOther,hFermat⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨sophie_witness_check_sound (row := (s,!sign,r)) hOther,
    sophie_fermat_not_prime_of_check hFermat⟩

theorem early_fermat_checked_append {left right : List (ℕ × Bool × ℕ)}
    (hLeft : left.all earlyFermatRowCheck = true) (hRight : right.all earlyFermatRowCheck = true) :
    (left ++ right).all earlyFermatRowCheck = true := by
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨hLeft,hRight⟩

#print axioms early_fermat_row_sound

end OMA.Erdos1052Z11NineThreeBinaryEarlyFermatRows
