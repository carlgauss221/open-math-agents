import Erdos1052Z11NineSingleElevenChainResidueMixed0
import Erdos1052Z11NineSingleElevenChainResidueMixed1
import Erdos1052Z11NineSingleElevenChainResidueMixed2
import Erdos1052Z11NineSingleElevenChainResidueMixed3
import Erdos1052Z11NineSingleElevenChainResidueMixed4
import Erdos1052Z11NineSingleElevenChainResidueMixed5
import Erdos1052Z11NineSingleElevenChainResidueTerminal

namespace OMA.Erdos1052Z11NineSingleElevenChainResidues

set_option Elab.async false

/-- The correction stays below each mixed modulus throughout the half-index window. -/
theorem nine_single_eleven_chain_mixed_residue {t : ℕ} (ht : t ≤ 124933) (i : Fin 6) :
    (11 : ℕ) ^ (2 * t) % chainMixedModulus i + (244 * 10 ^ 508 + 123) < chainMixedModulus i := by
  have hCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
    have hi := i.isLt
    omega
  rcases hCases with h0 | h1 | h2 | h3 | h4 | h5
  · rw [show i = 0 from Fin.ext h0]
    exact chain_mixed_residue_0 ht
  · rw [show i = 1 from Fin.ext h1]
    exact chain_mixed_residue_1 ht
  · rw [show i = 2 from Fin.ext h2]
    exact chain_mixed_residue_2 ht
  · rw [show i = 3 from Fin.ext h3]
    exact chain_mixed_residue_3 ht
  · rw [show i = 4 from Fin.ext h4]
    exact chain_mixed_residue_4 ht
  · rw [show i = 5 from Fin.ext h5]
    exact chain_mixed_residue_5 ht

#print axioms nine_single_eleven_chain_mixed_residue
#print axioms nine_single_eleven_chain_terminal_residue

end OMA.Erdos1052Z11NineSingleElevenChainResidues
