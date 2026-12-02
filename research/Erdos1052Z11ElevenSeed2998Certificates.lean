import Erdos1052Z11ElevenSeed2998Fermat
import Erdos1052Z11ElevenSeed2998Units01
import Erdos1052Z11ElevenSeed2998Units02
import Erdos1052Z11ElevenSeed2998Units03
import Erdos1052Z11ElevenSeed2998Units04
import Erdos1052Z11ElevenSeed2998Units05
import Erdos1052Z11ElevenSeed2998Units06

/-! The base-two BLS witnesses for the normalized eleven seed at exponent 2998. -/

namespace OMA.Erdos1052Z11ElevenSeed2998Certificates

open OMA.Erdos1052Z11ElevenSeed2998Data (elevenSeed2998OddFactors)
open OMA.Erdos1052Z11ElevenSeed2998Carry (ElevenSeed2998FactorUnit)

/-- Each listed factor has a base-two BLS unit witness. -/
theorem eleven_seed_2998_odd_factor_units : ∀ r ∈ elevenSeed2998OddFactors,
    ElevenSeed2998FactorUnit r.1 := by
  intro r hr
  simp only [elevenSeed2998OddFactors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact factor_unit_01
  · exact factor_unit_02
  · exact factor_unit_03
  · exact factor_unit_04
  · exact factor_unit_05
  · exact factor_unit_06
  · exact factor_unit_07
  · exact factor_unit_08
  · exact factor_unit_09
  · exact factor_unit_10
  · exact factor_unit_11
  · exact factor_unit_12
  · exact factor_unit_13
  · exact factor_unit_14
  · exact factor_unit_15
  · exact factor_unit_16
  · exact factor_unit_17
  · exact factor_unit_18
  · exact factor_unit_19
  · exact factor_unit_20
  · exact factor_unit_21
  · exact factor_unit_22

#print axioms eleven_seed_2998_odd_factor_units

end OMA.Erdos1052Z11ElevenSeed2998Certificates
