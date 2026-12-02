import Erdos1052Z11NineTwoBinarySophieCoverPart00
import Erdos1052Z11NineTwoBinarySophieCoverPart01
import Erdos1052Z11NineTwoBinarySophieCoverPart02
import Erdos1052Z11NineTwoBinarySophieCoverPart03
import Erdos1052Z11NineTwoBinarySophieCoverPart04
import Erdos1052Z11NineTwoBinarySophieCoverPart05
import Erdos1052Z11NineTwoBinarySophieCoverPart06
import Erdos1052Z11NineTwoBinarySophieCoverPart07
import Erdos1052Z11NineTwoBinarySophieCoverPart08
import Erdos1052Z11NineTwoBinarySophieCoverPart09
import Erdos1052Z11NineTwoBinarySophieCoverPart10
import Erdos1052Z11NineTwoBinarySophieCoverPart11
import Erdos1052Z11NineTwoBinarySophieCoverPart12

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

set_option Elab.async false

/-- The certified interval cover for the binary half-index. -/
theorem sophie_index_case {s : ℕ} (hLo : 2503 ≤ s) (hHi : s ≤ 106835)
    (hPrime : s.Prime) (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s := by
  by_cases h8693 : s < 8693
  · exact sophie_index_case_part00 hHi (by omega) h8693 hPrime hMod
  by_cases h16141 : s < 16141
  · exact sophie_index_case_part01 hHi (by omega) h16141 hPrime hMod
  by_cases h23909 : s < 23909
  · exact sophie_index_case_part02 hHi (by omega) h23909 hPrime hMod
  by_cases h32159 : s < 32159
  · exact sophie_index_case_part03 hHi (by omega) h32159 hPrime hMod
  by_cases h40927 : s < 40927
  · exact sophie_index_case_part04 hHi (by omega) h40927 hPrime hMod
  by_cases h49411 : s < 49411
  · exact sophie_index_case_part05 hHi (by omega) h49411 hPrime hMod
  by_cases h58367 : s < 58367
  · exact sophie_index_case_part06 hHi (by omega) h58367 hPrime hMod
  by_cases h66919 : s < 66919
  · exact sophie_index_case_part07 hHi (by omega) h66919 hPrime hMod
  by_cases h75679 : s < 75679
  · exact sophie_index_case_part08 hHi (by omega) h75679 hPrime hMod
  by_cases h85361 : s < 85361
  · exact sophie_index_case_part09 hHi (by omega) h85361 hPrime hMod
  by_cases h95101 : s < 95101
  · exact sophie_index_case_part10 hHi (by omega) h95101 hPrime hMod
  by_cases h104701 : s < 104701
  · exact sophie_index_case_part11 hHi (by omega) h104701 hPrime hMod
  exact sophie_index_case_part12 hHi (by omega) (by omega) hPrime hMod

#print axioms sophie_index_case

end OMA.Erdos1052Z11NineTwoBinarySophieCover
