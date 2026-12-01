import Erdos1052Z11FarThreeNonseedFermatSecond6863
import Erdos1052Z11FarThreeNonseedFermatSecond7001
import Erdos1052Z11FarThreeNonseedFermatSecond7043
import Erdos1052Z11FarThreeNonseedFermatSecond7393
import Erdos1052Z11FarThreeNonseedFermatSecond7499
import Erdos1052Z11FarThreeNonseedFermatSecond7741
import Erdos1052Z11FarThreeNonseedFermatSecond7841
import Erdos1052Z11FarThreeNonseedFermatSecond8039
import Erdos1052Z11FarThreeNonseedFermatSecond8147
import Erdos1052Z11FarThreeNonseedFermatSecond8291
import Erdos1052Z11FarThreeNonseedFermatSecond8389
import Erdos1052Z11FarThreeNonseedFermatSecond8543
import Erdos1052Z11FarThreeNonseedFermatSecond8887
import Erdos1052Z11FarThreeNonseedFermatSecond9137
import Erdos1052Z11FarThreeNonseedFermatSecond9281
import Erdos1052Z11FarThreeNonseedFermatSecond9341

namespace OMA.Erdos1052Z11FarThreeNonseedFermatSecond

open OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179 (elevenSeedFermatCheck)

def farThreeNonseedFermatSecond : List ℕ :=
  [6863, 7001, 7043, 7393, 7499, 7741, 7841,
   8039, 8147, 8291, 8389, 8543, 8887, 9137,
   9281, 9341]

theorem far_three_nonseed_fermat_second_of_mem {t : ℕ} (ht : t ∈ farThreeNonseedFermatSecond) :
    elevenSeedFermatCheck t := by
  simp only [farThreeNonseedFermatSecond, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_check_6863
  · exact fermat_check_7001
  · exact fermat_check_7043
  · exact fermat_check_7393
  · exact fermat_check_7499
  · exact fermat_check_7741
  · exact fermat_check_7841
  · exact fermat_check_8039
  · exact fermat_check_8147
  · exact fermat_check_8291
  · exact fermat_check_8389
  · exact fermat_check_8543
  · exact fermat_check_8887
  · exact fermat_check_9137
  · exact fermat_check_9281
  · exact fermat_check_9341

#print axioms far_three_nonseed_fermat_second_of_mem

end OMA.Erdos1052Z11FarThreeNonseedFermatSecond
