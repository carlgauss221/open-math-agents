import Erdos1052Z11FarThreeNonseedFermatFirst5393
import Erdos1052Z11FarThreeNonseedFermatFirst5651
import Erdos1052Z11FarThreeNonseedFermatFirst5807
import Erdos1052Z11FarThreeNonseedFermatFirst5839
import Erdos1052Z11FarThreeNonseedFermatFirst5867
import Erdos1052Z11FarThreeNonseedFermatFirst5897
import Erdos1052Z11FarThreeNonseedFermatFirst6091
import Erdos1052Z11FarThreeNonseedFermatFirst6173
import Erdos1052Z11FarThreeNonseedFermatFirst6199
import Erdos1052Z11FarThreeNonseedFermatFirst6271
import Erdos1052Z11FarThreeNonseedFermatFirst6301
import Erdos1052Z11FarThreeNonseedFermatFirst6311
import Erdos1052Z11FarThreeNonseedFermatFirst6481
import Erdos1052Z11FarThreeNonseedFermatFirst6547
import Erdos1052Z11FarThreeNonseedFermatFirst6563
import Erdos1052Z11FarThreeNonseedFermatFirst6709
import Erdos1052Z11FarThreeNonseedFermatFirst6827

namespace OMA.Erdos1052Z11FarThreeNonseedFermatFirst

open OMA.Erdos1052Z11ElevenSeedCompositenessThrough10179 (elevenSeedFermatCheck)

def farThreeNonseedFermatFirst : List ℕ :=
  [5393, 5651, 5807, 5839, 5867, 5897, 6091,
   6173, 6199, 6271, 6301, 6311, 6481, 6547,
   6563, 6709, 6827]

theorem far_three_nonseed_fermat_first_of_mem {t : ℕ} (ht : t ∈ farThreeNonseedFermatFirst) :
    elevenSeedFermatCheck t := by
  simp only [farThreeNonseedFermatFirst, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_check_5393
  · exact fermat_check_5651
  · exact fermat_check_5807
  · exact fermat_check_5839
  · exact fermat_check_5867
  · exact fermat_check_5897
  · exact fermat_check_6091
  · exact fermat_check_6173
  · exact fermat_check_6199
  · exact fermat_check_6271
  · exact fermat_check_6301
  · exact fermat_check_6311
  · exact fermat_check_6481
  · exact fermat_check_6547
  · exact fermat_check_6563
  · exact fermat_check_6709
  · exact fermat_check_6827

#print axioms far_three_nonseed_fermat_first_of_mem

end OMA.Erdos1052Z11FarThreeNonseedFermatFirst
