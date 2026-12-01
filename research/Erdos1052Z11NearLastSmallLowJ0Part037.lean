import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_57541523968884734_slice_0 :
    (((nearLastSmallParentProducts 57541523968884734).drop 0).take 475).all (checkLowParent 57541523968884734) = true := by
  decide +kernel

theorem parent_57541523968884734_slice_475 :
    (((nearLastSmallParentProducts 57541523968884734).drop 475).take 85).all (checkLowParent 57541523968884734) = true := by
  decide +kernel

theorem parent_57541523968884734_exhausted : (nearLastSmallParentProducts 57541523968884734).drop 560 = [] := by
  decide +kernel

theorem parent_115083047930683226_slice_0 :
    (((nearLastSmallParentProducts 115083047930683226).drop 0).take 475).all (checkLowParent 115083047930683226) = true := by
  decide +kernel

theorem parent_115083047930683226_slice_475 :
    (((nearLastSmallParentProducts 115083047930683226).drop 475).take 36).all (checkLowParent 115083047930683226) = true := by
  decide +kernel

theorem parent_115083047930683226_exhausted : (nearLastSmallParentProducts 115083047930683226).drop 511 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
