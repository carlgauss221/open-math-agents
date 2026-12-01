import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_39937402117646_slice_1425 :
    (((nearLastSmallParentProducts 39937402117646).drop 1425).take 29).all (checkLowParent 39937402117646) = true := by
  decide +kernel

theorem parent_39937402117646_exhausted : (nearLastSmallParentProducts 39937402117646).drop 1454 = [] := by
  decide +kernel

theorem parent_475549784866574_slice_0 :
    (((nearLastSmallParentProducts 475549784866574).drop 0).take 475).all (checkLowParent 475549784866574) = true := by
  decide +kernel

theorem parent_475549784866574_slice_475 :
    (((nearLastSmallParentProducts 475549784866574).drop 475).take 475).all (checkLowParent 475549784866574) = true := by
  decide +kernel

theorem parent_475549784866574_slice_950 :
    (((nearLastSmallParentProducts 475549784866574).drop 950).take 95).all (checkLowParent 475549784866574) = true := by
  decide +kernel

theorem parent_475549784866574_exhausted : (nearLastSmallParentProducts 475549784866574).drop 1045 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
