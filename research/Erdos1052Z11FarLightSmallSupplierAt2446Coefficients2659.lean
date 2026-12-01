import Erdos1052Z11FarLightSmallSupplierAt2446Coverage

namespace OMA.Erdos1052Z11FarLightSmallSupplierAt2446

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

theorem light_coefficient_catalogue_2659 : lightCoefficientCatalogueCheck 2659 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarLightSmallSupplierAt2446
