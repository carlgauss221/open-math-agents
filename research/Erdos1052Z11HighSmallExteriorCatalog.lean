import Erdos1052Z11HighSmallExteriorCatalogChecks

namespace OMA.Erdos1052Z11HighSmallExteriorCatalog

open OMA.Erdos1052Z11HighSmallExteriorShape (highSmallCoreMultipliers)

/-- Small exterior primes of binary successor weight at least 90 occur in the catalog. -/
theorem small_high_exterior_mem_catalog {p a j A : ℕ}
    (hPrime : p.Prime) (hpHi : p ≤ 10 ^ 45) (hpMod : p % 3 = 1)
    (ha : 90 ≤ a) (haHi : a ≤ 149) (hj : j ≤ 17) (hA : A ∈ highSmallCoreMultipliers)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ highSmallExteriorCatalog :=
  (small_high_exterior_mem_catalog_of_checks high_small_exterior_rows_checked
    hPrime hpHi hpMod ha haHi hj hA hEq).1

/-- A binary successor weight of at least 94 forces the smaller catalog. -/
theorem small_high_exterior_mem_catalog_at_least_94 {p a j A : ℕ}
    (hPrime : p.Prime) (hpHi : p ≤ 10 ^ 45) (hpMod : p % 3 = 1)
    (ha : 94 ≤ a) (haHi : a ≤ 149) (hj : j ≤ 17) (hA : A ∈ highSmallCoreMultipliers)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ highSmallExteriorCatalogAtLeast94 :=
  (small_high_exterior_mem_catalog_of_checks high_small_exterior_rows_checked
    hPrime hpHi hpMod ((by decide : 90 ≤ 94).trans ha) haHi hj hA hEq).2 ha

#print axioms small_high_exterior_mem_catalog
#print axioms small_high_exterior_mem_catalog_at_least_94

end OMA.Erdos1052Z11HighSmallExteriorCatalog
