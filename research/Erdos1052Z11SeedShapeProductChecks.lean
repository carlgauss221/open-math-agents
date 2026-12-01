import Erdos1052Z11SeedShapeFamilies
import Erdos1052Z11SeedShapeObstructionsAt2894

namespace OMA.Erdos1052Z11SeedShapeProductChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11SeedShapeObstructionsAt2894 (FarSeedShapeChecks NearSeedShapeChecks)
open OMA.Erdos1052Z11ElevenSeedShapesThrough10179

/-- The three far shape products are coprime to the seed product. -/
structure FarSeedShapeProductChecks (seedProduct : ℕ) : Prop where
  core : ∀ b ∈ partners, (farCoreShapeProduct b).Coprime seedProduct
  one : farOneShapeProduct.Coprime seedProduct
  two : farTwoShapeProduct.Coprime seedProduct

/-- Coprimality also holds for the extra shape products in the near profile. -/
structure SeedShapeProductChecks (seedProduct : ℕ) : Prop where
  far : FarSeedShapeProductChecks seedProduct
  nearCore : nearCoreShapeProduct.Coprime seedProduct
  nearOne : ∀ i < 8, (nearOneShapeProduct i).Coprime seedProduct
  nearExtraTwo : nearExtraTwoShapeProduct.Coprime seedProduct

private theorem raw_shape_not_dvd {raw denom normalized seedProduct shapeProduct x : ℕ}
    (hNorm : raw = denom * normalized)
    (hDenomPos : 0 < denom) (hDenomCap : denom ≤ 122)
    (hSeed : normalized ∣ seedProduct)
    (hCoprime : shapeProduct.Coprime seedProduct) (hxDvd : x ∣ shapeProduct)
    (hLo : 58922351164924629223 ≤ x) : ¬ x ∣ raw := by
  intro hDvd
  rw [hNorm] at hDvd
  have hxNormalized := (hCoprime.coprime_dvd_left hxDvd).coprime_dvd_right hSeed
  have hxDenom := Nat.le_of_dvd hDenomPos (hxNormalized.dvd_of_dvd_mul_right hDvd)
  omega

/-- The far products rule out divisibility of the raw seed for all three
shapes, including composite shapes. -/
theorem far_seed_shape_checks_of_products {a t denom normalized seedProduct : ℕ}
    (hChecks : FarSeedShapeProductChecks seedProduct)
    (hNorm : a ^ (2 * t) + 1 = denom * normalized)
    (hDenomPos : 0 < denom) (hDenomCap : denom ≤ 122)
    (hSeed : normalized ∣ seedProduct) : FarSeedShapeChecks a t := by
  refine ⟨?_, ?_, ?_⟩
  · intro b j M x hb hM hj hLo hHi _ hEq
    exact raw_shape_not_dvd hNorm hDenomPos hDenomCap hSeed (hChecks.core b hb)
      (far_core_shape_dvd_product hb hM hj hLo hHi hEq) hLo
  · intro d M j x hd hM hj hProd hLo hHi _ hEq
    exact raw_shape_not_dvd hNorm hDenomPos hDenomCap hSeed hChecks.one
      (far_one_shape_dvd_product hd hM hj hProd hLo hHi hEq) hLo
  · intro d f j x hd hf hNe hj hProd hLo hHi _ hEq
    exact raw_shape_not_dvd hNorm hDenomPos hDenomCap hSeed hChecks.two
      (far_two_shape_dvd_product hd hf hNe hj hProd hLo hHi hEq) hLo

/-- The checked products cover the near successor shapes, including the
two-factor shapes already covered by the far product. -/
theorem near_seed_shape_checks_of_products {a t denom normalized seedProduct : ℕ}
    (hChecks : SeedShapeProductChecks seedProduct)
    (hNorm : a ^ (2 * t) + 1 = denom * normalized)
    (hDenomPos : 0 < denom) (hDenomCap : denom ≤ 122)
    (hSeed : normalized ∣ seedProduct) : NearSeedShapeChecks a t := by
  refine ⟨?_, ?_, ?_⟩
  · intro b c j x F hb hc hF hCard hj hLo hHi _ hEq
    exact raw_shape_not_dvd hNorm hDenomPos hDenomCap hSeed hChecks.nearCore
      (near_core_shape_dvd_product hb hc hF hCard hj hLo hHi hEq) hLo
  · intro b c d j x F hb hc hd hF hCard hj hProd hLo hHi _ hEq
    obtain ⟨i, hi, hxDvd⟩ := near_one_shape_dvd_product hb hc hd hF hCard hj hProd hLo hHi hEq
    exact raw_shape_not_dvd hNorm hDenomPos hDenomCap hSeed (hChecks.nearOne i hi) hxDvd hLo
  · intro d f j x hd hf hNe hj hProd hLo hHi _ hEq
    rcases near_two_shape_dvd_product hd hf hNe hj hProd hLo hHi hEq with hFar | hNear
    · exact raw_shape_not_dvd hNorm hDenomPos hDenomCap hSeed hChecks.far.two hFar hLo
    · exact raw_shape_not_dvd hNorm hDenomPos hDenomCap hSeed hChecks.nearExtraTwo hNear hLo

#print axioms far_seed_shape_checks_of_products
#print axioms near_seed_shape_checks_of_products

end OMA.Erdos1052Z11SeedShapeProductChecks
