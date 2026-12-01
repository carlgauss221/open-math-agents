import Erdos1052PrimeIndexCertificates
import Erdos1052Z11FarNineCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarCompositeElevenPrefixExclusion

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def compositeElevenIndices : List ℕ := [191 ^ 2, 191 * 193, 193 ^ 2]

private def nonzeroSeedResidue (p t : ℕ) : Bool :=
  decide ((1 + squarePower p 11 17 (2 * t)) % p ≠ 0)

private theorem composite_eleven_catalog_checked :
    farNinePrimeList.all (fun p => compositeElevenIndices.all (nonzeroSeedResidue p)) = true := by
  decide +kernel

/-- The far nine-prefix catalog has no divisor of the raw eleven seed at
the three composite half-indices. -/
theorem far_nine_eleven_composite_seed_exclusion {p t : ℕ}
    (hp : p ∈ farNinePrimeList) (ht : t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) :
    ¬ p ∣ 1 + 11 ^ (2 * t) := by
  have htMem : t ∈ compositeElevenIndices := by
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  have hExp : 2 * t < 2 ^ 17 := by
    rcases ht with rfl | rfl | rfl <;> decide +kernel
  have hRow := List.all_eq_true.mp composite_eleven_catalog_checked p hp
  have hCheck := List.all_eq_true.mp hRow t htMem
  have hNonzero : (1 + squarePower p 11 17 (2 * t)) % p ≠ 0 := of_decide_eq_true hCheck
  have hMod : (1 + squarePower p 11 17 (2 * t)) % p = (1 + 11 ^ (2 * t)) % p :=
    Nat.ModEq.add_left 1 (squarePower_modEq p 11 17 (2 * t) hExp)
  exact fun hDvd => hNonzero (hMod.trans (Nat.dvd_iff_mod_eq_zero.mp hDvd))

#print axioms far_nine_eleven_composite_seed_exclusion

end OMA.Erdos1052Z11FarCompositeElevenPrefixExclusion
