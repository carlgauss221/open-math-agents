import Erdos1052Z11FarThreeNonseedShapeClosure
import Erdos1052Z11FarThreeNonseedHighShapeFirstCoreChecks
import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalogChecks
import Erdos1052Z11FarThreeNonseedHighShapeSecondCoreChecks
import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalogChecks

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapes

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTransfer
open OMA.Erdos1052Z11FarThreeNonseedShapeClosure
open OMA.Erdos1052Z11FarThreeNonseedElevenCatalog (farThreeNonseedElevenHalves)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

private theorem core_shapes_checked {b : ℕ} (hb : b ∈ partners) :
    highElevenCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true := by
  rw [highElevenCoreShapeCheck, ← high_shape_core_inputs_eq hb, ← high_shape_free_inputs_eq hb]
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl
  · exact high_shape_first_core_checked
  · exact high_shape_second_core_checked

private theorem catalog_shapes_checked {b : ℕ} (hb : b ∈ partners) :
    highElevenCatalogShapeCheck b farNinePrimeList = true := by
  rw [highElevenCatalogShapeCheck, ← high_shape_catalog_inputs_eq, ← high_shape_free_inputs_eq hb]
  have hCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases hCases with rfl | rfl
  · exact high_shape_first_catalog_checked
  · exact high_shape_second_catalog_checked

/-- A lone large eleven factor is impossible at every half-index in the checked catalog. -/
theorem core45_far_single_large_eleven_false_of_high_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → E.card = 1 → (e / 2).Prime → e / 2 ∈ farThreeNonseedElevenHalves → False :=
  core45_far_single_large_eleven_false_of_catalog_and_shape_checks h hS hm4 he4 hb hCore hAbsent
    (core_shapes_checked hb) (catalog_shapes_checked hb)

/-- The far profile with three large exterior primes outside both seeds is impossible. -/
theorem core45_far_three_nonseed_false {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 → False :=
  core45_far_three_nonseed_false_of_small_shape_checks h hS hm4 he4 hb hCore hAbsent
    (core_shapes_checked hb) (catalog_shapes_checked hb)

/-- In the far upper-binary window, at most two large exterior primes lie outside both seeds. -/
theorem core45_far_at_most_two_large_nonseeds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card ≤ 2 :=
  core45_far_at_most_two_large_nonseeds_of_shape_checks h hS hm4 he4 hb hCore hAbsent
    (core_shapes_checked hb) (catalog_shapes_checked hb)

#print axioms core45_far_single_large_eleven_false_of_high_catalog
#print axioms core45_far_three_nonseed_false
#print axioms core45_far_at_most_two_large_nonseeds

end OMA.Erdos1052Z11FarThreeNonseedHighShapes
