import Erdos1052Z11FarThreeNonseedElevenComposite
import Erdos1052Z11FarThreeNonseedHighShapeTransfer

namespace OMA.Erdos1052Z11FarThreeNonseedShapeClosure

open scoped BigOperators

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarThreeNonseedElevenCatalog (core45_far_eleven_catalog_of_three_large_nonseeds farThreeNonseedElevenHalves)
open OMA.Erdos1052Z11FarThreeNonseedElevenComposite (core45_far_three_nonseed_eleven_seed_composite)
open OMA.Erdos1052Z11FarThreeNonseedElevenCap (core45_far_eleven_le_18878_of_three_large_nonseeds)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTransfer
  (highElevenCoreShapeCheck highElevenCatalogShapeCheck high_eleven_shape_not_dvd_of_shape_checks)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarShortElevenSeedShapes
  (core45_far_small_eleven_seed_shape_with_prime_predecessor)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11FarCloseTwoBinaryMiddleWindow (core45_far_three_large_binary_of_26530_le)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_eleven_support_pos)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

/-- A lone large eleven factor is impossible at every half-index in the checked catalog. -/
theorem core45_far_single_large_eleven_false_of_catalog_and_shape_checks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hCoreCheck : highElevenCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalogCheck : highElevenCatalogShapeCheck b farNinePrimeList = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → E.card = 1 → (e / 2).Prime → e / 2 ∈ farThreeNonseedElevenHalves → False := by
  intro P T G e E hCount hE htPrime ht
  change e % 4 = 2 at he4
  let t := e / 2
  have htEq : 2 * t = e := by dsimp only [t]; omega
  have htRange : 4129 ≤ t ∧ t ≤ 9439 := of_decide_eq_true (List.mem_filter.mp ht).2
  let Y := (1 + 11 ^ e) / 122
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hComposite : ¬ Y.Prime :=
    (core45_far_three_nonseed_eleven_seed_composite h hS hm4 he4 hb hCore ht).2
  obtain ⟨y, hyE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
  have hyG := (Finset.mem_filter.mp hyE).1
  have hyT := (Finset.mem_filter.mp hyG).1
  have hyP := (Finset.mem_sdiff.mp hyT).1
  have hyPrime : y.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hyP))
  obtain ⟨_, _, hY, hRaw, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hyE
  let A := S.filter (fun p => p ∣ Y)
  change Y = (∏ p ∈ A, p) * y at hY
  have hNonempty : A.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.prod_empty, one_mul] at hY
    exact hComposite (hY.symm ▸ hyPrime)
  obtain ⟨q, hq⟩ := hNonempty
  obtain ⟨hqS, hqY⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqFloor, hqCap, hqOrder, hqShape⟩ :=
    core45_far_small_eleven_seed_shape_with_prime_predecessor h hS hm4 he4 hb hCore hAbsent
      htPrime (by change 191 ≤ t; omega) (by change t < 59244; omega) hCount hqS hqY
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    have hScaled := congrArg (fun v : ℕ => 122 * v) hY
    rw [← mul_assoc] at hScaled
    exact hScaled.trans hRaw.symm
  have hqRaw : q ∣ 1 + 11 ^ (2 * t) := by
    rw [htEq, ← hSeed]
    exact hqY.trans (dvd_mul_left Y 122)
  exact high_eleven_shape_not_dvd_of_shape_checks hCoreCheck hCatalogCheck ht
    hqFloor hqCap hqOrder hqShape hqRaw

/-- Verified shape checks exclude the three-nonseed support profile. -/
theorem core45_far_three_nonseed_false_of_small_shape_checks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hCoreCheck : highElevenCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalogCheck : highElevenCatalogShapeCheck b farNinePrimeList = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → B.card = 3 → E.card = 1 → N.card = 3 → False := by
  intro P T G m e B E N hCount hm hB hE hN
  have ht :=
    (core45_far_eleven_catalog_of_three_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN).1
  have htPrime :=
    (core45_far_eleven_le_18878_of_three_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN).2.2
  exact core45_far_single_large_eleven_false_of_catalog_and_shape_checks h hS hm4 he4 hb hCore hAbsent
    hCoreCheck hCatalogCheck hCount hE htPrime ht

/-- In the upper binary window at most two large exterior primes lie
outside both seeds. -/
theorem core45_far_at_most_two_large_nonseeds_of_shape_checks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hCoreCheck : highElevenCoreShapeCheck b (farSmallBinaryCoreMultiplierList b) = true)
    (hCatalogCheck : highElevenCatalogShapeCheck b farNinePrimeList = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 26530 ≤ m → N.card ≤ 2 := by
  intro P T G m e N hCount hm
  by_contra! hLarge
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := by
    have hpT := (Finset.mem_filter.mp hp).1
    have hpP := (Finset.mem_sdiff.mp hpT).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrime hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hCounts := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCounts
  change G.card = B.card + E.card + N.card at hCounts
  have hSeven : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hBinary : 3 ≤ B.card :=
    core45_far_three_large_binary_of_26530_le h hS hm4 he4 hb hCore hAbsent hCount hm
  have hEleven : 0 < E.card :=
    core45_far_eleven_support_pos h hS hm4 he4 hb hCore hAbsent hCount
  exact core45_far_three_nonseed_false_of_small_shape_checks h hS hm4 he4 hb hCore hAbsent
    hCoreCheck hCatalogCheck hCount hm (show B.card = 3 by omega)
    (show E.card = 1 by omega) (show N.card = 3 by omega)

#print axioms core45_far_single_large_eleven_false_of_catalog_and_shape_checks
#print axioms core45_far_three_nonseed_false_of_small_shape_checks
#print axioms core45_far_at_most_two_large_nonseeds_of_shape_checks

end OMA.Erdos1052Z11FarThreeNonseedShapeClosure
