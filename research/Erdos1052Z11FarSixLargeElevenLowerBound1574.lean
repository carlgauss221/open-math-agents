import Erdos1052Z11FarSixLargeMiddleBinaryCatalog
import Erdos1052Z11FarSmallSeedPlacesBelow1138
import Erdos1052Z11FarBinaryCatalogAt1138Successors

namespace OMA.Erdos1052Z11FarSixLargeElevenLowerBound1574

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11FarSixLargeTwentyElevenThrough1294 (core45_far_six_large_twenty_eleven_cases_below1574)
open OMA.Erdos1052Z11FarSixLargeMiddleBinaryCatalog
  (farMiddleBinaryHalves farMiddleElevenPairs core45_far_six_large_middle_binary_pairs)
open OMA.Erdos1052Z11FarSixLargeEarlySmallSeedWeight (core45_far_six_large_early_seed_counts_and_small_weight)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11FarSmallSeedPlacesBelow1138
  (FarRankedSeedShapeCheck far_seed_shape_check_through_1294 core45_far_small_seed_places_of_catalog_checks)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294 (farSeedIndicesThrough1294)
open OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
  (binaryCatalogAt1138Halves far_binary_catalog_shape_not_dvd_at_1138)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

private theorem middle_binary_index_data {s : ℕ} (hs : s ∈ farMiddleBinaryHalves) :
    s.Prime ∧ 2503 ≤ s ∧ s < 52109 ∧ s ∈ binaryHalvesThrough1294 ∧
      ((2, s) ∈ farSeedIndicesThrough1294 ∨ s ∈ binaryCatalogAt1138Halves) := by
  simp only [farMiddleBinaryHalves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide, by decide, by decide, by decide⟩

/-- In a distant profile with six large exteriors and a total of at most
twenty, the eleven exponent is at least 1574. -/
theorem core45_far_six_large_eleven_ge_1574 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 1574 ≤ n.factorization 11 := by
  intro P T G hCount hG
  by_contra! heHi
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Kx := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let Ky := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  have hPairs : (e,s) ∈ farMiddleElevenPairs :=
    core45_far_six_large_middle_binary_pairs h hS hm4 he4 hb hCore hAbsent hCount hG heHi
  have hs : s ∈ farMiddleBinaryHalves := by
    obtain ⟨i, _, hRows⟩ := List.mem_flatMap.mp hPairs
    obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hRows
    have hjEq : j = s := congrArg Prod.snd hEq
    exact hjEq ▸ hj
  obtain ⟨hsPrime, hsLo, hsHi, hsCatalog, hsCases⟩ := middle_binary_index_data hs
  have hBin : FarRankedSeedShapeCheck b 2 s := by
    rcases hsCases with hEarly | hLater
    · exact far_seed_shape_check_through_1294 hb hEarly
    · exact far_binary_catalog_shape_not_dvd_at_1138 hb hLater
  have he : e = 1214 ∨ e = 1294 :=
    (core45_far_six_large_twenty_eleven_cases_below1574 h hS hm4 he4 hb hCore hAbsent hCount hG heHi).1
  have htData : t.Prime ∧ 191 ≤ t ∧ t < 59244 ∧ (11,t) ∈ farSeedIndicesThrough1294 := by
    dsimp only [t]
    rcases he with hEq | hEq <;> rw [hEq] <;> exact ⟨by norm_num, by decide, by decide, by decide⟩
  obtain ⟨htPrime, htLo, htHi, htCatalog⟩ := htData
  have hEleven : FarRankedSeedShapeCheck b 11 t := far_seed_shape_check_through_1294 hb htCatalog
  have hPlaces := (core45_far_small_seed_places_of_catalog_checks
    h hS hm4 he4 hb hCore hAbsent hsPrime hsLo hsHi htPrime htLo htHi hBin hEleven hCount hG).1.2
  change Ky.card + Kx.card ≤ 2 at hPlaces
  obtain ⟨hKx, hKy, _⟩ := core45_far_six_large_early_seed_counts_and_small_weight
    h hS hm4 he4 hb hCore hAbsent hCount hG heHi hsCatalog
  change 2 ≤ Kx.card at hKx
  change 1 ≤ Ky.card at hKy
  omega

#print axioms core45_far_six_large_eleven_ge_1574

end OMA.Erdos1052Z11FarSixLargeElevenLowerBound1574
