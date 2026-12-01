import Erdos1052Z11FarSmallSeedPlacesBelow1138
import Erdos1052Z11FarBinaryIndexAt1138
import Erdos1052Z11FarBinaryCatalogAt1138Successors
import Erdos1052Z11FarShortElevenComposite
import Erdos1052Z11BinaryHalf3041Obstruction

namespace OMA.Erdos1052Z11FarSixLargeMiddleElevenLowerBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallSeedPlacesBelow1138
  (FarRankedSeedShapeCheck far_seed_shape_check_through_1294
    core45_far_small_seed_places_of_catalog_checks)
open OMA.Erdos1052Z11FarSeedProductOrderThrough1294 (farSeedIndicesThrough1294)
open OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
  (binaryCatalogAt1138Halves far_binary_catalog_shape_not_dvd_at_1138)
open OMA.Erdos1052Z11FarBinaryIndexAt1138 (core45_far_binary_half_mem_at_1138)
open OMA.Erdos1052Z11Core45SixLargeMiddleElevenCases (core45_far_six_large_middle_eleven_cases)
open OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport (core45_six_large_early_small_binary_support)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914 (core45_eleven_small_factor_of_single_large_of_not_prime)
open OMA.Erdos1052Z11FarShortElevenComposite (far_short_eleven_seed_not_prime)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 5000

/-- The middle eleven window is empty in the distant profiles with six
large exteriors and at most twenty exteriors altogether. -/
theorem core45_far_six_large_eleven_ge_1198 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 1198 ≤ n.factorization 11 := by
  intro P T G hCount hG
  by_contra! heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Kx := S.filter (fun p => p ∣ X)
  let Ky := S.filter (fun p => p ∣ Y)
  obtain ⟨hB, hE, _, he⟩ := core45_far_six_large_middle_eleven_cases h hS hm4 he4 hb hCore
    hAbsent hCount hG heHi
  change e = 1138 at he
  have hs : s ∈ ([2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251] : List ℕ) :=
    core45_far_binary_half_mem_at_1138 h hS hm4 he4 hb hCore hAbsent hCount hG he
  have hsNe : s ≠ 3041 := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hsData : s.Prime ∧ 2503 ≤ s ∧ s < 52109 ∧
      s ∈ ({2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) ∧
      ((2, s) ∈ farSeedIndicesThrough1294 ∨ s ∈ binaryCatalogAt1138Halves) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs <;>
      rw [hs] <;> exact ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  obtain ⟨hsPrime, hsLo, hsHi, hsEarly, hsCases⟩ := hsData
  have hBinaryCheck : FarRankedSeedShapeCheck b 2 s := by
    rcases hsCases with hOld | hNew
    · exact far_seed_shape_check_through_1294 hb hOld
    · exact far_binary_catalog_shape_not_dvd_at_1138 hb hNew
  have hElevenCheck : FarRankedSeedShapeCheck b 11 (e / 2) :=
    far_seed_shape_check_through_1294 hb (by rw [he]; decide)
  have htPrime : (e / 2).Prime := by rw [he]; change Nat.Prime 569; norm_num
  have hPacked := (core45_far_small_seed_places_of_catalog_checks h hS hm4 he4 hb hCore hAbsent
    hsPrime hsLo hsHi htPrime (by omega : 191 ≤ e / 2) (by omega : e / 2 < 59244)
    hBinaryCheck hElevenCheck hCount hG).1.2
  change Ky.card + Kx.card ≤ 2 at hPacked
  have hKx : 2 ≤ Kx.card :=
    (core45_six_large_early_small_binary_support h hS hm4 he4 hb hCore hCount hG hB hsEarly).2 hsNe
  have hYComp : ¬ Y.Prime := by
    dsimp only [Y]
    rw [he]
    exact far_short_eleven_seed_not_prime (t := 569) (by decide)
  have hKy : 0 < Ky.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_of_not_prime h hS hm4 he4 hb hCore hE hYComp)
  omega

#print axioms core45_far_six_large_eleven_ge_1198

end OMA.Erdos1052Z11FarSixLargeMiddleElevenLowerBound
