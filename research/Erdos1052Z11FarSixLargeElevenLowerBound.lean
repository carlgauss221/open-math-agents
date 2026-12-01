import Erdos1052Z11FarSmallSeedPlacesBelow1138
import Erdos1052Z11Core45ShortElevenIsolatedLink
import Erdos1052Z11Core45SixLargeShortElevenCases
import Erdos1052Z11SixLargeEarlySmallBinarySupport
import Erdos1052Z11Core45ElevenSmallFactorThrough914

namespace OMA.Erdos1052Z11FarSixLargeElevenLowerBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallSeedPlacesBelow1138 (core45_far_small_seed_places_below_1138)
open OMA.Erdos1052Z11Core45ShortElevenIsolatedLink (core45_six_large_short_eleven_isolated_link)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11SixLargeEarlySmallBinarySupport (core45_six_large_early_small_binary_support)
open OMA.Erdos1052Z11Core45ElevenSmallFactorThrough914
  (core45_eleven_small_factor_of_single_large_at_838_842_898_914)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- In either distant core with at most twenty exteriors, six large
exteriors force an eleven exponent of at least 1138. -/
theorem core45_far_six_large_eleven_ge_1138 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → 1138 ≤ n.factorization 11 := by
  intro P T G hCount hG
  by_contra! heHi
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Kx := S.filter (fun p => p ∣ X)
  let Ky := S.filter (fun p => p ∣ Y)
  obtain ⟨hB, hE, _, heCases⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  have hs : m / 2 = 2657 ∨ m / 2 = 2659 :=
    (core45_six_large_short_eleven_isolated_link h hS hm4 he4 hb hCore hCount hG heHi).2 hAbsent
  have hsMem : m / 2 ∈ ({2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) := by
    rcases hs with ht | ht <;> rw [ht] <;> decide
  have hKx : 2 ≤ Kx.card :=
    (core45_six_large_early_small_binary_support h hS hm4 he4 hb hCore hCount hG hB hsMem).2 (by omega)
  have hKy : 0 < Ky.card := Finset.card_pos.mpr
    (core45_eleven_small_factor_of_single_large_at_838_842_898_914 h hS hm4 he4 hb hCore hE heCases)
  have hCap : Ky.card + Kx.card ≤ 2 :=
    (core45_far_small_seed_places_below_1138 h hS hm4 he4 hb hCore hAbsent hCount hG hs heCases).2
  omega

#print axioms core45_far_six_large_eleven_ge_1138

end OMA.Erdos1052Z11FarSixLargeElevenLowerBound
