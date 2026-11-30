import Erdos1052Z11NearFourBlocksFiveLarge
import Erdos1052Z11NearEffectiveTailCap
import Erdos1052Z11NearElevenSmallOfGap
import Erdos1052Z11NearFourSeedTail
import Erdos1052Z11SixteenExteriorPrimes

namespace OMA.Erdos1052Z11NearFourBlocksElevenPrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourBlocksFiveLarge (core45_near_four_blocks_five_large)
open OMA.Erdos1052Z11NearEffectiveTailCap (near_sixteen_effective_tail_cap_of_five_large)
open OMA.Erdos1052Z11NearFourteenElevenSmall (near_ten_small_with_ninth_gap_of_tail_cap)
open OMA.Erdos1052Z11SixteenExteriorPrimes (near_fourteen_gap_profiles_checked)
open OMA.Erdos1052Z11NearElevenSmallOfGap (core45_extend_ten_prefix_at_sixteen)
open OMA.Erdos1052Z11NearFourSeedTail (NearFourSeedTail core45_near_four_seed_tail_of_eleven_small)

/-- Five large exterior primes bring the close profile into the existing
catalogue. The ninth-prime gap then gives the eleventh small exterior. -/
theorem core45_near_eleven_small_of_five_large {n b c : ℕ} {H : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → H ⊆ T → H.card = 5 → (∀ p ∈ H, 10 ^ 64 ≤ p) →
      ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 10 ^ 72) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ U, p) ≤ 10 ^ 337 := by
  dsimp only
  intro hCount hH hHCard hHBig
  obtain ⟨hDP, hTail⟩ := near_sixteen_effective_tail_cap_of_five_large
    h hS hm4 he4 hb hCore hc hcD he382 hCount hH hHCard hHBig
  obtain ⟨U, hU, hCard, hSmall, hVal, hProd, hGap⟩ :=
    near_ten_small_with_ninth_gap_of_tail_cap h hS hm4 he4 hb hCore hc hcD
      (near_fourteen_gap_profiles_checked (n := n) hb hc) hCount hDP hTail
  exact core45_extend_ten_prefix_at_sixteen h hS hm4 he4 hb hCore he382
    hCount hU hCard hSmall hVal hProd hGap

/-- Four seed blocks supply the large exteriors needed by the short prefix. -/
theorem core45_near_four_blocks_eleven_small {n b c : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 5 * 10 ^ 395 < a) (hBLarge : ∀ a ∈ B, 5 * 10 ^ 395 < a)
    (hLen : A.length + B.length = 4) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, U.card = 11 ∧ (∀ p ∈ U, p < 10 ^ 72) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 1083 ∧ (∏ p ∈ U, p) ≤ 10 ^ 337 := by
  dsimp only
  intro hCount
  obtain ⟨H, hH, hHCard, hHBig⟩ := core45_near_four_blocks_five_large
    h hS hm4 he4 hb hCore hc hcD he382 hAProd hBProd hALarge hBLarge hLen hCount
  exact core45_near_eleven_small_of_five_large h hS hm4 he4 hb hCore hc hcD he382
    hCount hH hHCard hHBig

/-- The four seed representatives and the nonseed exhaust the five primes
outside the short prefix in the close profile. -/
theorem core45_near_four_seed_tail_at_sixteen {n b c : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 5 * 10 ^ 395 < a) (hBLarge : ∀ a ∈ B, 5 * 10 ^ 395 < a)
    (hLen : A.length + B.length = 4) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U r, NearFourSeedTail T U (padicValNat 2 n) (n.factorization 11) r A B := by
  dsimp only
  intro hCount
  exact core45_near_four_seed_tail_of_eleven_small h hS hm4 he4 hb hCore
    hAProd hBProd hALarge hBLarge hLen hCount
    (core45_near_four_blocks_eleven_small h hS hm4 he4 hb hCore hc hcD he382
      hAProd hBProd hALarge hBLarge hLen hCount)

#print axioms core45_near_eleven_small_of_five_large
#print axioms core45_near_four_blocks_eleven_small
#print axioms core45_near_four_seed_tail_at_sixteen

end OMA.Erdos1052Z11NearFourBlocksElevenPrefix
