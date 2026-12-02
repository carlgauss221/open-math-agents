import Erdos1052Z11NearNineLargePrimeElevenAtTwenty
import Erdos1052Z11EightLargeElevenPowerBound
import Erdos1052Z11CompositeElevenHalfAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNineLargePrimeElevenCap

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNineLargePrimeElevenAtTwenty (core45_near_nine_large_eleven_half_prime_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenPowerBound (core45_eleven_power_bound_of_large_count)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_near_small_product_of_nine_large_at_twenty)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenExponentExclusions (ProductPerfect eleven_half_prime_dvd_ge_191)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 250000

/-- A prime normalized eleven seed is itself large, and its half-index
has a smaller upper bound in the close nine-large profile. -/
theorem core45_near_nine_large_prime_eleven_seed_half_le_124933 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 9 → Y.Prime →
      Y ∈ G ∧ t.Prime ∧ 191 ≤ t ∧ t ≤ 124933 := by
  intro P T G e t Y hCount hNine hY
  have htPrime : t.Prime := core45_near_nine_large_eleven_half_prime_at_twenty
    h hS hm4 he4 hb hCore hc hcD hCount hNine
  have hProduct : ProductPerfect n := ⟨prod_eq_two_mul h,h.2⟩
  have htLo : 191 ≤ t := eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4
    (core45_thirteen_not_dvd h hS hm4 he4 hb hCore) htPrime (dvd_refl _)
  have hYBig : 10 ^ 45 < Y := by
    change 10 ^ 45 + 1 ≤ (1 + 11 ^ e) / 122
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    exact (by decide +kernel : (10 ^ 45 + 1) * 122 ≤ 1 + (11 : ℕ) ^ 382).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by dsimp only [t] at htLo; omega)) 1)
  have hYDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y ((2 ^ padicValNat 2 n + 1) / 5)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  obtain ⟨p,hpT,hpDvd⟩ := (Prime.dvd_finsetProd_iff hY.prime _).mp hYDvd
  have hYG : Y ∈ G := Finset.mem_filter.mpr
    ⟨((Nat.prime_dvd_prime_iff_eq hY (hPrimeT p hpT)).mp hpDvd).symm ▸ hpT,hYBig⟩
  let E := G.filter (fun q => q ∣ Y)
  have hE : E = {Y} := by
    ext q
    simp only [E, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hqG,hqd⟩
      exact (Nat.prime_dvd_prime_iff_eq (hPrimeT q (Finset.mem_of_mem_filter _ hqG)) hY).mp hqd
    · rintro rfl
      exact ⟨hYG,dvd_refl _⟩
  have hCountE : E.card = 1 := by rw [hE,Finset.card_singleton]
  let L : ℕ := 4095 * 10 ^ 504
  have hSmall := core45_near_small_product_of_nine_large_at_twenty
    h hS hm4 he4 hb hCore hc hcD hCount hNine
  have hScale : 2 * (2 ^ (10 + 1) - 1) * (10 ^ 194 * 10 ^ 310) < L := by decide +kernel
  have hPower := core45_eleven_power_bound_of_large_count (r := 10) (L := L)
    h hS hm4 he4 hb hCore (show G.card + 1 = 10 by omega) (show 1 ≤ E.card by omega) hSmall hScale
  change 11 ^ e ≤ 122 * 10 ^ 310 * L ^ (2 ^ 10 - 2 ^ (10 - E.card)) at hPower
  rw [hCountE] at hPower
  have hCut : (122 : ℕ) * 10 ^ 310 * L ^ (2 ^ 10 - 2 ^ (10 - 1)) < 11 ^ 249870 := by decide +kernel
  have heLt : e < 249870 := by
    by_contra! he
    exact (hPower.trans_lt hCut).not_ge (Nat.pow_le_pow_right (by decide) he)
  change e % 4 = 2 at he4
  exact ⟨hYG,htPrime,htLo,by dsimp only [t]; omega⟩

#print axioms core45_near_nine_large_prime_eleven_seed_half_le_124933

end OMA.Erdos1052Z11NearNineLargePrimeElevenCap
