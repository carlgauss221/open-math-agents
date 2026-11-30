import Erdos1052Z11NearSixteenTenSmallExteriors
import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11SeedBlockBudget
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenSeedBlockBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenTenSmallExteriors (near_sixteen_ten_small_exteriors)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11SeedBlockBudget (seed_block_budget)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

/-- Ten small exteriors and one prime dividing neither seed leave at most five
places for the distinct prime divisors of large seed blocks. -/
theorem core45_near_sixteen_seed_block_budget {n b c : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 10 ^ 266 < a) (hBLarge : ∀ b ∈ B, 10 ^ 266 < b) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → A.length + B.length ≤ 5 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let e := n.factorization 11
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨U, hU, hUCard, _, hUWeight, hUProd⟩ :=
    near_sixteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
  change U ⊆ T at hU
  have hTail : (T \ U).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 10
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmBudget : 379 + 843 + 6 * 630 < padicValNat 2 n :=
    (by decide : 379 + 843 + 6 * 630 < 5006).trans_le hmLo
  obtain ⟨r, hr, _, hrBinary, hrEleven, _⟩ :=
    nonseed_after_prefix_of_budget hP E hm4 he4 hb hCP hU hTail hUWeight hmBudget
      (by decide : 1 ≤ 630)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hDvd : A.prod * B.prod ∣ ∏ p ∈ T, p := by
    rw [hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd =>
    hrBinary ((hAProd ▸ hd).trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hrB : ¬ r ∣ B.prod := fun hd =>
    hrEleven ((hBProd ▸ hd).trans (Nat.div_dvd_of_dvd h122))
  have hSlots : U.card + A.length + B.length + 1 ≤ T.card :=
    seed_block_budget hU hPrime hr hrA hrB hDvd
      (fun a ha => hUProd.trans_lt (hALarge a ha))
      (fun b hb => hUProd.trans_lt (hBLarge b hb))
  omega

#print axioms core45_near_sixteen_seed_block_budget

end OMA.Erdos1052Z11NearSixteenSeedBlockBudget
