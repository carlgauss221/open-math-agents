import Erdos1052Z11NearSixteenTenSmallExteriors
import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11FiveBlocksLargeFactors
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourBlocksFiveLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11NearSixteenTenSmallExteriors (near_sixteen_ten_small_exteriors)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11FiveBlocksLargeFactors (seed_blocks_force_large_factors)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option exponentiation.threshold 1000 in
/-- Four large blocks and the prime dividing neither seed give five
exterior primes at least `10^64` in a near profile. -/
theorem core45_near_four_blocks_five_large {n b c : ℕ} {A B : List ℕ}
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
    T.card ≤ 16 → ∃ H ⊆ T, H.card = 5 ∧ ∀ p ∈ H, 10 ^ 64 ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let e := n.factorization 11
  let K : ℕ := 10 ^ 64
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
  obtain ⟨r, hr, hrWeight, hrNoBinary, hrNoEleven, _⟩ :=
    nonseed_after_prefix_of_budget hP E hm4 he4 hb hCP hU hTail hUWeight hmBudget
      (by decide : 1 ≤ 630)
  change r ∈ T \ U at hr
  have hrBig : K < r :=
    lower_of_two_pow_dvd (k := 631) (by decide +kernel) (two_pow_dvd_of_binary_weight hrWeight)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hr
  let S := T.erase r
  have hUS : U ⊆ S := Finset.subset_erase.mpr ⟨hU, hrU⟩
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hOut : (S \ U).card ≤ 5 := by
    have hCard := Finset.card_sdiff_add_card_eq_card hUS
    have hErase : S.card + 1 = T.card := Finset.card_erase_add_one hrT
    omega
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd =>
    hrNoBinary ((hAProd ▸ hd).trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hrB : ¬ r ∣ B.prod := fun hd =>
    hrNoEleven ((hBProd ▸ hd).trans (Nat.div_dvd_of_dvd h122))
  have hSDiv : (A ++ B).prod ∣ ∏ p ∈ S, p := by
    rw [List.prod_append]
    have hCoprime : (A.prod * B.prod).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hd =>
        ((hPrime r hrT).dvd_mul.mp hd).elim hrA hrB)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT,
      hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hProduct : (∏ p ∈ U, p) * K ^ 2 ≤ 5 * 10 ^ 395 :=
    (Nat.mul_le_mul_right _ hUProd).trans (by decide +kernel)
  have hLarge (d : ℕ) (hd : d ∈ A ++ B) : (∏ p ∈ U, p) * K ^ 2 < d :=
    hProduct.trans_lt ((List.mem_append.mp hd).elim (hALarge d) (hBLarge d))
  obtain ⟨H, hH, hHCard, hHBig⟩ := seed_blocks_force_large_factors (K := K) (k := 4) (n := 5)
    hUS hSPrime hOut (by simp only [List.length_append, hLen, le_refl]) (by decide) hSDiv hLarge
  have hrH : r ∉ H := fun hp => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hH hp)).1).1 rfl
  have hHSub : H ⊆ T := fun p hp => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hH hp)).1
  refine ⟨insert r H, Finset.insert_subset hrT hHSub, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hrH, hHCard]
  · intro p hp
    exact (Finset.mem_insert.mp hp).elim (fun heq => heq ▸ hrBig.le)
      (fun hMem => (hHBig p hMem).le)

#print axioms core45_near_four_blocks_five_large

end OMA.Erdos1052Z11NearFourBlocksFiveLarge
