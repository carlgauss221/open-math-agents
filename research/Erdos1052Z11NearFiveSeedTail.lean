import Erdos1052Z11NearSixteenTenSmallExteriors
import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11SeedBlockBudget
import Erdos1052Z11SaturatedBlockOutsideFactors
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFiveSeedTail

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearSixteenTenSmallExteriors (near_sixteen_ten_small_exteriors)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SeedBlockBudget (seed_block_budget seed_blocks_cover_of_saturation)
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors (saturated_block_outside_factor)
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget

set_option maxRecDepth 15000
set_option maxHeartbeats 6600000
set_option exponentiation.threshold 1000

/-- Ten short primes leave five seed primes and a prime dividing neither seed.
Each of the five blocks has exactly one representative in that tail. -/
structure FiveSeedTail (T U : Finset ℕ) (m e r : ℕ) (A B : List ℕ) : Prop where
  prefix_subset : U ⊆ T
  prefix_card : U.card = 10
  prefix_lt : ∀ p ∈ U, p < 10 ^ 39
  prefix_prod : (∏ p ∈ U, p) ≤ 10 ^ 266
  nonseed_mem : r ∈ T \ U
  tail_card : (T \ U).card = 6
  nonseed_weight : m - 1227 ≤ padicValNat 2 (r + 1)
  nonseed_not_binary : ¬ r ∣ 2 ^ m + 1
  nonseed_not_eleven : ¬ r ∣ 1 + 11 ^ e
  seed_primes_dvd : ∀ p ∈ T.erase r \ U, p ∣ A.prod * B.prod
  block_support : ∀ a ∈ A ++ B, ∃ p ∈ T.erase r \ U,
    p ∣ a ∧ a ∣ p * (∏ q ∈ U, q) ∧ ∀ q ∈ T.erase r \ U, q ∣ a → q = p

/-- The five-block partition fixes the support of every block and bounds the
binary valuation of the remaining prime's successor. -/
theorem core45_near_five_seed_tail {n b c : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 10 ^ 266 < a) (hBLarge : ∀ a ∈ B, 10 ^ 266 < a)
    (hLen : A.length + B.length = 5) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U r, FiveSeedTail T U (padicValNat 2 n) (n.factorization 11) r A B := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨U, hU, hUCard, hUSmall, hUWeight, hUProd⟩ :=
    near_sixteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
  change U ⊆ T at hU
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTailCard : (T \ U).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 10
  obtain ⟨r, hrOut, _, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (k := 6) (L := 630) hP hBalance hm4 he4 hb hCP
      hU hTailCard hUWeight
      ((by decide : 379 + 843 + 6 * 630 < 5006).trans_le hmLo) (by decide)
  change r ∈ T \ U at hrOut
  obtain ⟨hrT, hrU⟩ := Finset.mem_sdiff.mp hrOut
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hXDiv : (2 ^ m + 1) / 5 ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : (1 + 11 ^ e) / 122 ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hd => hrNoX ((hAProd ▸ hd).trans hXDiv)
  have hrB : ¬ r ∣ B.prod := fun hd => hrNoY ((hBProd ▸ hd).trans hYDiv)
  have hProdDiv : A.prod * B.prod ∣ ∏ p ∈ T, p := by
    rw [hAProd, hBProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hAUse (a : ℕ) (ha : a ∈ A) : (∏ p ∈ U, p) < a :=
    hUProd.trans_lt (hALarge a ha)
  have hBUse (a : ℕ) (ha : a ∈ B) : (∏ p ∈ U, p) < a :=
    hUProd.trans_lt (hBLarge a ha)
  have hSlots := seed_block_budget hU hPrime hrOut hrA hrB hProdDiv hAUse hBUse
  change U.card + A.length + B.length + 1 ≤ T.card at hSlots
  have hExact : U.card + A.length + B.length + 1 = T.card := by omega
  have hSeed := seed_blocks_cover_of_saturation hU hPrime hrOut hrA hrB hProdDiv hAUse hBUse hExact.ge
  let S := T.erase r
  let R := S \ U
  have hUS : U ⊆ S := Finset.subset_erase.mpr ⟨hU, hrU⟩
  have hErase : S.card + 1 = T.card := Finset.card_erase_add_one hrT
  have hRCard : R.card = 5 := by
    have hRC := Finset.card_sdiff_add_card_eq_card hUS
    change R.card + U.card = S.card at hRC
    omega
  have hSCard : (S \ U).card = (A ++ B).length := by rw [List.length_append, hLen]; exact hRCard
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hSDiv : (A ++ B).prod ∣ ∏ p ∈ S, p := by
    rw [List.prod_append]
    have hCoprime : (A.prod * B.prod).Coprime r :=
      ((hPrime r hrT).coprime_iff_not_dvd.mpr (fun hd =>
        ((hPrime r hrT).dvd_mul.mp hd).elim hrA hrB)).symm
    apply hCoprime.dvd_of_dvd_mul_left
    rw [show S = T.erase r from rfl, Finset.mul_prod_erase T (fun p : ℕ => p) hrT]
    exact hProdDiv
  have hSeedWeight (p : ℕ) (hp : p ∈ R) : w p = 1 := by
    have hpT := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1
    obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hpT).1
    rcases hpPrime.dvd_mul.mp (hSeed p hp) with hpA | hpB
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        ((hAProd ▸ hpA).trans hXDiv)
    · have hd : p ∣ 11 ^ e + 1 := by
        simpa only [Nat.add_comm] using ((hBProd ▸ hpB).trans hYDiv)
      exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0) hd
  have hSumR : (∑ p ∈ R, w p) = 5 := by
    calc
      _ = ∑ _p ∈ R, (1 : ℕ) := Finset.sum_congr rfl hSeedWeight
      _ = 5 := by simp [hRCard]
  have hVal := exterior_binary_weight hP hBalance hm4 he4 hb hCP
  change m = (∑ p ∈ T, w p) + 379 at hVal
  rw [← Finset.sum_erase_add T w hrT] at hVal
  change m = (∑ p ∈ S, w p) + w r + 379 at hVal
  rw [← Finset.sum_sdiff hUS] at hVal
  change m = (∑ p ∈ R, w p) + (∑ p ∈ U, w p) + w r + 379 at hVal
  rw [hSumR] at hVal
  have hrWeight : m - 1227 ≤ w r := by
    change (∑ p ∈ U, w p) ≤ 843 at hUWeight
    omega
  have hAppend (a : ℕ) (ha : a ∈ A ++ B) : (∏ p ∈ U, p) < a :=
    (List.mem_append.mp ha).elim (hAUse a) (hBUse a)
  have hCard : (T \ U).card = 6 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    omega
  exact ⟨U, r, hU, hUCard, hUSmall, hUProd, hrOut, hCard, hrWeight,
    hrNoX, hrNoY, hSeed, fun _ ha =>
      saturated_block_outside_factor hUS hSPrime hSCard hSDiv hAppend ha⟩

#print axioms FiveSeedTail
#print axioms core45_near_five_seed_tail

end OMA.Erdos1052Z11NearFiveSeedTail
