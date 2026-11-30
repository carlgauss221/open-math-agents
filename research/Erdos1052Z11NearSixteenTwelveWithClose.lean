import Erdos1052Z11NearSixteenTwelveShort
import Erdos1052Z11NearExteriorGapData
import Erdos1052Z11LeastPrimeCandidatesAfterCore45
import Erdos1052Z11UniqueSource46137211
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenTwelveWithClose

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearSixteenTwelveShort (core45_near_twelve_short_at_sixteen)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- Both close primes have the same two successor valuations. -/
theorem close_prime_bounds {c : ℕ} (hc : c ∈ closePrimes) :
    10 ^ 19 ≤ c ∧ c ≤ 40937834332561810274 ∧
      padicValNat 2 (c + 1) = 30 ∧ padicValNat 11 (c + 1) = 1 := by
  have hCheck : ∀ c ∈ closePrimes, 10 ^ 19 ≤ c ∧ c ≤ 40937834332561810274 ∧
      padicValNat 2 (c + 1) = 30 ∧ padicValNat 11 (c + 1) = 1 := by decide +kernel
  exact hCheck c hc

/-- The close primes cannot divide either seed in the even-exponent profile. -/
theorem close_prime_not_dvd_even_seed {c m e : ℕ} (hc : c ∈ closePrimes)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) :
    (¬ c ∣ 2 ^ m + 1) ∧ (¬ c ∣ 1 + 11 ^ e) := by
  have hResidue : ∀ c ∈ closePrimes, c % 4 = 3 := by decide +kernel
  have hPrime := prime_of_mem_closePrimes hc
  refine ⟨no_even_seed_of_mod_four hPrime (hResidue c hc) (by omega), ?_⟩
  rw [Nat.add_comm]
  exact no_even_seed_of_mod_four hPrime (hResidue c hc) (by omega)

set_option exponentiation.threshold 872 in
/-- A short twelve-prime prefix can include the close prime, with the other
eleven primes having a smaller product budget. -/
theorem core45_near_twelve_short_with_close {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → ∃ U ⊆ T, c ∈ U ∧ U.card = 12 ∧ (∀ p ∈ U, p < 10 ^ 535) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2891 ∧
      (∑ p ∈ U, padicValNat 11 (p + 1)) ≤ 841 ∧ (∏ p ∈ U, p) ≤ 10 ^ 872 ∧
      (∏ p ∈ U.erase c, p) ≤ 10 ^ 853 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨U, hU, hCard, hSmall, hVal2, hVal11, hProd⟩ :=
    core45_near_twelve_short_at_sixteen h hS hm4 he4 hb hCore hc hcD hCount
  change U ⊆ T at hU
  obtain ⟨hcLo, hcHi, hcVal2, hcVal11⟩ := close_prime_bounds hc
  have hAdjoin : ∃ V ⊆ T, c ∈ V ∧ V.card = 12 ∧ (∀ p ∈ V, p < 10 ^ 535) ∧
      (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 2891 ∧
      (∑ p ∈ V, padicValNat 11 (p + 1)) ≤ 841 ∧ (∏ p ∈ V, p) ≤ 10 ^ 872 := by
    by_cases hcU : c ∈ U
    · exact ⟨U, hU, hcU, hCard, hSmall, hVal2.trans (by decide), hVal11.trans (by decide), hProd⟩
    obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
    obtain ⟨hcOut, hc2, hc11⟩ := near_core_data hb hc
    have hcP : c ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩,
        by simpa using hc11⟩
    have hReplace : ∃ q ∈ U, c ≤ q := by
      by_contra! hAll
      have hSubset : U ⊆ closePrimes := by
        intro q hq
        obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp (hU hq)
        exact (floor_and_cases_of_balance hP E hm4 he4 hb hCP q hqP hqOut).2
          ((hAll q hq).le.trans hcHi)
      have hSmallCard := Finset.card_le_card hSubset
      rw [hCard, show closePrimes.card = 2 from by decide] at hSmallCard
      omega
    obtain ⟨q, hqU, hcLe⟩ := hReplace
    have hcFresh : c ∉ U.erase q := fun hMem => hcU (Finset.mem_of_mem_erase hMem)
    refine ⟨insert c (U.erase q), Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hcP, hcOut⟩)
      ((Finset.erase_subset q U).trans hU), Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hcFresh, Finset.card_erase_add_one hqU, hCard]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hcHi.trans_lt (by decide +kernel)
      · exact hSmall p (Finset.mem_of_mem_erase hp)
    · rw [Finset.sum_insert hcFresh, hcVal2]
      have hDrop := Finset.add_sum_erase U (fun p => padicValNat 2 (p + 1)) hqU
      omega
    · rw [Finset.sum_insert hcFresh, hcVal11]
      have hDrop := Finset.add_sum_erase U (fun p => padicValNat 11 (p + 1)) hqU
      omega
    · rw [Finset.prod_insert hcFresh]
      exact (Nat.mul_le_mul_right _ hcLe).trans ((Finset.mul_prod_erase U id hqU).le.trans hProd)
  obtain ⟨V, hV, hcV, hVCard, hVSmall, hVVal2, hVVal11, hVProd⟩ := hAdjoin
  refine ⟨V, hV, hcV, hVCard, hVSmall, hVVal2, hVVal11, hVProd, ?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < (10 : ℕ) ^ 19)
  calc
    _ ≤ c * ∏ p ∈ V.erase c, p := Nat.mul_le_mul_right _ hcLo
    _ = ∏ p ∈ V, p := Finset.mul_prod_erase V id hcV
    _ ≤ 10 ^ 872 := hVProd
    _ = 10 ^ 19 * 10 ^ 853 := by rw [← pow_add]

#print axioms close_prime_bounds
#print axioms close_prime_not_dvd_even_seed
#print axioms core45_near_twelve_short_with_close

end OMA.Erdos1052Z11NearSixteenTwelveWithClose
