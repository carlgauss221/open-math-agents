import Erdos1052Z11FarCloseTwoSmallSeedsAt2362
import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11SingleLargeNonseedAt2362AtTwenty
import Erdos1052Z11ElevenSeedDivisorResiduesAt2446

namespace OMA.Erdos1052Z11FarElevenSemiprimeAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarCloseTwoSmallSeedsAt2362 (core45_far_single_small_binary_seed_at_2362)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty (core45_single_large_nonseed_at_2362_at_twenty)
open OMA.Erdos1052Z11ElevenSeedDivisorResiduesAt2446 (core45_eleven_seed_divisor_mod_of_prime_half)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

/-- In either far profile, the normalized eleven seed at exponent 2362
is the product of two large primes, one of which supplies the unique large nonseed. -/
theorem core45_far_eleven_seed_semiprime_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ r y d, N = {r} ∧ y ∈ G ∧ d ∈ G ∧ y ≠ d ∧ r < y ∧ r ∣ y + 1 ∧
        Y = y * d ∧ y.Prime ∧ d.Prime ∧ 10 ^ 45 < d ∧ d % 4724 = 1 := by
  intro P T G m e N Y hCount hG hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let B := G.filter (fun p => p ∣ X)
  let E := G.filter (fun p => p ∣ Y)
  have hNoSmall : ∀ p ∈ S, ¬ p ∣ Y :=
    (core45_far_single_small_binary_seed_at_2362
      h hS hm4 he4 hb hCore hAbsent he hCount hG hOne).2.2
  have hCases := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hECard : E.card = 2 := by omega
  obtain ⟨r, hrOnly, _, y, hyG, hry, hrDvd, hyY⟩ :=
    core45_single_large_nonseed_at_2362_at_twenty h hS hm4 he4 hb hCore he hCount hG hOne
  have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hyG, hyY⟩
  have hEraseCard : (E.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyE, hECard]
  obtain ⟨d, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  have hdErase : d ∈ E.erase y := hErase.symm ▸ Finset.mem_singleton_self d
  have hdy : d ≠ y := Finset.ne_of_mem_erase hdErase
  obtain ⟨hdG, hdY⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hdErase)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hYDivides : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hSupport : T.filter (fun p => p ∣ Y) = E := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
      have hpBig : 10 ^ 45 < p := by
        by_contra! hpSmall
        exact hNoSmall p (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩) hpY
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpBig⟩, hpY⟩
    · intro hp
      obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpG).1, hpY⟩
  have hYProduct := prime_divisor_filter_product_eq hPrime hYDivides
  rw [hSupport] at hYProduct
  have hYEq : Y = y * d := calc
    Y = ∏ p ∈ E, p := hYProduct.symm
    _ = y * (∏ p ∈ E.erase y, p) := (Finset.mul_prod_erase E (fun p => p) hyE).symm
    _ = y * d := by rw [hErase, Finset.prod_singleton]
  have he' : n.factorization 11 = 2 * (1181 : ℕ) := he
  have hdRaw : d ∣ (1 + 11 ^ (2 * 1181)) / 122 := by simpa only [Y, e, he'] using hdY
  have hdFullMod : d % (12 * 1181) = 1 :=
    core45_eleven_seed_divisor_mod_of_prime_half h hS hm4 he4 hb hCore he'
      (by decide +kernel) (by decide) (by decide) hdRaw
  have hdCongr : d ≡ 1 [MOD 3 * 4724] := hdFullMod
  have hdMod : d % 4724 = 1 := hdCongr.of_mul_left 3
  exact ⟨r, y, d, hrOnly, hyG, hdG, hdy.symm, hry, hrDvd, hYEq,
    hPrime y (Finset.mem_filter.mp hyG).1, hPrime d (Finset.mem_filter.mp hdG).1,
    (Finset.mem_filter.mp hdG).2, hdMod⟩

#print axioms core45_far_eleven_seed_semiprime_at_2362

end OMA.Erdos1052Z11FarElevenSemiprimeAt2362
