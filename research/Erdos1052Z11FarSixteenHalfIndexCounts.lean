import Erdos1052Z11SeedBlockBudget
import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11CoprimeBinaryHalfFactors
import Erdos1052Z11CoprimeElevenSeedBlockList
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSixteenHalfIndexCounts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases
  (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (core45_large_nonseed_of_small_nine_prefix)
open OMA.Erdos1052Z11SeedBlockBudget (seed_block_budget)
open OMA.Erdos1052Z11BinarySeedQuotientChain (binary_seed_quotient_chain)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain)
open OMA.Erdos1052Z11CoprimeBinaryHalfFactors (core45_coprime_binary_half_blocks)
open OMA.Erdos1052Z11CoprimeElevenSeedBlockList (coprime_eleven_seed_block_list)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

/-- The index has two coprime factors greater than one. -/
def HasCoprimeSplit (s : ℕ) : Prop :=
  ∃ a d : ℕ, 1 < a ∧ 1 < d ∧ a.Coprime d ∧ a * d = s

set_option exponentiation.threshold 265 in
private theorem nine_short_primes_product_le {U : Finset ℕ} (hCard : U.card = 9)
    (hSmall : ∀ p ∈ U, p < 180000000000000000000000000000) :
    (∏ p ∈ U, p) ≤ 10 ^ 264 := by
  calc
    (∏ p ∈ U, p) ≤ ∏ _ ∈ U, (180000000000000000000000000000 : ℕ) :=
      Finset.prod_le_prod' fun p hp => (hSmall p hp).le
    _ = 180000000000000000000000000000 ^ 9 := by simp [hCard]
    _ ≤ 10 ^ 264 := by decide +kernel

/-- At most six places outside the nine short primes can be occupied by
distinct blocks of the two seed quotients. -/
theorem core45_far_sixteen_seed_block_budget {n b : ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 10 ^ 264 < a) (hBLarge : ∀ b ∈ B, 10 ^ 264 < b) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → A.length + B.length ≤ 6 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 16 → _
  intro hCount
  obtain ⟨U, hU, hUCard, hSmall⟩ := far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent
  obtain ⟨r, hr, _, hrBinary, hrEleven⟩ :=
    core45_large_nonseed_of_small_nine_prefix h hS hm4 he4 hb hCore hCount hU hUCard hSmall
  have hUDvdBound := nine_short_primes_product_le hUCard hSmall
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hDiv := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  change (2 ^ m + 1) / 5 * ((1 + 11 ^ e) / 122) ∣ ∏ p ∈ T, p at hDiv
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hrA : ¬ r ∣ A.prod := fun hrA =>
    hrBinary ((hAProd ▸ hrA).trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hrB : ¬ r ∣ B.prod := fun hrB =>
    hrEleven ((hBProd ▸ hrB).trans (Nat.div_dvd_of_dvd h122))
  have hSlots := seed_block_budget hU hPrime hr hrA hrB
    (by rwa [hAProd, hBProd])
    (fun a ha => hUDvdBound.trans_lt (hALarge a ha))
    (fun b hb => hUDvdBound.trans_lt (hBLarge b hb))
  change U.card + A.length + B.length + 1 ≤ T.card at hSlots
  omega

/-- In either profile with neither close prime, sixteen exteriors bound the
joint multiplicity of the binary and eleven half-exponents. A nontrivial
coprime split uses one extra place for its seed. -/
theorem core45_far_sixteen_half_index_counts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    let k := s.primeFactorsList.length + t.primeFactorsList.length
    (P \ coreWith2179742219647188991 b).card ≤ 16 →
      k ≤ 6 ∧ (HasCoprimeSplit s → k ≤ 5) ∧ (HasCoprimeSplit t → k ≤ 5) ∧
      (HasCoprimeSplit s → HasCoprimeSplit t → k ≤ 4) ∧
      (k = 6 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        s = p ^ s.primeFactorsList.length ∧ t = q ^ t.primeFactorsList.length) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let t := e / 2
  let k := s.primeFactorsList.length + t.primeFactorsList.length
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 16 → k ≤ 6 ∧ (HasCoprimeSplit s → k ≤ 5) ∧
    (HasCoprimeSplit t → k ≤ 5) ∧ (HasCoprimeSplit s → HasCoprimeSplit t → k ≤ 4) ∧ _
  intro hCount
  have hm : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  change e = 382 ∨ e = 386 ∨ 838 ≤ e at heCases
  have he : 382 ≤ e := by omega
  have hs : 1 < s := by dsimp only [s]; omega
  have ht : 1 < t := by dsimp only [t]; omega
  have hsExp : 2 * s = m := by dsimp only [s, m]; omega
  have htExp : 2 * t = e := by dsimp only [t, e]; omega
  have hBinaryLow (p : ℕ) (hp : p.Prime) (hDiv : p ∣ s) : 2503 ≤ p :=
    core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hDiv
  have hElevenLow (p : ℕ) (hp : p.Prime) (hDiv : p ∣ t) : 191 ≤ p :=
    Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
      ⟨prod_eq_two_mul h, h.2⟩ hS he4 hm4 (core45_thirteen_not_dvd h hS hm4 he4 hb hCore) hp hDiv
  have hBinaryFactors (p : ℕ) (hp : p ∈ s.primeFactorsList) : Odd p ∧ 2503 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLow := hBinaryLow p hPrime (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLow⟩
  have hElevenFactors (p : ℕ) (hp : p ∈ t.primeFactorsList) : Odd p ∧ 191 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLow := hElevenLow p hPrime (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLow⟩
  obtain ⟨A, hALen, hALarge, hASeed⟩ := binary_seed_quotient_chain hBinaryFactors
  obtain ⟨B, hBLen, hBLarge, hBSeed⟩ := eleven_seed_quotient_chain hElevenFactors
  have hAProd : A.prod = X := by
    rw [Nat.prod_primeFactorsList (by omega : s ≠ 0), hsExp] at hASeed
    change A.prod = (2 ^ m + 1) / 5
    rw [hASeed, Nat.mul_div_cancel_left _ (by decide : 0 < (5 : ℕ))]
  have hBProd : B.prod = Y := by
    rw [Nat.prod_primeFactorsList (by omega : t ≠ 0), htExp] at hBSeed
    change B.prod = (1 + 11 ^ e) / 122
    rw [hBSeed, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  have hBinarySize : (10 : ℕ) ^ 264 < (10 ^ 107) ^ 14 := by decide +kernel
  have hElevenSize : (10 : ℕ) ^ 264 < 10 ^ 265 := by decide +kernel
  have hBudget {D E : List ℕ} (hD : D.prod = X) (hE : E.prod = Y)
      (hDL : ∀ d ∈ D, 10 ^ 264 < d) (hEL : ∀ e ∈ E, 10 ^ 264 < e) :
      D.length + E.length ≤ 6 :=
    core45_far_sixteen_seed_block_budget h hS hm4 he4 hb hCore hAbsent hD hE hDL hEL hCount
  have hAUse (a : ℕ) (ha : a ∈ A) : 10 ^ 264 < a := hBinarySize.trans (hALarge a ha)
  have hBUse (b : ℕ) (hb : b ∈ B) : 10 ^ 264 < b := hElevenSize.trans (hBLarge b hb)
  have hMixBinary (hSplit : HasCoprimeSplit s) :
      ∃ D : List ℕ, D.length = s.primeFactorsList.length + 1 ∧
        (∀ d ∈ D, 10 ^ 264 < d) ∧ D.prod = X := by
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨D, hLen, hLarge, hProd⟩ :=
      core45_coprime_binary_half_blocks h hS hm4 he4 hb hCore ha hd had hMul
    exact ⟨D, hLen, fun u hu => hBinarySize.trans (hLarge u hu), hProd⟩
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hNo2 : ¬ 2 ∣ Y := fun hDiv =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp
      (mem_of_prime_dvd_prime_product hPrime Nat.prime_two (hDiv.trans hYDiv))).1).1).1 rfl
  have hNo61 : ¬ 61 ∣ Y := by
    intro hDiv
    have h61T := mem_of_prime_dvd_prime_product hPrime (by decide : Nat.Prime 61) (hDiv.trans hYDiv)
    have h61C : ∀ b ∈ partners, 61 ∈ coreWith2179742219647188991 b := by decide +kernel
    exact (Finset.mem_sdiff.mp h61T).2 (h61C b hb)
  have hMixEleven (hSplit : HasCoprimeSplit t) :
      ∃ E : List ℕ, E.length = t.primeFactorsList.length + 1 ∧
        (∀ e ∈ E, 10 ^ 264 < e) ∧ E.prod = Y := by
    obtain ⟨a, d, ha, hd, had, hMul⟩ := hSplit
    obtain ⟨E, hLen, hLarge, hProd⟩ :=
      coprime_eleven_seed_block_list he4 ha hd had hMul hElevenLow hNo2 hNo61
    have hFactors := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : d ≠ 0)).length_eq
    rw [hMul, List.length_append] at hFactors
    exact ⟨E, by omega, fun u hu => hElevenSize.trans (hLarge u hu), hProd.symm⟩
  have hBase : k ≤ 6 := by
    simpa only [hALen, hBLen, k] using hBudget hAProd hBProd hAUse hBUse
  have hBin (hSplit : HasCoprimeSplit s) : k ≤ 5 := by
    obtain ⟨D, hLen, hLarge, hProd⟩ := hMixBinary hSplit
    have hSlots := hBudget hProd hBProd hLarge hBUse
    dsimp only [k]
    omega
  have hEleven (hSplit : HasCoprimeSplit t) : k ≤ 5 := by
    obtain ⟨E, hLen, hLarge, hProd⟩ := hMixEleven hSplit
    have hSlots := hBudget hAProd hProd hAUse hLarge
    dsimp only [k]
    omega
  refine ⟨hBase, hBin, hEleven, ?_, ?_⟩
  · intro hB hE
    obtain ⟨D, hDLen, hDUse, hDProd⟩ := hMixBinary hB
    obtain ⟨E, hELen, hEUse, hEProd⟩ := hMixEleven hE
    have hSlots := hBudget hDProd hEProd hDUse hEUse
    dsimp only [k]
    omega
  · intro hEq
    change k = 6 at hEq
    have hNotFive : ¬ k ≤ 5 := by rw [hEq]; decide
    obtain ⟨p, hp, hpPower⟩ :=
      prime_power_of_no_coprime_split hs (fun hSplit => hNotFive (hBin hSplit))
    obtain ⟨q, hq, hqPower⟩ :=
      prime_power_of_no_coprime_split ht (fun hSplit => hNotFive (hEleven hSplit))
    exact ⟨p, q, hp, hq, hpPower, hqPower⟩

end OMA.Erdos1052Z11FarSixteenHalfIndexCounts
