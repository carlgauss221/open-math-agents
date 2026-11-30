import Erdos1052Z11ElevenBlocksAtFourteen
import Erdos1052Z11CoprimeElevenSeedBlocks
import Erdos1052Z11NearFourteenTenSmallExteriors
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11CoprimeBinaryHalfFactors
import Erdos1052Z11NearFourteenBinaryHalfPrime
import Erdos1052Z11FarFourteenImpossible
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourteenElevenHalfCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11NearFourteenTenSmallExteriors (near_fourteen_ten_small_exteriors)
open OMA.Erdos1052Z11ElevenBlocksAtFourteen
  (core45_eleven_blocks_at_most_two core45_eleven_half_factor_count_of_ten_small_exteriors)
open OMA.Erdos1052Z11CoprimeElevenSeedBlocks (coprime_eleven_seed_blocks)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors
open private mem_of_prime_dvd_prime_product from Erdos1052Z11ExteriorSeedQuotients

set_option maxRecDepth 13000
set_option maxHeartbeats 4000000

-- The lower bound on the prime indices uses CataP97's verified exponent split
-- at eb0bde43b0321b0ede8caf776a3489119f22c305, as in #635299.

/-- In each close-prime fourteen-exterior profile, the eleven half-exponent
has at most two prime factors with multiplicity and is prime or a prime square. -/
theorem near_fourteen_eleven_half_cases {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := n.factorization 11 / 2
    T.card ≤ 14 → s.primeFactorsList.length ≤ 2 ∧
      (s.Prime ∨ ∃ p : ℕ, p.Prime ∧ 191 ≤ p ∧ s = p ^ 2) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let e := n.factorization 11
  let s := e / 2
  let k := s.primeFactorsList.length
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 14 → k ≤ 2 ∧ _
  intro hCount
  have hLow (p : ℕ) (hp : p.Prime) (hd : p ∣ s) : 191 ≤ p :=
    Erdos1052ElevenExponentExclusions.eleven_half_prime_dvd_ge_191
      ⟨prod_eq_two_mul h, h.2⟩ hS he4 hm4 (core45_thirteen_not_dvd h hS hm4 he4 hb hCore) hp hd
  obtain ⟨U, hU, hUCard, hUSmall, _, hUProd⟩ :=
    near_fourteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
  have hK : k ≤ 2 :=
    core45_eleven_half_factor_count_of_ten_small_exteriors h hS hm4 he4 hb hCore he382
      hLow hCount hU hUCard hUSmall hUProd
  have hs : 1 < s := by dsimp only [s, e]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s, e]; omega)
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  have hNo2 : ¬ 2 ∣ Y := by
    intro h2
    have h2T := mem_of_prime_dvd_prime_product hPrime Nat.prime_two (h2.trans hYDiv)
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2T).1).1).1 rfl
  have hNo61 : ¬ 61 ∣ Y := by
    intro h61
    have h61T := mem_of_prime_dvd_prime_product hPrime (by decide : Nat.Prime 61) (h61.trans hYDiv)
    have h61C : ∀ b ∈ partners, 61 ∈ coreWith2179742219647188991 b := by decide +kernel
    exact (Finset.mem_sdiff.mp h61T).2 (h61C b hb)
  have hLarge {d : ℕ} (hd : 1 < d) (hdS : d ∣ s) : 191 ≤ d := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    exact (hLow p hp (hpd.trans hdS)).trans (Nat.le_of_dvd (by omega) hpd)
  have hNoSplit : ¬ ∃ a d : ℕ, 1 < a ∧ 1 < d ∧ a.Coprime d ∧ a * d = s := by
    rintro ⟨a, d, ha, hd, had, hMul⟩
    have haDiv : a ∣ s := hMul ▸ dvd_mul_right a d
    have hdDiv : d ∣ s := hMul ▸ dvd_mul_left d a
    have hExp : 2 * (a * d) = e := by rw [hMul]; dsimp only [s, e]; omega
    have hNo2' : ¬ 2 ∣ (1 + 11 ^ (2 * (a * d))) / 122 := by rwa [hExp]
    have hNo61' : ¬ 61 ∣ (1 + 11 ^ (2 * (a * d))) / 122 := by rwa [hExp]
    obtain ⟨A, B, D, hBlocks, hA, hB, hD⟩ :=
      coprime_eleven_seed_blocks (hsOdd.of_dvd_nat haDiv) (hsOdd.of_dvd_nat hdDiv)
        (hLarge ha haDiv) (hLarge hd hdDiv) had hNo2' hNo61'
    rw [hExp] at hBlocks
    have hBlockProd : ([A,B,D] : List ℕ).prod = Y := by
      change _ = (1 + 11 ^ e) / 122
      simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hBlocks.symm
    have hBlockLarge (p : ℕ) (hp : p ∈ [A,B,D]) : 10 ^ 265 < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hCap := core45_eleven_blocks_at_most_two h hS hm4 he4 hb hCore he382
      hCount hU hUCard hUSmall hUProd hBlockProd hBlockLarge
    have hImpossible : 3 ≤ 2 := hCap
    omega
  obtain ⟨p, hp, hPower⟩ := prime_power_of_no_coprime_split hs hNoSplit
  have hkPos : 0 < k := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil s).mpr hs)
  have hk : k = 1 ∨ k = 2 := by omega
  change s = p ^ k at hPower
  refine ⟨hK, ?_⟩
  change s.Prime ∨ _
  rcases hk with hOne | hTwo
  · left
    rw [hPower, hOne, pow_one]
    exact hp
  · have hSquare : s = p ^ 2 := by simpa only [hTwo] using hPower
    exact Or.inr ⟨p, hp, hLow p hp (hSquare ▸ dvd_pow_self p (by decide)), hSquare⟩

/-- The original fourteen exterior places can occur only with a close prime
and the restricted half-exponents. -/
theorem core45_fourteen_half_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := n.factorization 11 / 2
    T.card ≤ 14 → (∃ c ∈ closePrimes, c ∣ n) ∧ (padicValNat 2 n / 2).Prime ∧
      (s.Prime ∨ ∃ p : ℕ, p.Prime ∧ 191 ≤ p ∧ s = p ^ 2) := by
  dsimp only
  intro hCount
  obtain ⟨_, _, hCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  have he382 : 382 ≤ n.factorization 11 := by
    rcases hCases with hSmall | hSmall | hLarge <;> omega
  have hNear : ∃ c ∈ closePrimes, c ∣ n := by
    by_contra hNo
    have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hDvd => hNo ⟨c, hc, hDvd⟩
    have hLarge := OMA.Erdos1052Z11FarFourteenImpossible.far_sixteen_exterior_primes
      h hS hm4 he4 hb hCore hAbsent he382
    omega
  obtain ⟨c, hc, hcD⟩ := hNear
  exact ⟨⟨c, hc, hcD⟩,
    OMA.Erdos1052Z11NearFourteenBinaryHalfPrime.near_fourteen_binary_half_prime
      h hS hm4 he4 hb hCore hc hcD he382 hCount,
    (near_fourteen_eleven_half_cases h hS hm4 he4 hb hCore hc hcD he382 hCount).2⟩

end OMA.Erdos1052Z11NearFourteenElevenHalfCases
