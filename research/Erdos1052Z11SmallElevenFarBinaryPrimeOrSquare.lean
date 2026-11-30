import Erdos1052Z11SaturatedBinaryRequiresLargeEleven
import Erdos1052Z11CompositeBinaryHalfBlocks
import Erdos1052Z11LargeBinaryBlockExclusion
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallElevenFarBinaryPrimeOrSquare

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarNineSmallExteriors (far_nine_small_exteriors)
open OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen (core45_binary_half_factor_count_at_fourteen)
open OMA.Erdos1052Z11CoprimeBinaryHalfFactors
  (core45_coprime_binary_half_extra_prime core45_coprime_binary_half_factor_count_at_fourteen)
open OMA.Erdos1052Z11SaturatedBinaryRequiresLargeEleven
  (core45_full_binary_family_requires_eleven_source
    core45_saturated_binary_factor_count_requires_large_eleven_exponent)
open OMA.Erdos1052Z11CompositeBinaryHalfBlocks (composite_binary_half_has_two_large_blocks)
open OMA.Erdos1052Z11LargeBinaryBlockExclusion (binary_seed_too_small_of_large_coprime_blocks)
open private binary_prefix_budget from Erdos1052Z11LargeNonseedAtFourteen
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 1300

/-- In the far profiles with a small eleven exponent, the binary half-exponent
is prime or a prime square in the fourteen-exterior window. -/
theorem core45_small_eleven_far_binary_half_prime_or_square {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (he382 : 382 ≤ n.factorization 11) (heUpper : n.factorization 11 ≤ 1071) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := padicValNat 2 n / 2
    T.card ≤ 14 → s.Prime ∨ ∃ p : ℕ, p.Prime ∧ s = p ^ 2 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let s := m / 2
  let k := s.primeFactorsList.length
  let X := (2 ^ m + 1) / 5
  change T.card ≤ 14 → s.Prime ∨ _
  intro hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have impossible_relation (hRel : m ≤ 1256 + 7 * (n.factorization 11 / 2)) : False := by
    omega
  have hMax : k ≤ 3 :=
    (core45_binary_half_factor_count_at_fourteen h hS hm4 he4 hb hCore he382 hCount).2 hAbsent
  have hNotThree : k ≠ 3 := fun hk =>
    impossible_relation
      (core45_saturated_binary_factor_count_requires_large_eleven_exponent
        h hS hm4 he4 hb hCore he382 hCount (Or.inr ⟨hAbsent, hk⟩)).1
  have hs : 1 < s := by dsimp [s]; omega
  have hNoSplit : ¬ ∃ a d : ℕ, 1 < a ∧ 1 < d ∧ a.Coprime d ∧ a * d = s := by
    rintro ⟨a, d, ha, hd, had, hMul⟩
    have hSum : k = a.primeFactorsList.length + d.primeFactorsList.length := by
      dsimp [k]
      rw [← hMul]
      simpa only [List.length_append] using
        (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : d ≠ 0)).length_eq
    have hALen : 0 < a.primeFactorsList.length := List.length_pos_iff.mpr
      ((Nat.primeFactorsList_ne_nil a).mpr ha)
    have hDLen : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr
      ((Nat.primeFactorsList_ne_nil d).mpr hd)
    have hkTwo : k = 2 := by omega
    have hNotPrime : ¬ s.Prime := by
      intro hPrime
      have hOne : k = 1 := by simp only [k, Nat.primeFactorsList_prime hPrime, List.length_singleton]
      omega
    have hLower (p : ℕ) (hp : p.Prime) (hDiv : p ∣ m / 2) : 2503 ≤ p :=
      core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hDiv
    obtain ⟨A, B, hBlocks, hA, hB⟩ :=
      composite_binary_half_has_two_large_blocks hm4 hmLo hLower hNotPrime
    change X = A * B at hBlocks
    have hX : X ∣ ∏ p ∈ T, p :=
      (dvd_mul_right _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
    have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
      (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
    have hCoprime := coprime_of_mul_dvd_prime_product hPrime (hBlocks ▸ hX)
    have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
    have hExclude (p : ℕ) (hp : p.Prime) (hLarge : 2 ^ (m - 1256) ≤ p) : ¬ p ∣ 2 ^ m + 1 :=
      binary_seed_too_small_of_large_coprime_blocks (by omega : 1256 ≤ m) (by omega : 0 < m)
        hCoprime (hBlocks ▸ hXDiv) hA hB hp hLarge
    obtain ⟨V, hV, hVCard, hVFact⟩ :=
      core45_coprime_binary_half_extra_prime h hS hm4 he4 hb hCore ha hd had hMul hCount
    have hVThree : V.card = 3 := by
      change V.card = k + 1 at hVCard
      omega
    have hPrefix := binary_prefix_budget (k := 97)
      (far_nine_small_exteriors h hS hm4 he4 hb hCore hAbsent) (by decide) (by decide +kernel)
    obtain ⟨_, _, _, _, _, _, _, hRel⟩ :=
      core45_full_binary_family_requires_eleven_source (d := 9) (A := 873)
        h hS hm4 he4 hb hCore he382 (by rw [hVThree]) (by rw [hVThree]) hExclude
        hCount hV hVFact hPrefix
    exact impossible_relation hRel
  obtain ⟨p, hp, hPow⟩ := prime_power_of_no_coprime_split hs hNoSplit
  have hkPos : 0 < k := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil s).mpr hs)
  have hk : k = 1 ∨ k = 2 := by omega
  change s = p ^ k at hPow
  rcases hk with hkOne | hkTwo
  · left
    rw [hPow, hkOne, pow_one]
    exact hp
  · right
    refine ⟨p, hp, ?_⟩
    change s = p ^ 2
    simpa only [hkTwo] using hPow

end OMA.Erdos1052Z11SmallElevenFarBinaryPrimeOrSquare
