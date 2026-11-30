import Erdos1052Z11PrimeBinaryHalfAtFiveLarge
import Erdos1052Z11ShortElevenNonseedCases
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrimeBinaryHalfAllFiveLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeBinaryHalfFactors (core45_composite_binary_half_factors)
open OMA.Erdos1052Z11FourSophieBinaryBlocks (binary_seed_four_sophie_blocks)
open OMA.Erdos1052Z11SixLargeOfFourBinaryBlocks (large_count_of_binary_blocks_and_others)
open OMA.Erdos1052Z11ShortElevenNonseedCases (core45_three_large_nonseeds_short_eleven)
open OMA.Erdos1052Z11PrimeBinaryHalfAtFiveLarge (core45_prime_binary_half_at_five_large_high_eleven)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 9000
set_option exponentiation.threshold 1200

/-- At either short eleven exponent, a composite binary half-index needs
seven exterior primes above `10^45`. -/
theorem core45_seven_large_of_composite_binary_half_short_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386)
    (hComposite : ¬ (padicValNat 2 n / 2).Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 7 ≤ (T.filter fun p => 10 ^ 45 < p).card := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 18 → 7 ≤ (T.filter fun p => 10 ^ 45 < p).card
  intro hCount
  obtain ⟨N, hN, hNCard, hNInfo⟩ :=
    core45_three_large_nonseeds_short_eleven h hS hm4 he4 hb hCore heShort hCount
  obtain ⟨p, q, hm, _, hpOdd, hqOdd, hpLo, hqLo⟩ :=
    core45_composite_binary_half_factors h hS hm4 he4 hb hCore hComposite
  obtain ⟨D, hLen, hProd, hBig⟩ := binary_seed_four_sophie_blocks hpOdd hqOdd hpLo hqLo
  have hSeed : D.prod = (2 ^ padicValNat 2 n + 1) / 5 := by rw [hm, hProd]
  have hRaw : D.prod ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hSeed]
    exact Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  obtain ⟨hJoint, _⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hDvd : D.prod ∣ ∏ p ∈ T, p := by
    rw [hSeed]
    exact (dvd_mul_right _ _).trans hJoint
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hRest : (T \ N).card ≤ 15 := by
    rw [Finset.card_sdiff_of_subset hN, hNCard]
    change T.card - 3 ≤ 15
    exact Nat.sub_le_sub_right hCount 3
  have hNBlock (p : ℕ) (hp : p ∈ N) : 10 ^ 45 < p ∧ ¬ p ∣ D.prod :=
    ⟨(hNInfo p hp).1, fun hD => (hNInfo p hp).2.1 (hD.trans hRaw)⟩
  have hDBound (d : ℕ) (hd : d ∈ D) : ((10 : ℕ) ^ 45) ^ 15 < d :=
    (by decide +kernel : ((10 : ℕ) ^ 45) ^ 15 ≤ 10 ^ 751).trans_lt (hBig d hd)
  have hSeven := large_count_of_binary_blocks_and_others hPrime hN hRest hNBlock hDBound hDvd
  simpa only [hNCard, hLen] using hSeven

/-- A five-large profile at eighteen exteriors always has prime binary half-index. -/
theorem core45_prime_binary_half_at_five_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → (padicValNat 2 n / 2).Prime := by
  dsimp only
  intro hCount hGCount
  by_cases heLarge : 838 ≤ n.factorization 11
  · exact core45_prime_binary_half_at_five_large_high_eleven h hS hm4 he4 hb hCore
      heLarge hCount hGCount
  obtain ⟨_, _, heCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  have heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386 := by omega
  by_contra hComposite
  have hSeven := core45_seven_large_of_composite_binary_half_short_eleven h hS hm4 he4 hb hCore
    heShort hComposite hCount
  exact (by decide : ¬ 7 ≤ (5 : ℕ)) (hSeven.trans hGCount)

#print axioms core45_seven_large_of_composite_binary_half_short_eleven
#print axioms core45_prime_binary_half_at_five_large

end OMA.Erdos1052Z11PrimeBinaryHalfAllFiveLarge
