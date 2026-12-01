import Erdos1052Z11FarFiveLargeAtTwentyDenominators
import Erdos1052Z11NearSevenLargeElevenIndexCatalog

namespace OMA.Erdos1052Z11FarFiveLargeAtTwentyExponents

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFiveLargeAtTwentyDenominators
open OMA.Erdos1052Z11FiveLargeAtTwentyExponentBounds (core45_five_large_at_twenty_binary_lt)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog
  (nearSevenLargeElevenPrimeIndices core45_eleven_half_prime_mem_through_62317)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_eleven_half_prime_or_short_product)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 22000

/-- Three small mixed denominators rule out simultaneously having two
large nonbinary suppliers, two large Sophie factors, and a large binary seed power. -/
theorem core45_far_five_large_at_twenty_binary_bound {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 5 → padicValNat 2 n ≤ 39774 := by
  intro P T G hCount hG
  have hSProd :=
    (core45_far_five_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
  have hmHi := core45_five_large_at_twenty_binary_lt
    (M := 10 ^ 490) (scale := farFiveLargeDenominatorScale)
    (smallWeight := 1642) (largeWeight := 9128) (cut := 39777)
    h hS hm4 he4 hb hCore hCount hG hSProd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  omega

def farFiveLargeAtTwentyBinaryHalfIndices : List ℕ :=
  nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 19887)

def farFiveLargeAtTwentyElevenHalfIndices : Finset ℕ :=
  nearSevenLargeElevenPrimeIndices.filter (fun t => t ≤ 21109)

/-- The exponent bounds specialize both previously verified half-index catalogs. -/
theorem core45_far_five_large_at_twenty_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 5 →
      m ≤ 39774 ∧ e ≤ 42218 ∧ m / 2 ∈ farFiveLargeAtTwentyBinaryHalfIndices ∧
        (e / 2).Prime ∧ e / 2 ∈ farFiveLargeAtTwentyElevenHalfIndices := by
  intro P T G m e hCount hG
  have hm : m ≤ 39774 :=
    core45_far_five_large_at_twenty_binary_bound h hS hm4 he4 hb hCore hAbsent hCount hG
  have he : e ≤ 42218 :=
    (core45_far_five_large_at_twenty_mixed_exponent_bounds h hS hm4 he4 hb hCore hAbsent hCount hG).2
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (hm.trans (by decide))).1
  have ht : (e / 2).Prime := by
    rcases core45_eleven_half_prime_or_short_product h hS hm4 he4 hb hCore
      (show e / 2 < 419 * 191 by omega) with hPrime | h191 | hBoth | h193
    · exact hPrime
    · change e / 2 = 191 ^ 2 at h191
      omega
    · change e / 2 = 191 * 193 at hBoth
      omega
    · change e / 2 = 193 ^ 2 at h193
      omega
  have htMem := core45_eleven_half_prime_mem_through_62317 h hS hm4 he4 hb hCore ht
    (show e / 2 ≤ 62317 by omega)
  exact ⟨hm, he, List.mem_filter.mpr ⟨hsMem, decide_eq_true (by omega)⟩,
    ht, Finset.mem_filter.mpr ⟨htMem, by omega⟩⟩

#print axioms core45_far_five_large_at_twenty_binary_bound
#print axioms core45_far_five_large_at_twenty_exponents

end OMA.Erdos1052Z11FarFiveLargeAtTwentyExponents
