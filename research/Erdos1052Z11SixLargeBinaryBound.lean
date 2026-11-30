import Erdos1052Z11SixLargeHighElevenBinaryBound
import Erdos1052Z11SixLargeShortElevenBinaryBound

namespace OMA.Erdos1052Z11SixLargeBinaryBound

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11SixLargeHighElevenBinaryBound
  (core45_m_lt_28406_of_high_eleven_six_large core45_far_m_lt_28086_of_high_eleven_six_large)
open OMA.Erdos1052Z11SixLargeShortElevenBinaryBound
  (core45_m_lt_10000_of_short_eleven_six_large)

/-- The binary exponent is bounded in both 45-prime cores at eighteen
exteriors with at most six above \(10^{45}\). -/
theorem core45_m_lt_28406_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → padicValNat 2 n < 28406 := by
  dsimp only
  intro hCount hG
  by_cases heHigh : 838 ≤ n.factorization 11
  · exact core45_m_lt_28406_of_high_eleven_six_large h hS hm4 he4 hb hCore heHigh hCount hG
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386 := by omega
  exact (core45_m_lt_10000_of_short_eleven_six_large
    h hS hm4 he4 hb hCore heShort hCount hG).trans (by decide)

/-- The smaller exterior product in the far profiles gives the tighter
binary exponent bound. -/
theorem core45_far_m_lt_28086_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6 → padicValNat 2 n < 28086 := by
  dsimp only
  intro hCount hG
  by_cases heHigh : 838 ≤ n.factorization 11
  · exact core45_far_m_lt_28086_of_high_eleven_six_large h hS hm4 he4 hb hCore
      hAbsent heHigh hCount hG
  have heCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  have heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386 := by omega
  exact (core45_m_lt_10000_of_short_eleven_six_large
    h hS hm4 he4 hb hCore heShort hCount hG).trans (by decide)

#print axioms core45_m_lt_28406_at_six_large
#print axioms core45_far_m_lt_28086_at_six_large

end OMA.Erdos1052Z11SixLargeBinaryBound
