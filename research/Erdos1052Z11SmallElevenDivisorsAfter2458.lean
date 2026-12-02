import Erdos1052Z11Core45NoSmallSeedDivisor
import Erdos1052Z11ExcludeEleven2458AtTwenty

namespace OMA.Erdos1052Z11SmallElevenDivisorsAfter2458

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11ExcludeEleven2458AtTwenty
  (core45_single_large_nonseed_eleven_ge_2558_at_twenty)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4000

/-- The normalized eleven seed at exponent 2566 has a nontrivial divisor below the exterior floor. -/
theorem core45_eleven_exponent_ne_2566 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 ≠ 2566 := by
  intro he
  have hSmall := (core45_no_small_normalized_seed_divisor (d := 1406093395607933)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hSmall
  exact hSmall (by decide +kernel)

/-- The normalized eleven seed at exponent 2722 has a nontrivial divisor below the exterior floor. -/
theorem core45_eleven_exponent_ne_2722 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 ≠ 2722 := by
  intro he
  have hSmall := (core45_no_small_normalized_seed_divisor (d := 36391028049197)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hSmall
  exact hSmall (by decide +kernel)

private theorem eleven_half_window_1279_through_1381 :
    elevenSurvivors.filter (fun t => 1279 ≤ t ∧ t < 1382) = {1279, 1283, 1361} := by
  decide +kernel

/-- For the six-large configuration with one large exterior outside both seeds, 2558 is the
only possible eleven exponent below 2766. -/
theorem core45_eleven_eq_2558_or_ge_2766_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e = 2558 ∨ 2766 ≤ e := by
  intro P T G m e N hCount hG hOne
  have heLo : 2558 ≤ e :=
    core45_single_large_nonseed_eleven_ge_2558_at_twenty h hS hm4 he4 hb hCore hCount hG hOne
  have h2566 : e ≠ 2566 := core45_eleven_exponent_ne_2566 h hS hm4 he4 hb hCore
  have h2722 : e ≠ 2722 := core45_eleven_exponent_ne_2722 h hS hm4 he4 hb hCore
  change e % 4 = 2 at he4
  by_cases heHi : e < 2764
  · have hIndex : e / 2 ∈ elevenSurvivors :=
      core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore hCount hG
        (by omega) heHi
    have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1279 ≤ t ∧ t < 1382) :=
      Finset.mem_filter.mpr ⟨hIndex, by omega⟩
    rw [eleven_half_window_1279_through_1381] at hWindow
    simp only [Finset.mem_insert, Finset.mem_singleton] at hWindow
    omega
  · exact Or.inr (by omega)

#print axioms core45_eleven_exponent_ne_2566
#print axioms core45_eleven_exponent_ne_2722
#print axioms core45_eleven_eq_2558_or_ge_2766_at_twenty

end OMA.Erdos1052Z11SmallElevenDivisorsAfter2458
