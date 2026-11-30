import Erdos1052Z11NinthExteriorAfterCore45
import Erdos1052Z11PureSuccessorsTo32
import Erdos1052Z11PureSuccessorsTo32Primes
import Erdos1052Z11PrimePureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortNinthExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11NinthExteriorAfterCore45 (far_ninth_minimum_of_pure_bound)
open OMA.Erdos1052Z11PureSuccessorsTo32 (pureCandidatesTo32 pure_candidate_to32)
open OMA.Erdos1052Z11PureSuccessorsTo32Primes (purePrimesTo32 prime_of_mem_purePrimesTo32)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open private B from Erdos1052Z11Without240283
open private B_ge_one from Erdos1052Z11PrimePureTail

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

/-- Every retained pure successor below the geometric tail is prime. -/
theorem pure_candidate_to32_prime {p : ℕ} (hp : p ∈ pureCandidatesTo32) : p.Prime := by
  have hEq : pureCandidatesTo32 = purePrimesTo32 := by decide +kernel
  exact prime_of_mem_purePrimesTo32 (hEq ▸ hp)

/-- Keep the finite product below 10^32 and bound the rest geometrically. -/
def pureTailBoundTo32 : ℚ :=
  (∏ p ∈ pureCandidatesTo32, B p) * (1 / (1 - tailDelta 100000000000000000000000000000000 33))

private theorem pure_tail_bound_nonneg : 0 ≤ pureTailBoundTo32 := by
  decide +kernel

private theorem pure_tail_bound_to32 (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ 180000000000000000000000000000 ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤ pureTailBoundTo32 := by
  let small := R.filter (fun p => p < 100000000000000000000000000000000)
  let large := R.filter (fun p => ¬ p < 100000000000000000000000000000000)
  have hSub : small ⊆ pureCandidatesTo32 := by
    intro p hp
    obtain ⟨hpR, hpHi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpLo⟩ := hR p hpR
    exact pure_candidate_to32 hPrime hpLo hpHi (hShape p hpR)
  have hCandidateLo : ∀ p ∈ pureCandidatesTo32, 2 ≤ p := by decide +kernel
  have hSmall : (∏ p ∈ small, B p) ≤ ∏ p ∈ pureCandidatesTo32, B p :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun p hp => zero_le_one.trans (B_ge_one (hCandidateLo p (hSub hp))))
      (fun p hp _ => B_ge_one (hCandidateLo p hp))
  have hLarge : (∏ p ∈ large, B p) ≤ 1 / (1 - tailDelta 100000000000000000000000000000000 33) :=
    pure_successor_prod_le (by decide) (fun _ hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp => hShape p (Finset.mem_filter.mp hp).1) (by decide +kernel)
  have hLargePos : 0 ≤ ∏ p ∈ large, B p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (B_ge_one (hR p (Finset.mem_filter.mp hp).1).1.two_le)
  have hFinitePos : 0 ≤ ∏ p ∈ pureCandidatesTo32, B p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (B_ge_one (hCandidateLo p hp))
  rw [pureTailBoundTo32,
    ← Finset.prod_filter_mul_prod_filter_not R (fun p => p < 100000000000000000000000000000000) B]
  exact mul_le_mul hSmall hLarge hLargePos hFinitePos

/-- The finite pure-successor sieve sharpens the ninth exterior cutoff. -/
theorem far_ninth_short_minimum {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))),
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧ u < (10 : ℕ) ^ 26 ∧ v < 1200000000000000000000000000 ∧
      w < 11000000000000000000000000000 ∧ y < 180000000000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), w ≤ x) ∧
      (∀ x ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))), y ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1 → (v, t) ∈ fifthSourcePairs b) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 →
        v ∈ insert t (insert s (insert r (insert q (insert p C))))) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), v ∣ u + 1 →
        (v, u) ∈ sixthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 20 ∧ j ≤ 5 ∧ u + 1 = 2 ^ a * 11 ^ j * v) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ∀ w ∈ ({p, q, r, s, t} : Finset ℕ),
        v ∣ u + 1 → w ∣ u + 1 → v = w) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) →
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 → v ∈ C) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) → u ∈ sixthCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 →
        d ∈ insert u (insert t (insert s (insert r (insert q (insert p C)))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1 →
        (d, v) ∈ seventhSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ j ≤ 6 ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u} : Finset ℕ),
        d ∣ v + 1 → e ∣ v + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 → d ∈ C) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) → v ∈ seventhCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 →
        d ∈ insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1 →
        (d, w) ∈ eighthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v} : Finset ℕ),
        d ∣ w + 1 → e ∣ w + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ¬ d ∣ w + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 → d ∈ C) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))))) := by
  exact far_ninth_minimum_of_pure_bound h hS hm4 he4 hb hCore hAbsent
    (by decide) pure_tail_bound_nonneg pure_tail_bound_to32 (by decide +kernel)

end OMA.Erdos1052Z11ShortNinthExterior
