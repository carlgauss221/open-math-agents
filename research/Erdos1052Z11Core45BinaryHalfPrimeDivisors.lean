import Erdos1052Z11BinaryIndex151
import Erdos1052Z11Core45BinaryIndicesBelow1203
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (small_binary_divisor_has_core_factor)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11Core45BinaryIndicesBelow1203
  (core45_binary_excludes_index_interval fourteen_exterior_and_binary_ge_2406)
open OMA.Erdos1052Z11BinaryIndex151 (binary_not_dvd_151)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 600

/-- Small factors of the binary terms at prime half-indices below 283.
Some factors come from the merged binary-index sieves for repeated primes 3
and 5, and the tabulated factor at 167 is from FactorDB. -/
private def witnesses : List (ℕ × ℕ) :=
  [(3, 13), (5, 41), (7, 29), (11, 397), (13, 53),
   (17, 137), (19, 229), (23, 277), (29, 107367629), (31, 5581),
   (37, 149), (41, 10169), (43, 173), (47, 3761), (53, 15358129),
   (59, 1181), (61, 733), (67, 269), (71, 569), (73, 293),
   (79, 317), (83, 997), (89, 1069), (97, 389), (101, 809),
   (103, 41201), (107, 857), (109, 5669), (113, 58309), (127, 509),
   (131, 269665073), (137, 189061), (139, 557), (149, 1789), (157, 2790467761),
   (163, 653), (167, 75005713), (173, 13625405957), (179, 31815461), (181, 9413),
   (191, 3821), (193, 773), (197, 4729), (199, 797), (211, 95110361),
   (223, 11597), (227, 5449), (229, 2749), (233, 30757), (239, 77852679293),
   (241, 2640397), (251, 5021), (257, 28564009), (263, 119929), (269, 2153),
   (271, 97561), (277, 1109), (281, 3373)]

private theorem checked_witnesses :
    ∀ x ∈ witnesses, 1 < x.2 ∧ x.2 < 25364273089539473407 ∧
      x.2 ∣ (2 : ℕ) ^ (2 * x.1) + 1 ∧
      ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ x.2 := by
  decide +kernel

private theorem prime_covered :
    ∀ j : Fin 283, j.val.Prime → j.val ≠ 2 →
      j.val = 151 ∨ ∃ x ∈ witnesses, x.1 = j.val := by
  decide +kernel

/-- A prime divisor of the binary half-exponent is 151 or at least 1213. -/
private theorem core45_binary_half_prime_divisors {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hq : q.Prime) (hqDiv : q ∣ padicValNat 2 n / 2) :
    q = 151 ∨ 1213 ≤ q := by
  by_cases hLarge : 1213 ≤ q
  · exact Or.inr hLarge
  have hqLt : q < 1203 := by
    by_contra! hqGe
    have hGap : ∀ i : Fin 10, ¬ Nat.Prime (1203 + i.val) := by decide
    let i : Fin 10 := ⟨q - 1203, by omega⟩
    have hi : 1203 + i.val = q := by dsimp [i]; omega
    exact hGap i (hi.symm ▸ hq)
  have hq2 : q ≠ 2 := by
    intro hEq
    rw [hEq] at hqDiv
    omega
  have hqOdd : Odd q := hq.odd_of_ne_two hq2
  have hHalfDiv : padicValNat 2 n / 2 ∣ padicValNat 2 n := ⟨2, by omega⟩
  have hqDvd := hqDiv.trans hHalfDiv
  by_cases hLo : 283 ≤ q
  · exact (core45_binary_excludes_index_interval h hS hm4 he4 hb hCore
      hqOdd hLo (by omega) hqDvd).elim
  rcases prime_covered ⟨q, by omega⟩ hq hq2 with hExceptional | ⟨row, hRow, hIndex⟩
  · exact Or.inl hExceptional
  obtain ⟨hd, hdSmall, hdSeed, hdNo⟩ := checked_witnesses row hRow
  rw [hIndex] at hdSeed
  have hSeed := hdSeed.trans (binary_seed_dvd_of_odd_index hm4 hqOdd hqDvd)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hpCore, _, hpDvd⟩ :=
    small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hSeed
  exact (hdNo b hb p hpCore hpDvd).elim

/-- Every prime divisor of the binary half-exponent is at least 1213. -/
theorem core45_binary_half_prime_ge_1213 {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hq : q.Prime) (hqDiv : q ∣ padicValNat 2 n / 2) :
    1213 ≤ q := by
  rcases core45_binary_half_prime_divisors h hS hm4 he4 hb hCore hq hqDiv with rfl | hLarge
  · have hHalf : padicValNat 2 n / 2 ∣ padicValNat 2 n := ⟨2, by omega⟩
    exact (binary_not_dvd_151 h hS hm4 hb hCore (hqDiv.trans hHalf)).elim
  · exact hLarge

/-- Both cores force a binary exponent of at least 2426. Its half is prime
unless the exponent is at least twice 1213 squared. -/
theorem core45_binary_2426_and_half_prime_or_ge_2942738 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    2426 ≤ padicValNat 2 n ∧ ((padicValNat 2 n / 2).Prime ∨ 2942738 ≤ padicValNat 2 n) := by
  let m := padicValNat 2 n / 2
  change _ ∧ (m.Prime ∨ _)
  have hLo := (fourteen_exterior_and_binary_ge_2406 h hS hm4 he4 hb hCore).2
  have hmPos : 0 < m := by dsimp [m]; omega
  have hm1 : m ≠ 1 := by dsimp [m]; omega
  obtain ⟨q, hq, hqDiv⟩ := Nat.exists_prime_and_dvd hm1
  have hqLo := core45_binary_half_prime_ge_1213 h hS hm4 he4 hb hCore hq hqDiv
  have hmLo := hqLo.trans (Nat.le_of_dvd hmPos hqDiv)
  refine ⟨by dsimp [m] at hmLo; omega, ?_⟩
  by_cases hmPrime : m.Prime
  · exact Or.inl hmPrime
  right
  obtain ⟨k, hk⟩ := hqDiv
  have hkOne : k ≠ 1 := by
    intro h1
    apply hmPrime
    rwa [hk, h1, mul_one]
  have hkPos : 0 < k := by
    by_contra! hz
    have hkZero : k = 0 := by omega
    simp [hkZero] at hk
    omega
  obtain ⟨r, hr, hrDiv⟩ := Nat.exists_prime_and_dvd hkOne
  have hrDivM : r ∣ m := by rw [hk]; exact hrDiv.mul_left q
  have hrLo := core45_binary_half_prime_ge_1213 h hS hm4 he4 hb hCore hr hrDivM
  have hkLo := hrLo.trans (Nat.le_of_dvd hkPos hrDiv)
  have hProduct : 1213 * 1213 ≤ m := by
    rw [hk]
    exact Nat.mul_le_mul hqLo hkLo
  dsimp [m] at hProduct
  omega

end OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors
