import Erdos1052Z11FarFourteenCompositeTenthBound
import Erdos1052Z11SaturatedBinaryRequiresLargeEleven
import Erdos1052Z11CompositeBinaryHalfBlocks
import Erdos1052Z11LargeBinaryBlockExclusion
import Erdos1052Z11LargeBinaryExteriorPair
import Erdos1052Z11LargeTailAbundanceGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFourteenBinaryHalfPrime

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen
  (core45_binary_half_large_exterior_factors core45_small_and_large_binary_families_card_at_fourteen)
open OMA.Erdos1052Z11SaturatedBinaryRequiresLargeEleven (core45_saturated_binary_family_with_eleven_source)
open OMA.Erdos1052Z11CompositeBinaryHalfBlocks (composite_binary_half_has_two_huge_blocks)
open OMA.Erdos1052Z11LargeBinaryBlockExclusion (binary_seed_too_small_of_large_coprime_blocks)
open OMA.Erdos1052Z11FarFourteenCompositeTenthBound (far_fourteen_composite_tenth_bound)
open OMA.Erdos1052Z11LargeBinaryExteriorPair (exterior_prime_gt_1200)
open OMA.Erdos1052Z11LargeTailAbundanceGap (far_ten_small_with_large_tail_impossible)
open private length_ge_two_of_nonprime_product from Erdos1052Z11CompositeBinaryHalfBlocks

set_option maxRecDepth 13000
set_option maxHeartbeats 4000000
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option exponentiation.threshold 4100

private theorem far_fourteen_composite_binary_tail {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he382 : 382 ≤ n.factorization 11)
    (hNonPrime : ¬ (padicValNat 2 n / 2).Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    T.card ≤ 14 → ∃ U ⊆ T, U.card = 10 ∧ (∀ p ∈ U, p < 52 * 10 ^ 28) ∧
      (P \ (C ∪ U)).card ≤ 4 ∧ (∀ p ∈ P \ (C ∪ U), 10 ^ 1198 ≤ p) ∧
      12530018 ≤ padicValNat 2 n ∧ 3579647 < n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let m := padicValNat 2 n
  let s := m / 2
  let k := s.primeFactorsList.length
  let X := (2 ^ m + 1) / 5
  change T.card ≤ 14 → _
  intro hCount
  have hmBig : 12530018 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).2.resolve_left hNonPrime
  have hs : 1 < s := by dsimp [s]; omega
  have hLower (p : ℕ) (hp : p.Prime) (hDiv : p ∣ s) : 2503 ≤ p :=
    core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hDiv
  obtain ⟨U, hU, hUCard, hSmall, hWeight⟩ :=
    far_fourteen_composite_tenth_bound h hS hm4 he4 hb hCore hAbsent he382 hNonPrime hCount
  have hU39 (p : ℕ) (hp : p ∈ U) : p < 10 ^ 39 :=
    (hSmall p hp).trans_le (by decide)
  obtain ⟨V, hV, hVCard, hVFact⟩ :=
    core45_binary_half_large_exterior_factors h hS hm4 he4 hb hCore hCount
  change V.card = k at hVCard
  have hCountBound := core45_small_and_large_binary_families_card_at_fourteen h hS hm4 he4 hb
    hCore he382 hCount hV hVFact hU hU39
  have hKMax : k ≤ 2 := by omega
  have hProd : s.primeFactorsList.prod = s := Nat.prod_primeFactorsList (by omega)
  have hKMin : 2 ≤ k := length_ge_two_of_nonprime_product
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) (hProd.symm ▸ hs) (hProd.symm ▸ hNonPrime)
  have hK : k = 2 := by omega
  have hVTwo : V.card = 2 := hVCard.trans hK
  obtain ⟨A, B, hBlocks, hA, hB⟩ :=
    composite_binary_half_has_two_huge_blocks hm4 (by omega : 5006 ≤ m) hLower hNonPrime
  change X = A * B at hBlocks
  have hX : X ∣ ∏ u ∈ T, u :=
    (dvd_mul_right _ _).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (u : ℕ) (hu : u ∈ T) : u.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1)).1
  have hCo := coprime_of_mul_dvd_prime_product hPrime (hBlocks ▸ hX)
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hBigCut : (2 : ℕ) ^ 1257 < 10 ^ 1498 := by decide +kernel
  have hExclude (u : ℕ) (hu : u.Prime) (hLarge : 2 ^ (m - 1256) ≤ u) : ¬ u ∣ 2 ^ m + 1 :=
    binary_seed_too_small_of_large_coprime_blocks (by omega : 1256 ≤ m) (by omega : 0 < m)
      hCo (hBlocks ▸ hXDiv) (hBigCut.trans hA).le (hBigCut.trans hB).le hu hLarge
  obtain ⟨q, hq, r, hr, hqNot, hrNot, hCover, hqY, hrNoB, hrq, hrPow, hRel⟩ :=
    core45_saturated_binary_family_with_eleven_source (A := 806)
      h hS hm4 he4 hb hCore he382 (by rw [hUCard, hVTwo]) (by rw [hVTwo]; decide)
      hExclude hCount hU hV hU39 hWeight hVFact
  change T = insert r (insert q (U ∪ V)) at hCover
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV =>
    (hU39 p hpU).not_ge ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 107).trans
      (hVFact p hpV).2.le)
  have hXQ : X.Coprime q :=
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2.coprime_dvd_right hqY
  have hXR : X.Coprime r :=
    ((hPrime r hr).coprime_iff_not_dvd.mpr fun hDiv => hrNoB (hDiv.trans hXDiv)).symm
  have hXSmall : X ∣ ∏ p ∈ U ∪ V, p := by
    rw [hCover, Finset.prod_insert hrNot, Finset.prod_insert hqNot] at hX
    exact hXQ.dvd_of_dvd_mul_left (hXR.dvd_of_dvd_mul_left hX)
  have hUProd : (∏ p ∈ U, p) ≤ 10 ^ 298 := calc
    _ ≤ (52 * 10 ^ 28) ^ U.card := Finset.prod_le_pow_card U id _ fun p hp => (hSmall p hp).le
    _ ≤ _ := by rw [hUCard]; decide +kernel
  have hVBig := exterior_prime_gt_1200 hUV (fun p hp => hPrime p (Finset.union_subset hU hV hp))
    hVTwo hUProd (hBlocks ▸ hXSmall) hA hB
  have hrBig : (10 : ℕ) ^ 1200 < r := by
    apply Nat.lt_of_succ_lt_succ
    exact ((by decide +kernel : (10 : ℕ) ^ 1200 + 1 < 2 ^ 4000).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 4000 ≤ m - 1256))).trans_le
      (Nat.le_of_dvd (Nat.succ_pos r) hrPow)
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hrInfo := hP r (Finset.mem_sdiff.mp hr).1
  have hqInfo := hP q (Finset.mem_sdiff.mp hq).1
  have hqBig : (10 : ℕ) ^ 1200 < q := by
    have hTwo := two_mul_le hrInfo.1 hrInfo.2 hqInfo.1 hqInfo.2 hrq
    exact hrBig.trans_le (by omega)
  have hRest : P \ (C ∪ U) = insert r (insert q V) := by
    have hEq : P \ (C ∪ U) = T \ U := by
      ext p
      simp only [T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
    rw [hEq, hCover]
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp | hp | hp, hn⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact (hn hp).elim
      · exact Or.inr (Or.inr hp)
    · intro hp
      rcases hp with rfl | rfl | hpV
      · exact ⟨Or.inl rfl, fun hrU => hrNot
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ hrU))⟩
      · exact ⟨Or.inr (Or.inl rfl), fun hqU => hqNot (Finset.mem_union_left _ hqU)⟩
      · exact ⟨Or.inr (Or.inr (Or.inr hpV)), fun hpU => Finset.disjoint_left.mp hUV hpU hpV⟩
  have hRestCard : (P \ (C ∪ U)).card ≤ 4 := by
    have hqV : q ∉ V := fun h => hqNot (Finset.mem_union_right _ h)
    have hrV : r ∉ insert q V := by
      intro hrV
      rcases Finset.mem_insert.mp hrV with h | h
      · exact hrNot (Finset.mem_insert.mpr (Or.inl h))
      · exact hrNot (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    rw [hRest, Finset.card_insert_of_notMem hrV, Finset.card_insert_of_notMem hqV, hVTwo]
  have hRestBig (p : ℕ) (hp : p ∈ P \ (C ∪ U)) : 10 ^ 1198 ≤ p := by
    refine (show (10 : ℕ) ^ 1198 ≤ 10 ^ 1200 from
      Nat.pow_le_pow_right (by decide) (by decide)).trans ?_
    rw [hRest] at hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hpV
    · exact hrBig.le
    · exact hqBig.le
    · exact (hVBig p hpV).le
  exact ⟨U, hU, hUCard, hSmall, hRestCard, hRestBig, hmBig, by omega⟩

/-- In either far profile with at most fourteen exterior primes,
the binary half-exponent is prime. -/
theorem far_fourteen_binary_half_prime {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → (padicValNat 2 n / 2).Prime := by
  dsimp only
  intro hCount
  by_contra hNonPrime
  obtain ⟨U, hU, hCard, hSmall, hTailCard, hTail, hm, he⟩ :=
    far_fourteen_composite_binary_tail h hS hm4 he4 hb hCore hAbsent he382 hNonPrime hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  exact far_ten_small_with_large_tail_impossible hP E hb hCoreP hU hCard hSmall hTailCard hTail hm he

end OMA.Erdos1052Z11FarFourteenBinaryHalfPrime
