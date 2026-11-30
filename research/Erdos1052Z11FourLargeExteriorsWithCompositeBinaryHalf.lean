import Erdos1052Z11BinaryHalfFactorCountAtFourteen

namespace OMA.Erdos1052Z11FourLargeExteriorsWithCompositeBinaryHalf

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen (core45_binary_half_large_exterior_factors)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)

/-- A composite binary half-exponent forces at least four large exterior primes. -/
theorem core45_four_large_exteriors_of_composite_binary_half {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) (hNotPrime : ¬ (padicValNat 2 n / 2).Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → ∃ H ⊆ T, H.card = 4 ∧ ∀ p ∈ H, 10 ^ 39 ≤ p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 14 → _
  intro hCount
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hTwo : 2 ≤ (m / 2).primeFactorsList.length := by
    cases hList : (m / 2).primeFactorsList with
    | nil => exact ((Nat.primeFactorsList_ne_nil _).mpr (by omega) hList).elim
    | cons p ps =>
      cases ps with
      | nil =>
        have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hList]; simp)
        have hEq : p = m / 2 := by
          simpa [hList] using Nat.prod_primeFactorsList (show m / 2 ≠ 0 by omega)
        exact (hNotPrime (hEq ▸ hp)).elim
      | cons q qs => simp
  obtain ⟨V, hV, hVCard, hVFact⟩ :=
    core45_binary_half_large_exterior_factors h hS hm4 he4 hb hCore hCount
  obtain ⟨W, hW, hWCard⟩ := Finset.exists_subset_card_eq (show 2 ≤ V.card by rwa [hVCard])
  obtain ⟨_, _, q, hq, r, hr, _, _, hrq, _, hqY, _, hqLarge, hrNoB, _, _, hrLarge, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hqPrime : q.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1)).1
  have hqNot : q ∉ W := fun hqW =>
    (hqPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left (hVFact q (hW hqW)).1)) hqY
  have hrNotW : r ∉ W := fun hrW =>
    hrNoB ((hVFact r (hW hrW)).1.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hrNot : r ∉ insert q W := by simp [hrq, hrNotW]
  refine ⟨insert r (insert q W), Finset.insert_subset hr (Finset.insert_subset hq (hW.trans hV)),
    ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hrNot, Finset.card_insert_of_notMem hqNot, hWCard]
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans hrLarge.le
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hqLarge.le
      · exact (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 107).trans (hVFact p (hW hp)).2.le

end OMA.Erdos1052Z11FourLargeExteriorsWithCompositeBinaryHalf
