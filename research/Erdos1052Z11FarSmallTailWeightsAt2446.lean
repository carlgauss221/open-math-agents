import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Erdos1052Z11SingleNonseedWeightCutAt2446
import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11FarPrefixSeedsBelow2764

namespace OMA.Erdos1052Z11FarSmallTailWeightsAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764 (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11SingleNonseedWeightCutAt2446 (core45_single_nonseed_2446_weight_and_small_total)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764
  (far_prefix_prime_not_dvd_binary_below_2764 far_prefix_prime_not_dvd_eleven_below_2764)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 14000
set_option maxHeartbeats 9000000

/-- After the first nine small exterior primes, the sole small seed divisor
has successor weight one and the other two have combined weight at least 167. -/
theorem core45_far_small_tail_weights_at_2446 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2446) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    let W := fun p : ℕ => padicValNat 2 (p + 1)
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧ (∀ t ∈ U, t ∈ farNinePrimeList) ∧
        ∃ x p q : ℕ, x ∈ S \ U ∧ p ∈ S \ U ∧ q ∈ S \ U ∧
          x ≠ p ∧ x ≠ q ∧ p ≠ q ∧ S = U ∪ {x, p, q} ∧ K = {x} ∧
          (m = 5314 ∨ m = 5318) ∧ W x = 1 ∧ 167 ≤ W p + W q ∧ W p ≤ W q ∧ 84 ≤ W q := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let W := fun p : ℕ => padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 →
    ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧ (∀ t ∈ U, t ∈ farNinePrimeList) ∧
      ∃ x p q : ℕ, x ∈ S \ U ∧ p ∈ S \ U ∧ q ∈ S \ U ∧
        x ≠ p ∧ x ≠ q ∧ p ≠ q ∧ S = U ∪ {x, p, q} ∧ K = {x} ∧
        (m = 5314 ∨ m = 5318) ∧ W x = 1 ∧ 167 ≤ W p + W q ∧ W p ≤ W q ∧ 84 ≤ W q
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 2446 at he
  intro hCount hG
  obtain ⟨_, _, hmCases, hKCard, _, hSCard, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore
      (by change e < 2764; omega) hCount hG
  change S.card = 12 at hSCard
  change K.card = 1 at hKCard
  change m = 5314 ∨ m = 5318 at hmCases
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hsCases : s = 2657 ∨ s = 2659 := by dsimp only [s]; omega
  have hsCatalog : s ∈ binaryHalvesThrough2558 := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
  obtain ⟨_, _, _, hTotal⟩ := core45_single_nonseed_2446_weight_and_small_total
    h hS hm4 he4 hb hCore he hCount hG
  have hSmallLo : 735 ≤ ∑ p ∈ S, W p := by
    rcases hTotal with hFirst | hSecond
    · exact hFirst.2
    · exact (by decide : (735 : ℕ) ≤ 739).trans hSecond.2
  obtain ⟨U, hUS, hUCard, hUWeight, hCatalog⟩ :=
    core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  change (∑ p ∈ U, W p) ≤ 567 at hUWeight
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime := by
    have hpT := (Finset.mem_filter.mp hp).1
    exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hpT).1))
  have hDisjoint : Disjoint U K := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpU hpK
    rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
    · apply far_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hpU) hsCatalog (hPrime p (hUS hpU))
      dsimp only [X] at hpX
      rwa [hmEq]
    · exact far_prefix_prime_not_dvd_eleven_below_2764 (hCatalog p hpU) (Or.inr (Or.inl he)) hpY
  obtain ⟨x, hKSet⟩ := Finset.card_eq_one.mp hKCard
  have hxK : x ∈ K := hKSet.symm ▸ Finset.mem_singleton_self x
  have hxS : x ∈ S := (Finset.mem_filter.mp hxK).1
  have hxTail : x ∈ S \ U := Finset.mem_sdiff.mpr ⟨hxS, fun hxU => Finset.disjoint_left.mp hDisjoint hxU hxK⟩
  have hxW : W x = 1 := by
    have hxT := (Finset.mem_filter.mp hxS).1
    have hxTwo : x ≠ 2 :=
      (Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hxT).1)).1
    rcases (Finset.mem_filter.mp hxK).2 with hxX | hxY
    · exact binary_weight_of_even_seed (hPrime x hxS) hxTwo (by omega : m % 2 = 0)
        (hxX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · have h122 : 122 ∣ 1 + 11 ^ e := by
        rw [Nat.add_comm 1]
        exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
          (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
      exact binary_weight_of_even_seed (hPrime x hxS) hxTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hxY.trans (Nat.div_dvd_of_dvd h122))
  let R := (S \ U).erase x
  have hRCard : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem hxTail, Finset.card_sdiff_of_subset hUS, hSCard, hUCard]
  obtain ⟨a, c, hac, hRSet⟩ := Finset.card_eq_two.mp hRCard
  have haR : a ∈ R := hRSet.symm ▸ Finset.mem_insert_self a _
  have hcR : c ∈ R := hRSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
  obtain ⟨hax, haTail⟩ := Finset.mem_erase.mp haR
  obtain ⟨hcx, hcTail⟩ := Finset.mem_erase.mp hcR
  have hTailEq : S \ U = {x, a, c} := calc
    _ = insert x R := (Finset.insert_erase hxTail).symm
    _ = _ := by rw [hRSet]
  have hSplit : S = U ∪ (S \ U) :=
    (Finset.sdiff_union_of_subset hUS).symm.trans (Finset.union_comm _ _)
  have hTailDisjoint : Disjoint U (S \ U) := Finset.sdiff_disjoint.symm
  have hWeightEq : (∑ p ∈ S, W p) = (∑ p ∈ U, W p) + W x + W a + W c := by
    have hxNot : x ∉ ({a, c} : Finset ℕ) := by simp [hax.symm, hcx.symm]
    rw [hSplit, Finset.sum_union hTailDisjoint, hTailEq, Finset.sum_insert hxNot, Finset.sum_pair hac]
    ac_rfl
  have hPairWeight : 167 ≤ W a + W c := by omega
  refine ⟨U, hUS, hUCard, hCatalog, ?_⟩
  rcases le_total (W a) (W c) with hOrder | hOrder
  · exact ⟨x, a, c, hxTail, haTail, hcTail, hax.symm, hcx.symm, hac,
      hSplit.trans (congrArg (fun D => U ∪ D) hTailEq), hKSet, hmCases, hxW, hPairWeight,
      hOrder, by omega⟩
  · have hSwap : S \ U = {x, c, a} := by rw [hTailEq, Finset.pair_comm a c]
    exact ⟨x, c, a, hxTail, hcTail, haTail, hcx.symm, hax.symm, hac.symm,
      hSplit.trans (congrArg (fun D => U ∪ D) hSwap), hKSet, hmCases, hxW, by omega,
      hOrder, by omega⟩

/-- Two odd numbers this small cannot divide each other's successors when
their combined binary successor weight is at least 167. -/
theorem not_dvd_of_successor_weights {p q : ℕ}
    (hpOdd : Odd p) (hqOdd : Odd q) (hpLo : 1 < p) (hqLo : 1 < q)
    (hpHi : p + 1 ≤ 10 ^ 45 + 1) (hqHi : q + 1 ≤ 10 ^ 45 + 1)
    (hSum : 167 ≤ padicValNat 2 (p + 1) + padicValNat 2 (q + 1)) :
    (¬ q ∣ p + 1) ∧ (¬ p ∣ q + 1) := by
  have hNo {a b : ℕ} (hbOdd : Odd b) (hbLo : 1 < b) (haHi : a + 1 ≤ 10 ^ 45 + 1)
      (hab : 167 ≤ padicValNat 2 (a + 1) + padicValNat 2 (b + 1)) : ¬ b ∣ a + 1 := by
    intro hDvd
    let i := padicValNat 2 (a + 1)
    let j := padicValNat 2 (b + 1)
    have hCo : b.Coprime (2 ^ i) := hbOdd.coprime_two_right.pow_right i
    have hBoth : b * 2 ^ i ∣ a + 1 := hCo.mul_dvd_of_dvd_of_dvd hDvd pow_padicValNat_dvd
    have hbSize : (2 : ℕ) ^ j ≤ 2 * b :=
      (Nat.le_of_dvd (Nat.succ_pos b) pow_padicValNat_dvd).trans (by omega)
    have hBound : (2 : ℕ) ^ 167 ≤ 2 * (10 ^ 45 + 1) := calc
      _ ≤ (2 : ℕ) ^ (i + j) := Nat.pow_le_pow_right Nat.zero_lt_two hab
      _ = (2 : ℕ) ^ i * 2 ^ j := pow_add _ _ _
      _ ≤ (2 : ℕ) ^ i * (2 * b) := Nat.mul_le_mul_left _ hbSize
      _ = 2 * (b * 2 ^ i) := by ac_rfl
      _ ≤ 2 * (a + 1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos a) hBoth)
      _ ≤ _ := Nat.mul_le_mul_left 2 haHi
    exact (by decide +kernel : ¬ (2 : ℕ) ^ 167 ≤ 2 * (10 ^ 45 + 1)) hBound
  refine ⟨hNo hqOdd hqLo hpHi hSum, hNo hpOdd hpLo hqHi ?_⟩
  simpa only [Nat.add_comm] using hSum

end OMA.Erdos1052Z11FarSmallTailWeightsAt2446
