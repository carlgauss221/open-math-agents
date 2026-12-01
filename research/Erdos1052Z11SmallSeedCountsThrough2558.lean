import Erdos1052Z11BinaryCasesThrough2558
import Erdos1052Z11CompositeSeedBlocksThrough2558
import Erdos1052Z11NonseedWeightsThrough2558
import Erdos1052Z11SmallSeedCountsThrough1954
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallSeedCountsThrough2558

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryCasesThrough2558 (core45_binary_half_mem_through_2558_at_six_large)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough2558
  (binary_sophie_composite_blocks_through_2558 eleven_seed_composite_through_2558)
open OMA.Erdos1052Z11NonseedWeightsThrough2558 (core45_one_or_two_large_nonseed_bounds_through_2558)
open OMA.Erdos1052Z11SmallSeedPrimePacking (small_seed_count_ge_large_nonseed_count)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private small_seed_count_with_one_composite_binary_block from Erdos1052Z11SmallSeedCountsThrough1954

set_option exponentiation.threshold 2800

private theorem core45_small_seed_count_bounds_through_2558 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 2362 ∨ n.factorization 11 = 2446 ∨
      n.factorization 11 = 2458 ∨ n.factorization 11 = 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    let K := S.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5 ∨
      p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 18 → G.card ≤ 6 → N.card ≤ 1 + K.card ∧
      ((padicValNat 2 n / 2 ≠ 5147 ∧ padicValNat 2 n / 2 ≠ 5323) → N.card ≤ K.card) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change T.card ≤ 18 → G.card ≤ 6 → N.card ≤ 1 + K.card ∧
    ((s ≠ 5147 ∧ s ≠ 5323) → N.card ≤ K.card)
  change m % 4 = 2 at hm4
  change e = 2362 ∨ e = 2446 ∨ e = 2458 ∨ e = 2558 at heCases
  intro hCount hG
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hsCases := core45_binary_half_mem_through_2558_at_six_large
    h hS hm4 he4 hb hCore (by change e ≤ 2558; omega) hCount hG
  obtain ⟨A, B, hAB, hALo, hBLo, hNAB, hBoth⟩ := binary_sophie_composite_blocks_through_2558 hsCases
  have hX : A * B = X := by dsimp only [X]; rwa [← hmEq]
  obtain ⟨hYLo, hNY⟩ := eleven_seed_composite_through_2558 heCases
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlocks : A * B * Y ∣ ∏ p ∈ T, p := hX.symm ▸ hXY
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hNSub : N ⊆ G.filter (fun p => ¬ p ∣ A * B * Y) := by
    intro p hp
    obtain ⟨hpG, hpX, hpY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpG, fun hpBlock => ?_⟩
    rw [hX] at hpBlock
    rcases (hPrime p (Finset.mem_filter.mp hpG).1).dvd_mul.mp hpBlock with hx | hy
    · exact hpX (hx.trans (Nat.div_dvd_of_dvd h5))
    · exact hpY (hy.trans (Nat.div_dvd_of_dvd h122))
  have hKSub : S.filter (fun p => p ∣ A * B * Y) ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpBlock⟩ := Finset.mem_filter.mp hp
    rw [hX] at hpBlock
    exact Finset.mem_filter.mpr ⟨hpS, (hPrime p (Finset.mem_filter.mp hpS).1).dvd_mul.mp hpBlock⟩
  have hAOne : 1 < A := (by decide : (1 : ℕ) ≤ 10 ^ 361).trans_lt hALo
  have hBOne : 1 < B := (by decide : (1 : ℕ) ≤ 10 ^ 361).trans_lt hBLo
  have hNBound := Finset.card_le_card hNSub
  have hKBound := Finset.card_le_card hKSub
  have hFive := small_seed_count_with_one_composite_binary_block hPrime hBlocks
    hAOne hBOne hYLo hNAB hNY hG
  refine ⟨hNBound.trans (hFive.trans (Nat.add_le_add_left hKBound 1)), ?_⟩
  intro hExceptions
  obtain ⟨hNA, hNB⟩ := hBoth hExceptions
  have hSix := small_seed_count_ge_large_nonseed_count hPrime hBlocks
    hAOne hBOne hYLo hNA hNB hNY hG
  exact hNBound.trans (hSix.trans hKBound)

/-- With at least two large primes outside both seeds, the four eleven-exponent
cases require at least two small exterior divisors of the normalized seeds. -/
theorem core45_at_least_two_small_seed_primes_through_2558 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 2362 ∨ n.factorization 11 = 2446 ∨
      n.factorization 11 = 2458 ∨ n.factorization 11 = 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    let K := S.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5 ∨
      p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card → 2 ≤ K.card := by
  dsimp only
  intro hCount hG hNLo
  obtain ⟨hFive, hSix⟩ := core45_small_seed_count_bounds_through_2558
    h hS hm4 he4 hb hCore heCases hCount hG
  by_cases hsExceptional : padicValNat 2 n / 2 = 5147 ∨ padicValNat 2 n / 2 = 5323
  · have hmHigh : 10256 < padicValNat 2 n := by omega
    have hNCap := (core45_one_or_two_large_nonseed_bounds_through_2558
      h hS hm4 he4 hb hCore heCases hCount hG).2
    by_contra! hKSmall
    exact hmHigh.not_ge (hNCap (by omega))
  · exact hNLo.trans (hSix (by omega))

/-- Under the small binary-exponent bound, the two binary blocks and the
normalized eleven seed are composite and force at least as many small seed
divisors as large primes outside both seeds. -/
theorem core45_small_seed_count_ge_large_nonseed_count_through_2558 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 2362 ∨ n.factorization 11 = 2446 ∨
      n.factorization 11 = 2458 ∨ n.factorization 11 = 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    let K := S.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5 ∨
      p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n ≤ 5832 → N.card ≤ K.card := by
  dsimp only
  intro hCount hG hmLow
  exact (core45_small_seed_count_bounds_through_2558
    h hS hm4 he4 hb hCore heCases hCount hG).2 (by omega)

end OMA.Erdos1052Z11SmallSeedCountsThrough2558
