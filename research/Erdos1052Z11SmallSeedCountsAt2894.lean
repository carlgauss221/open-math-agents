import Erdos1052Z11SixLargeSeedCountCases
import Erdos1052Z11BinaryCasesAt2894
import Erdos1052Z11CompositeSeedBlocksAt2894
import Erdos1052Z11SmallSeedCountsThrough1954
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallSeedCountsAt2894

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeSeedCountCases (core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11CompositeSeedBlocksAt2894
  (binaryHalvesAt2894 core45_binary_half_mem_at_2894
    binary_sophie_composite_blocks_at_2894 eleven_seed_composite_at_2894)
open OMA.Erdos1052Z11SmallSeedPrimePacking (small_seed_count_ge_large_nonseed_count)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private small_seed_count_with_one_composite_binary_block from Erdos1052Z11SmallSeedCountsThrough1954
open private two_le_support_card from Erdos1052Z11SmallSeedPrimePacking

set_option exponentiation.threshold 4000

/-- Composite seed blocks bound the number of large primes outside the seeds
by the number of small exterior primes dividing either seed. -/
theorem core45_small_seed_support_bounds_of_seed_blocks_if {n b : ℕ} {bothComposite : Prop}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hBlocks : let m := padicValNat 2 n
      ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ (¬ A.Prime ∨ ¬ D.Prime) ∧
        (bothComposite → ¬ A.Prime ∧ ¬ D.Prime))
    (hEleven : let Y := (1 + 11 ^ n.factorization 11) / 122
      1 < Y ∧ ¬ Y.Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 18 → G.card ≤ 6 →
      N.card ≤ 1 + K.card ∧ (bothComposite → N.card ≤ K.card) ∧
        ((G.filter (fun p => p ∣ Y)).card = 1 → ∃ y ∈ S, y ∣ Y) := by
  intro P T S G m e X Y N K hCount hG
  let E := G.filter (fun p => p ∣ Y)
  obtain ⟨A, D, hBlocksEq, hAOne, hDOne, hOneComposite, hTwoComposite⟩ := hBlocks
  change A * D = X at hBlocksEq
  obtain ⟨hYLo, hYComposite⟩ : 1 < Y ∧ ¬ Y.Prime := hEleven
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlocksDvd : A * D * Y ∣ ∏ p ∈ T, p := hBlocksEq.symm ▸ hXY
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hNBound : N.card ≤ (G.filter (fun p => ¬ p ∣ A * D * Y)).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpG, hpX, hpY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpG, fun hpBlock => ?_⟩
    rw [hBlocksEq] at hpBlock
    rcases (hPrime p (Finset.mem_filter.mp hpG).1).dvd_mul.mp hpBlock with hx | hy
    · exact hpX (hx.trans (Nat.div_dvd_of_dvd h5))
    · exact hpY (hy.trans (Nat.div_dvd_of_dvd h122))
  have hKBound : (S.filter (fun p => p ∣ A * D * Y)).card ≤ K.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpS, hpBlock⟩ := Finset.mem_filter.mp hp
    rw [hBlocksEq] at hpBlock
    exact Finset.mem_filter.mpr ⟨hpS, (hPrime p (Finset.mem_filter.mp hpS).1).dvd_mul.mp hpBlock⟩
  have hFive := small_seed_count_with_one_composite_binary_block hPrime hBlocksDvd
    hAOne hDOne hYLo hOneComposite hYComposite hG
  change (G.filter (fun p => ¬ p ∣ A * D * Y)).card ≤
    1 + (S.filter (fun p => p ∣ A * D * Y)).card at hFive
  refine ⟨by omega, ?_, ?_⟩
  · intro hsGood
    obtain ⟨hNA, hND⟩ := hTwoComposite hsGood
    have hSix : (G.filter (fun p => ¬ p ∣ A * D * Y)).card ≤
        (S.filter (fun p => p ∣ A * D * Y)).card :=
      small_seed_count_ge_large_nonseed_count hPrime hBlocksDvd hAOne hDOne hYLo hNA hND hYComposite hG
    omega
  · intro hE
    change E.card = 1 at hE
    have hYSupport := two_le_support_card hPrime ((dvd_mul_left Y X).trans hXY) hYLo hYComposite
    have hSplit : E.card + (S.filter (fun p => p ∣ Y)).card = (T.filter (fun p => p ∣ Y)).card := by
      change ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ Y)).card +
        ((T.filter (fun p => p ≤ 10 ^ 45)).filter (fun p => p ∣ Y)).card = _
      rw [Finset.filter_comm (fun p => 10 ^ 45 < p) (fun p => p ∣ Y) T,
        Finset.filter_comm (fun p => p ≤ 10 ^ 45) (fun p => p ∣ Y) T]
      simpa only [not_lt] using Finset.card_filter_add_card_filter_not
        (s := T.filter (fun p => p ∣ Y)) (fun p => 10 ^ 45 < p)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => p ∣ Y)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩

/-- The original three exceptional binary half-indices use the weaker support bound. -/
theorem core45_small_seed_support_bounds_of_seed_blocks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hBlocks : let m := padicValNat 2 n
      let s := m / 2
      ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ (¬ A.Prime ∨ ¬ D.Prime) ∧
        ((s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ D.Prime))
    (hEleven : let Y := (1 + 11 ^ n.factorization 11) / 122
      1 < Y ∧ ¬ Y.Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 18 → G.card ≤ 6 →
      N.card ≤ 1 + K.card ∧ ((m / 2 ≠ 3041 ∧ m / 2 ≠ 5147 ∧ m / 2 ≠ 5323) → N.card ≤ K.card) ∧
        ((G.filter (fun p => p ∣ Y)).card = 1 → ∃ y ∈ S, y ∣ Y) := by
  exact core45_small_seed_support_bounds_of_seed_blocks_if h hS hm4 he4 hb hCore hBlocks hEleven

/-- The checked binary blocks and a composite eleven seed bound the
   number of large primes outside the seeds by the small seed support. -/
theorem core45_small_seed_support_bounds_of_composite_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hsIndex : padicValNat 2 n / 2 ∈ binaryHalvesAt2894)
    (hEleven : let Y := (1 + 11 ^ n.factorization 11) / 122
      1 < Y ∧ ¬ Y.Prime) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 18 → G.card ≤ 6 →
      N.card ≤ 1 + K.card ∧ ((m / 2 ≠ 3041 ∧ m / 2 ≠ 5147 ∧ m / 2 ≠ 5323) → N.card ≤ K.card) ∧
        ((G.filter (fun p => p ∣ Y)).card = 1 → ∃ y ∈ S, y ∣ Y) := by
  intro P T S G m e X Y N K hCount hG
  let s := m / 2
  have hmEq : 2 * s = m := by change m % 4 = 2 at hm4; dsimp only [s]; omega
  obtain ⟨A, D, hBlocksEq, hALo, hDLo, hOneComposite, hTwoComposite⟩ :=
    binary_sophie_composite_blocks_at_2894 hsIndex
  change A * D = (2 ^ (2 * s) + 1) / 5 at hBlocksEq
  rw [hmEq] at hBlocksEq
  have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  exact core45_small_seed_support_bounds_of_seed_blocks h hS hm4 he4 hb hCore
    ⟨A, D, hBlocksEq, hOne.trans_lt hALo, hOne.trans_lt hDLo, hOneComposite, hTwoComposite⟩
    hEleven hCount hG

/-- At exponent 2894, compositeness of the normalized seed blocks bounds the
   number of large primes outside the seeds by the small seed support. -/
theorem core45_small_seed_support_bounds_at_2894 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2894) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 18 → G.card ≤ 6 →
      N.card ≤ 1 + K.card ∧ ((m / 2 ≠ 3041 ∧ m / 2 ≠ 5147 ∧ m / 2 ≠ 5323) → N.card ≤ K.card) ∧
        ((G.filter (fun p => p ∣ Y)).card = 1 → ∃ y ∈ S, y ∣ Y) := by
  intro P T S G m e X Y N K hCount hG
  have hIndex := core45_binary_half_mem_at_2894 h hS hm4 he4 hb hCore he hCount hG
  have hComposite : 1 < Y ∧ ¬ Y.Prime := by
    dsimp only [Y, e]
    rw [he]
    exact eleven_seed_composite_at_2894
  exact core45_small_seed_support_bounds_of_composite_eleven h hS hm4 he4 hb hCore
    hIndex hComposite hCount hG

/-- Three large primes outside both seeds force at least two small seed
   divisors, including one from the normalized eleven seed. -/
theorem core45_small_seed_counts_of_three_large_nonseeds_at_2894 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2894) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 →
      2 ≤ K.card ∧ ((m / 2 ≠ 3041 ∧ m / 2 ≠ 5147 ∧ m / 2 ≠ 5323) → 3 ≤ K.card) ∧
        ∃ y ∈ S, y ∣ Y := by
  intro P T S G m e X Y N K hCount hG hN
  let E := G.filter (fun p => p ∣ Y)
  let B := G.filter (fun p => p ∣ X)
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hE : E.card = 1 := by omega
  obtain ⟨hLo, hStrong, hEleven⟩ := core45_small_seed_support_bounds_at_2894
    h hS hm4 he4 hb hCore he hCount hG
  change N.card ≤ 1 + K.card at hLo
  change (m / 2 ≠ 3041 ∧ m / 2 ≠ 5147 ∧ m / 2 ≠ 5323) → N.card ≤ K.card at hStrong
  exact ⟨by omega, fun hs => hN ▸ hStrong hs, hEleven hE⟩

#print axioms core45_small_seed_support_bounds_of_seed_blocks_if
#print axioms core45_small_seed_support_bounds_of_seed_blocks
#print axioms core45_small_seed_support_bounds_of_composite_eleven
#print axioms core45_small_seed_support_bounds_at_2894
#print axioms core45_small_seed_counts_of_three_large_nonseeds_at_2894

end OMA.Erdos1052Z11SmallSeedCountsAt2894
