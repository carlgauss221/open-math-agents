import Erdos1052Z11BinaryCasesThrough1954
import Erdos1052Z11CompositeSeedBlocksThrough1954
import Erdos1052Z11NonseedWeightsThrough1954
import Erdos1052Z11SmallSeedPrimePacking
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallSeedCountsThrough1954

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryCasesThrough1954 (core45_binary_half_mem_through_1954_at_six_large)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1954
  (binary_sophie_composite_blocks_through_1954 eleven_seed_composite_through_1954)
open OMA.Erdos1052Z11NonseedWeightsThrough1954 (core45_large_nonseed_window_through_1954)
open OMA.Erdos1052Z11SmallSeedPrimePacking (small_seed_count_ge_large_nonseed_count)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private two_le_support_card disjoint_support_of_coprime from Erdos1052Z11SmallSeedPrimePacking

set_option exponentiation.threshold 2300

private theorem one_le_support_card {T : Finset ℕ} {x : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : x ∣ ∏ p ∈ T, p) (hX : 1 < x) :
    1 ≤ (T.filter (fun p => p ∣ x)).card := by
  let D := T.filter (fun p => p ∣ x)
  change 1 ≤ D.card
  by_contra! hFew
  have hD : D = ∅ := Finset.card_eq_zero.mp (by omega)
  have hProd : (∏ p ∈ D, p) = x := prime_divisor_filter_product_eq hPrime hDvd
  rw [hD, Finset.prod_empty] at hProd
  omega

private theorem card_seed_support_mul {T : Finset ℕ} {x y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : x * y ∣ ∏ p ∈ T, p) :
    (T.filter (fun p => p ∣ x * y)).card =
      (T.filter (fun p => p ∣ x)).card + (T.filter (fun p => p ∣ y)).card := by
  have hFilter : T.filter (fun p => p ∣ x * y) =
      T.filter (fun p => p ∣ x) ∪ T.filter (fun p => p ∣ y) := by
    ext p
    by_cases hp : p ∈ T
    · simpa only [Finset.mem_filter, Finset.mem_union, hp, true_and] using (hPrime p hp).dvd_mul
    · simp [hp]
  rw [hFilter, Finset.card_union_of_disjoint (disjoint_support_of_coprime hPrime
    (coprime_of_mul_dvd_prime_product hPrime hDvd))]

private theorem small_seed_count_with_one_composite_binary_block {T : Finset ℕ} {A B Y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : A * B * Y ∣ ∏ p ∈ T, p)
    (hA : 1 < A) (hB : 1 < B) (hY : 1 < Y)
    (hNAB : ¬ A.Prime ∨ ¬ B.Prime) (hNY : ¬ Y.Prime)
    (hG : (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6) :
    let X := A * B * Y
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    (G.filter (fun p => ¬ p ∣ X)).card ≤ 1 + (S.filter (fun p => p ∣ X)).card := by
  let X := A * B * Y
  let D := T.filter (fun p => p ∣ X)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change (G.filter (fun p => ¬ p ∣ X)).card ≤ 1 + (S.filter (fun p => p ∣ X)).card
  have hDvdAB : A * B ∣ ∏ p ∈ T, p := (dvd_mul_right (A * B) Y).trans hDvd
  have hDvdA : A ∣ ∏ p ∈ T, p := (dvd_mul_right A B).trans hDvdAB
  have hDvdB : B ∣ ∏ p ∈ T, p := (dvd_mul_left B A).trans hDvdAB
  have hDvdY : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y (A * B)).trans hDvd
  have hAB : 3 ≤ (T.filter (fun p => p ∣ A * B)).card := by
    rw [card_seed_support_mul hPrime hDvdAB]
    rcases hNAB with hNA | hNB
    · have hTwo := two_le_support_card hPrime hDvdA hA hNA
      have hOne := one_le_support_card hPrime hDvdB hB
      omega
    · have hOne := one_le_support_card hPrime hDvdA hA
      have hTwo := two_le_support_card hPrime hDvdB hB hNB
      omega
  have hFive : 5 ≤ D.card := by
    change 5 ≤ (T.filter (fun p => p ∣ A * B * Y)).card
    rw [card_seed_support_mul hPrime hDvd]
    have hTwo := two_le_support_card hPrime hDvdY hY hNY
    omega
  have hSplit : (G.filter (fun p => p ∣ X)).card + (S.filter (fun p => p ∣ X)).card = D.card := by
    change ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ X)).card +
      ((T.filter (fun p => p ≤ 10 ^ 45)).filter (fun p => p ∣ X)).card = D.card
    rw [Finset.filter_comm (fun p => 10 ^ 45 < p) (fun p => p ∣ X) T,
      Finset.filter_comm (fun p => p ≤ 10 ^ 45) (fun p => p ∣ X) T]
    simpa only [D, not_lt] using Finset.card_filter_add_card_filter_not (s := D) (fun p => 10 ^ 45 < p)
  have hLarge := Finset.card_filter_add_card_filter_not (s := G) (fun p => p ∣ X)
  change G.card ≤ 6 at hG
  omega

/-- In the two eleven-exponent cases below 2362, at least two small exterior
primes divide one of the normalized seeds. -/
theorem core45_at_least_two_small_seed_primes_of_e1906_or1954 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 1906 ∨ n.factorization 11 = 1954) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let K := S.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5 ∨
      p ∣ (1 + 11 ^ n.factorization 11) / 122)
    T.card ≤ 18 → G.card ≤ 6 → 2 ≤ K.card := by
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
  change T.card ≤ 18 → G.card ≤ 6 → 2 ≤ K.card
  change m % 4 = 2 at hm4
  change e = 1906 ∨ e = 1954 at heCases
  intro hCount hG
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hsCases := core45_binary_half_mem_through_1954_at_six_large
    h hS hm4 he4 hb hCore (by change e ≤ 1954; omega) hCount hG
  obtain ⟨A, B, hAB, hALo, hBLo, hNAB, hBoth⟩ := binary_sophie_composite_blocks_through_1954 hsCases
  have hX : A * B = X := by dsimp only [X]; rwa [← hmEq]
  obtain ⟨hYLo, hNY⟩ := eleven_seed_composite_through_1954 heCases
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlocks : A * B * Y ∣ ∏ p ∈ T, p := hX.symm ▸ hXY
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rcases heCases with he | he <;> rw [he] <;> decide +kernel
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
  obtain ⟨hNLo, hNCap⟩ := core45_large_nonseed_window_through_1954 h hS hm4 he4 hb hCore heCases hCount hG
  change 2 ≤ N.card at hNLo
  change N.card = 2 → m ≤ 8208 at hNCap
  have hAOne : 1 < A := (by decide : (1 : ℕ) ≤ 10 ^ 361).trans_lt hALo
  have hBOne : 1 < B := (by decide : (1 : ℕ) ≤ 10 ^ 361).trans_lt hBLo
  by_cases hsExceptional : s = 5147 ∨ s = 5323 ∨ s = 5479
  · have hmHigh : 8208 < m := by omega
    have hNThree : 3 ≤ N.card := by
      by_contra! hNFew
      exact hmHigh.not_ge (hNCap (by omega))
    have hPack := small_seed_count_with_one_composite_binary_block hPrime hBlocks
      hAOne hBOne hYLo hNAB hNY hG
    have hBound : N.card ≤ 1 + K.card := (Finset.card_le_card hNSub).trans
      (hPack.trans (Nat.add_le_add_left (Finset.card_le_card hKSub) 1))
    omega
  · obtain ⟨hNA, hNB⟩ := hBoth (by omega : s ≠ 5147 ∧ s ≠ 5323 ∧ s ≠ 5479)
    have hPack := small_seed_count_ge_large_nonseed_count hPrime hBlocks
      hAOne hBOne hYLo hNA hNB hNY hG
    exact hNLo.trans ((Finset.card_le_card hNSub).trans (hPack.trans (Finset.card_le_card hKSub)))

end OMA.Erdos1052Z11SmallSeedCountsThrough1954
