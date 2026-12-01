import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Erdos1052Z11CompositeSeedBlocksThrough2558
import Erdos1052Z11SmallSeedCountsThrough1954
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixPrimeSeedSupportBelow2764

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764 (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough2558 (eleven_seed_composite_through_2558)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private plusBlock minusBlock row_checks not_prime_of_block_check
  from Erdos1052Z11EarlyBinarySophieComposites
open private squarefree_prime_product from Erdos1052Z11TwoSeedResidues
open private two_le_support_card from Erdos1052Z11SmallSeedPrimePacking
open private card_seed_support_mul from Erdos1052Z11SmallSeedCountsThrough1954

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8000

private theorem prime_factors_eq_support {T : Finset ℕ} {x : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : x ∣ ∏ p ∈ T, p) :
    x.primeFactors = T.filter (fun p => p ∣ x) := calc
  x.primeFactors = (∏ p ∈ T.filter (fun p => p ∣ x), p).primeFactors :=
    congrArg Nat.primeFactors (prime_divisor_filter_product_eq hPrime hDvd).symm
  _ = _ := Nat.primeFactors_prod fun p hp => hPrime p (Finset.mem_of_mem_filter _ hp)

/-- In the six-large window below eleven exponent 2764, the normalized seeds
have six distinct prime divisors. Each normalized Sophie Germain block and
the normalized eleven seed contributes exactly two. -/
theorem core45_six_prime_seed_support_below_2764 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let A := plusBlock (m / 2)
    let B := minusBlock (m / 2)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 →
      (m = 5314 ∨ m = 5318) ∧ (e = 2446 ∨ e = 2458 ∨ e = 2558) ∧ A * B = X ∧
      (X * Y).primeFactors ⊆ T ∧ Squarefree (X * Y) ∧ (X * Y).primeFactors.card = 6 ∧
      A.primeFactors.card = 2 ∧ B.primeFactors.card = 2 ∧ Y.primeFactors.card = 2 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let A := plusBlock s
  let B := minusBlock s
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let D := T.filter (fun p => p ∣ X * Y)
  change T.card ≤ 18 → G.card ≤ 6 →
    (m = 5314 ∨ m = 5318) ∧ (e = 2446 ∨ e = 2458 ∨ e = 2558) ∧ A * B = X ∧
    (X * Y).primeFactors ⊆ T ∧ Squarefree (X * Y) ∧ (X * Y).primeFactors.card = 6 ∧
    A.primeFactors.card = 2 ∧ B.primeFactors.card = 2 ∧ Y.primeFactors.card = 2
  intro hCount hG
  obtain ⟨heCases, hN, hmCases, hK, _, _, hGExact⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change N.card = 1 at hN
  change K.card = 1 at hK
  change G.card = 6 at hGExact
  change m = 5314 ∨ m = 5318 at hmCases
  have hsCases : s = 2657 ∨ s = 2659 := by dsimp only [s]; omega
  have hsMem : s ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} :
      Finset ℕ) := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
  obtain ⟨hABDouble, hACheck, hBCheck⟩ := row_checks hsMem (by omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hAB : A * B = X := by
    dsimp only [X]
    rwa [← hmEq]
  have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  have hALo : 1 < A := hOne.trans_lt hACheck.1
  have hBLo : 1 < B := hOne.trans_lt hBCheck.1
  have hNA : ¬ A.Prime := not_prime_of_block_check hACheck
  have hNB : ¬ B.Prime := not_prime_of_block_check hBCheck
  obtain ⟨hYLo, hNY⟩ := eleven_seed_composite_through_2558 (Or.inr heCases)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlocks : A * B * Y ∣ ∏ p ∈ T, p := hAB.symm ▸ hXY
  have hDvdAB : A * B ∣ ∏ p ∈ T, p := (dvd_mul_right (A * B) Y).trans hBlocks
  have hDvdA : A ∣ ∏ p ∈ T, p := (dvd_mul_right A B).trans hDvdAB
  have hDvdB : B ∣ ∏ p ∈ T, p := (dvd_mul_left B A).trans hDvdAB
  have hDvdY : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hXY
  have hCardA := two_le_support_card hPrime hDvdA hALo hNA
  have hCardB := two_le_support_card hPrime hDvdB hBLo hNB
  have hCardY := two_le_support_card hPrime hDvdY hYLo hNY
  have hCardD : D.card = (T.filter (fun p => p ∣ A)).card + (T.filter (fun p => p ∣ B)).card +
      (T.filter (fun p => p ∣ Y)).card := by
    dsimp only [D]
    rw [← hAB, card_seed_support_mul hPrime hBlocks, card_seed_support_mul hPrime hDvdAB]
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hNSub : N ⊆ G.filter (fun p => ¬ p ∣ X * Y) := by
    intro p hp
    obtain ⟨hpG, hpX, hpY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpG, fun hpSeed => ?_⟩
    rcases (hPrime p (Finset.mem_filter.mp hpG).1).dvd_mul.mp hpSeed with hx | hy
    · exact hpX (hx.trans (Nat.div_dvd_of_dvd hFive))
    · exact hpY (hy.trans (Nat.div_dvd_of_dvd h122))
  have hKSub : S.filter (fun p => p ∣ X * Y) ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, (hPrime p (Finset.mem_filter.mp hpS).1).dvd_mul.mp hpSeed⟩
  have hDSplit : (G.filter (fun p => p ∣ X * Y)).card +
      (S.filter (fun p => p ∣ X * Y)).card = D.card := by
    change ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ X * Y)).card +
      ((T.filter (fun p => p ≤ 10 ^ 45)).filter (fun p => p ∣ X * Y)).card = D.card
    rw [Finset.filter_comm (fun p => 10 ^ 45 < p) (fun p => p ∣ X * Y) T,
      Finset.filter_comm (fun p => p ≤ 10 ^ 45) (fun p => p ∣ X * Y) T]
    simpa only [D, not_lt] using
      Finset.card_filter_add_card_filter_not (s := D) (fun p => 10 ^ 45 < p)
  have hGLarge := Finset.card_filter_add_card_filter_not (s := G) (fun p => p ∣ X * Y)
  have hNBound := Finset.card_le_card hNSub
  have hKBound := Finset.card_le_card hKSub
  have hDHi : D.card ≤ 6 := by omega
  refine ⟨hmCases, heCases, hAB, ?_, (squarefree_prime_product hPrime).squarefree_of_dvd hXY,
    ?_, ?_, ?_, ?_⟩
  · rw [prime_factors_eq_support hPrime hXY]
    exact Finset.filter_subset _ _
  · rw [prime_factors_eq_support hPrime hXY]
    change D.card = 6
    omega
  · rw [prime_factors_eq_support hPrime hDvdA]
    omega
  · rw [prime_factors_eq_support hPrime hDvdB]
    omega
  · rw [prime_factors_eq_support hPrime hDvdY]
    omega

#print axioms core45_six_prime_seed_support_below_2764

end OMA.Erdos1052Z11SixPrimeSeedSupportBelow2764
