import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Erdos1052Z11SingleLargeNonseedAt2458And2558
import Erdos1052Z11LargeNonseedOddPartShape
import Erdos1052Z11ElevenTerminalOddPart
import Erdos1052Z11SingleNonseedCandidatesAt2458
import Erdos1052Z11SingleNonseedCandidatesAt2558

namespace OMA.Erdos1052Z11SingleNonseedWeightCutsAt2458And2558

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764 (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11SingleLargeNonseedAt2458And2558
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558
open OMA.Erdos1052Z11LargeNonseedOddPartShape (core45_large_nonseed_odd_part_shape_at_2446)
open OMA.Erdos1052Z11ElevenTerminalOddPart (terminal_odd_part_le)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2458 (no_large_nonseed_prime_candidate_at_2458)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2558 (no_large_nonseed_prime_candidate_at_2558)

private def oddPartLimit (Y w : ℕ) : ℕ := (2 * Y / (2 ^ w - Y % 2 ^ w) + 1) / 2 ^ w

private theorem small_weight_of_excluded_odd_parts {n b Y lo hi : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 < 2764) (hY : (1 + 11 ^ n.factorization 11) / 122 = Y)
    (hBounds : ∀ {w}, lo ≤ w → w ≤ hi →
      0 < Y % 2 ^ w ∧ oddPartLimit Y w ≤ 22644518167181855207)
    (hExclude : ∀ {w j A r : ℕ}, lo ≤ w → w ≤ hi → j ≤ 18 →
      A ∈ farTwoFreeMultiplierList → 11 ^ j * A ≤ oddPartLimit Y w →
      r = 2 ^ w * (11 ^ j * A) - 1 → r % 3 = 1 → r.Prime → False) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    (5314 ≤ m → T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ hi ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1) →
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) < lo ∧ (m = 5314 ∨ m = 5318) ∧
        m ≤ 384 + W + padicValNat 2 (r + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  change (5314 ≤ m → T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ hi ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1) →
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) < lo ∧ (m = 5314 ∨ m = 5318) ∧
        m ≤ 384 + W + padicValNat 2 (r + 1)
  intro hSupplier hCount hG
  obtain ⟨_, hOne, hmCases, _, _, _, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore heHi hCount hG
  change m = 5314 ∨ m = 5318 at hmCases
  obtain ⟨r, hrOnly, hwHi, y, hyG, hry, hrDiv, hyY, hyNotBinary⟩ :=
    hSupplier (by omega) hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change w ≤ hi at hwHi
  have prime_of_mem_T (p : ℕ) (hpT : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  have hwCut : w < lo := by
    by_contra! hwLo
    have hrN : r ∈ N := hrOnly.symm ▸ Finset.mem_singleton_self r
    have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrN).1).1
    have hrPrime := prime_of_mem_T r hrT
    have hrMod := core45_exterior_mod_three h hS hm4 hb hCore r hrT
    let q := (r + 1) / 2 ^ w
    have hPowDvd : 2 ^ w ∣ r + 1 := pow_padicValNat_dvd
    have hrPow : r + 1 = 2 ^ w * q := by
      dsimp only [q]
      rw [Nat.mul_comm, Nat.div_mul_cancel hPowDvd]
    obtain ⟨k, hkEq⟩ := hrDiv
    have hkEq' : y + 1 = k * r := by simpa only [Nat.mul_comm] using hkEq
    have hk : 2 ≤ k := by
      by_contra! hSmall
      have hKr : k * r ≤ r := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show k ≤ 1 by omega)
      omega
    obtain ⟨d, hdEq⟩ := hyY
    obtain ⟨hResidue, hCap⟩ := hBounds hwLo hwHi
    have hQBound : q ≤ oddPartLimit Y w := terminal_odd_part_le
      (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hrPrime.two_le hk hkEq' hdEq hrPow hResidue
    obtain ⟨j, A, hj, hA, hShape⟩ := core45_large_nonseed_odd_part_shape_at_2446
      h hS hm4 he4 hb hCore hrT hrPow (hQBound.trans hCap)
    have hrEq : r = 2 ^ w * (11 ^ j * A) - 1 := by rw [← hShape, ← hrPow, Nat.add_sub_cancel]
    rw [hShape] at hQBound
    exact hExclude hwLo hwHi hj hA hQBound hrEq hrMod hrPrime
  obtain ⟨hyT, hyLarge⟩ := Finset.mem_filter.mp hyG
  have hyRaw : y ∣ 1 + 11 ^ e := (eleven_normalized_dvd_iff he4 (prime_of_mem_T y hyT)
    ((by decide +kernel : 122 < 10 ^ 45).trans hyLarge)).mp (hY ▸ hyY)
  obtain ⟨_, _, hBudget⟩ := core45_six_large_nonseed_budget_of_small_weight (B := W)
    h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNotBinary le_rfl
  change m ≤ (379 + W + 5) + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  rw [hrOnly, Finset.sum_singleton] at hBudget
  exact ⟨r, hrOnly, hwCut, hmCases, by omega⟩

/-- At eleven exponent 2458, the unique large prime outside both seeds has
successor weight at most 4216. The small primes supply the remaining weight. -/
theorem core45_single_nonseed_2458_weight_and_small_total {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2458) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4216 ∧
        ((m = 5314 ∧ 714 ≤ W) ∨ (m = 5318 ∧ 718 ≤ W)) := by
  dsimp only
  intro hCount hG
  have hY : (1 + 11 ^ n.factorization 11) / 122 = elevenSeed2458 := by rw [he, elevenSeed2458]
  obtain ⟨r, hr, hw, hm, hTotal⟩ := small_weight_of_excluded_odd_parts
    (Y := elevenSeed2458) (lo := 4217) (hi := 4250) h hS hm4 he4 hb hCore (by omega) hY
      (fun hwLo hwHi => by
        obtain ⟨hResidue, hCap⟩ := odd_part_limit_at_2458 hwLo hwHi
        exact ⟨hResidue, hCap.trans (by decide +kernel)⟩)
      no_large_nonseed_prime_candidate_at_2458
      (fun hmLo hCount hG hOne => by
        simpa only [hY] using core45_single_large_nonseed_at_2458
          h hS hm4 he4 hb hCore he hmLo hCount hG hOne)
      hCount hG
  refine ⟨r, hr, by omega, ?_⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨hm, by omega⟩
  · exact Or.inr ⟨hm, by omega⟩

/-- At eleven exponent 2558, the unique large prime outside both seeds has
successor weight at most 4389. The small primes supply the remaining weight. -/
theorem core45_single_nonseed_2558_weight_and_small_total {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4389 ∧
        ((m = 5314 ∧ 541 ≤ W) ∨ (m = 5318 ∧ 545 ≤ W)) := by
  dsimp only
  intro hCount hG
  have hY : (1 + 11 ^ n.factorization 11) / 122 = elevenSeed2558 := by rw [he, elevenSeed2558]
  obtain ⟨r, hr, hw, hm, hTotal⟩ := small_weight_of_excluded_odd_parts
    (Y := elevenSeed2558) (lo := 4390) (hi := 4424) h hS hm4 he4 hb hCore (by omega) hY
      (fun hwLo hwHi => by
        obtain ⟨hResidue, hCap⟩ := odd_part_limit_at_2558 hwLo hwHi
        exact ⟨hResidue, hCap.trans (by decide +kernel)⟩)
      no_large_nonseed_prime_candidate_at_2558
      (fun hmLo hCount hG hOne => by
        simpa only [hY] using core45_single_large_nonseed_at_2558
          h hS hm4 he4 hb hCore he hmLo hCount hG hOne)
      hCount hG
  refine ⟨r, hr, by omega, ?_⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨hm, by omega⟩
  · exact Or.inr ⟨hm, by omega⟩

#print axioms core45_single_nonseed_2458_weight_and_small_total
#print axioms core45_single_nonseed_2558_weight_and_small_total

end OMA.Erdos1052Z11SingleNonseedWeightCutsAt2458And2558
