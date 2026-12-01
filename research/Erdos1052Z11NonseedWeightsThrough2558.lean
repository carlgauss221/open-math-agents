import Erdos1052Z11NonseedWeightsThrough1954

namespace OMA.Erdos1052Z11NonseedWeightsThrough2558

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NonseedWeightsThrough1954 (core45_large_nonseed_bounds_of_terminal_caps)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)

set_option exponentiation.threshold 9000

private theorem eleven_terminal_data {e : ℕ}
    (he : e = 2362 ∨ e = 2446 ∨ e = 2458 ∨ e = 2558) :
    let Y := (1 + 11 ^ e) / 122
    0 < Y ∧ Y + 1 ≤ (2 : ℕ) ^ 8843 ∧
      Y ≤ ((2 : ℕ) ^ 4425 - 4) * 2 ^ 4418 ∧ Y % (2 ^ 4425) + 4 * 2 ^ 4418 < 2 ^ 4425 := by
  rcases he with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The four eleven exponents impose binary exponent bounds when there are
one or two large primes outside both seeds. -/
theorem core45_one_or_two_large_nonseed_bounds_through_2558 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heCases : n.factorization 11 = 2362 ∨ n.factorization 11 = 2446 ∨
      n.factorization 11 = 2458 ∨ n.factorization 11 = 2558) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → (N.card = 1 → m ≤ 5832) ∧ (N.card = 2 → m ≤ 10256) := by
  dsimp only
  intro hCount hG
  have hmRel := core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hmHi : padicValNat 2 n < 14793 := by omega
  exact (core45_large_nonseed_bounds_of_terminal_caps (L := 8843) (A := 4425) (B := 2 ^ 4418)
    h hS hm4 he4 hb hCore (by omega) (by omega) (by decide) (by decide +kernel)
    (eleven_terminal_data heCases) hCount hG).2

/-- The unique large nonseed has a direct normalized eleven supplier and carries
the remaining binary successor weight. -/
theorem core45_single_large_nonseed_with_eleven_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmLo : 5006 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
      ∃ r, N = {r} ∧ m ≤ 1408 + padicValNat 2 (r + 1) ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
    ∃ r, N = {r} ∧ m ≤ 1408 + padicValNat 2 (r + 1) ∧
      ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1
  change 5006 ≤ m at hmLo
  intro hCount hG hNCard
  obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hNCard
  have hr : r ∈ N := hrEq.symm ▸ Finset.mem_singleton_self r
  obtain ⟨_, _, _, _, _, hBudget⟩ := core45_six_large_nonseed_weight_budget_1408
    h hS hm4 he4 hb hCore hCount hG
  change m ≤ 1408 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  rw [hrEq, Finset.sum_singleton] at hBudget
  obtain ⟨hPrime, hNext, hNotAbsorb, _⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by change 12 * (0 + 6) ≤ m; omega)
  obtain ⟨y, hy, hry, hrDvd⟩ := hNext r hr
  have hyNotN : y ∉ N := by
    intro hyN
    have hEq : y = r := by simpa only [hrEq, Finset.mem_singleton] using hyN
    omega
  have hyNotB : ¬ y ∣ 2 ^ m + 1 :=
    hNotAbsorb r hr (by change m / 3 - 0 ≤ padicValNat 2 (r + 1); omega) y hy hrDvd
  have hyRaw : y ∣ 1 + 11 ^ e := by
    by_contra hyNotY
    exact hyNotN (Finset.mem_filter.mpr ⟨hy, hyNotB, hyNotY⟩)
  have hyLo : 122 < y :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hy).2
  have hyY : y ∣ Y := (eleven_normalized_dvd_iff he4 (hPrime y hy).1 hyLo).2 hyRaw
  exact ⟨r, hrEq, hBudget, y, hy, Nat.lt_of_succ_le hry, hrDvd, hyY, hyNotB⟩

/-- A residue bound for the normalized eleven seed caps the successor
valuation of a unique large prime outside both seeds. -/
theorem core45_single_large_nonseed_of_residue {n b A B : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmLo : 5006 ≤ padicValNat 2 n) (hMod : 5 ≤ (2 : ℕ) ^ A)
    (hResidue : let Y := (1 + 11 ^ n.factorization 11) / 122
      0 < Y ∧ Y ≤ ((2 : ℕ) ^ A - 4) * B ∧ Y % (2 ^ A) + 4 * B < 2 ^ A) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ A - 1 ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1 := by
  dsimp only
  intro hCount hG hN
  obtain ⟨r, hr, _, y, hy, hry, hrDvd, hyY, hyNotB⟩ :=
    core45_single_large_nonseed_with_eleven_supplier h hS hm4 he4 hb hCore hmLo hCount hG hN
  have hrW : padicValNat 2 (r + 1) ≤ A - 1 := by
    by_contra! hrHigh
    obtain ⟨hYPos, hYSize, hYRem⟩ := hResidue
    have hPow : (2 : ℕ) ^ A ∣ r + 1 :=
      (pow_dvd_pow 2 (by omega : A ≤ padicValNat 2 (r + 1))).trans pow_padicValNat_dvd
    exact no_terminal_of_chain_of_residue hMod hPow hYPos hYSize hYRem hyY
      (Or.inl ⟨hry, hrDvd⟩)
  exact ⟨r, hr, hrW, y, hy, hry, hrDvd, hyY, hyNotB⟩

/-- At eleven exponent 2362, a unique large prime outside both seeds has
valuation at most 4086 and a direct supplier in the normalized eleven seed. -/
theorem core45_single_large_nonseed_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) (hmLo : 5314 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4086 ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1 := by
  dsimp only
  intro hCount hG hNCard
  refine core45_single_large_nonseed_of_residue (A := 4087) (B := 2 ^ 4078)
    h hS hm4 he4 hb hCore (by omega) (by decide +kernel) ?_ hCount hG hNCard
  dsimp only
  rw [he]
  decide +kernel

#print axioms core45_single_large_nonseed_with_eleven_supplier
#print axioms core45_single_large_nonseed_of_residue

end OMA.Erdos1052Z11NonseedWeightsThrough2558
