import Erdos1052Z11NonseedWeightsThrough2558

namespace OMA.Erdos1052Z11SingleLargeNonseedAt2458And2558

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NonseedWeightsThrough2558 (core45_single_large_nonseed_of_residue)

set_option exponentiation.threshold 4500

/-- At eleven exponent 2458, a unique large prime outside both seeds has
valuation at most 4250 and a direct supplier in the normalized eleven seed. -/
theorem core45_single_large_nonseed_at_2458 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2458) (hmLo : 5314 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4250 ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1 := by
  dsimp only
  intro hCount hG hNCard
  refine core45_single_large_nonseed_of_residue (A := 4251) (B := 2 ^ 4246)
    h hS hm4 he4 hb hCore (by omega) (by decide +kernel) ?_ hCount hG hNCard
  dsimp only
  rw [he]
  decide +kernel

/-- At eleven exponent 2558, a unique large prime outside both seeds has
valuation at most 4424 and a direct supplier in the normalized eleven seed. -/
theorem core45_single_large_nonseed_at_2558 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2558) (hmLo : 5314 ≤ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4424 ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y ∧ ¬ y ∣ 2 ^ m + 1 := by
  dsimp only
  intro hCount hG hNCard
  refine core45_single_large_nonseed_of_residue (A := 4425) (B := 2 ^ 4418)
    h hS hm4 he4 hb hCore (by omega) (by decide +kernel) ?_ hCount hG hNCard
  dsimp only
  rw [he]
  decide +kernel

end OMA.Erdos1052Z11SingleLargeNonseedAt2458And2558
