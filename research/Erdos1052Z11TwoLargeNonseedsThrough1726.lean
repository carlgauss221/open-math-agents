import Erdos1052Z11SixLargeElevenCasesThrough1726
import Erdos1052Z11SixLargeNormalizedElevenChain
import Erdos1052Z11SixLargeNonseedSupplierFacts
import Erdos1052Z11ShortElevenChainResidue

namespace OMA.Erdos1052Z11TwoLargeNonseedsThrough1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenCasesThrough1726 (core45_eleven_cases_through_1726_at_six_large)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 4000

private theorem single_nonseed_residues {e : ℕ} (he : e = 1574 ∨ e = 1646 ∨ e = 1658) :
    let Y := (1 + 11 ^ e) / 122
    0 < Y ∧ Y ≤ ((2 : ℕ) ^ 3500 - 4) * 2 ^ 2250 ∧
      Y % (2 ^ 3500) + 4 * 2 ^ 2250 < 2 ^ 3500 := by
  rcases he with rfl | rfl | rfl <;> decide +kernel

/-- Through eleven exponent 1726, the exterior window requires at least two
large primes that divide neither seed. -/
theorem core45_two_large_nonseeds_through_1726 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 6 → 2 ≤ N.card
  intro hCount hG
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨_, _, _, hNonempty, _, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  change m ≤ 1408 + ∑ p ∈ N, padicValNat 2 (p + 1) at hBudget
  by_contra! hSmall
  have hOne : N.card = 1 := by
    have hPos : 1 ≤ N.card := Finset.one_le_card.mpr hNonempty
    omega
  obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hOne
  have hr : r ∈ N := hrEq.symm ▸ Finset.mem_singleton_self r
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
  have heCases : e = 1574 ∨ e = 1646 ∨ e = 1658 :=
    core45_eleven_cases_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  obtain ⟨hYPos, hYBound, hYRes⟩ := single_nonseed_residues heCases
  have hPow : (2 : ℕ) ^ 3500 ∣ r + 1 :=
    (pow_dvd_pow 2 (by omega : 3500 ≤ padicValNat 2 (r + 1))).trans pow_padicValNat_dvd
  exact no_terminal_of_chain_of_residue (by decide +kernel) hPow hYPos hYBound hYRes hyY
    (Or.inl ⟨Nat.lt_of_succ_le hry, hrDvd⟩)

end OMA.Erdos1052Z11TwoLargeNonseedsThrough1726
