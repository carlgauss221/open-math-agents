import Erdos1052Z11TwoLargeSeedExteriors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorBinaryBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExactBalanceValuations (exact_of_balance)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11TwoLargeSeedExteriors (core45_two_large_seed_exteriors)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000

/-- A prime that divides an even-exponent seed contributes one factor of two
to its successor. -/
theorem binary_weight_of_even_seed {p a j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : j % 2 = 0) (hDvd : p ∣ a ^ j + 1) : padicValNat 2 (p + 1) = 1 := by
  have hOdd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hMod : p % 4 = 1 := by
    by_contra h
    exact no_even_seed_of_mod_four hp (by omega) hj hDvd
  have hNonzero := Nat.succ_ne_zero p
  have hTwo : 2 ∣ p + 1 := by omega
  have hNoFour : ¬ 2 ^ 2 ∣ p + 1 := by
    change ¬ 4 ∣ p + 1
    omega
  have hLo := (Nat.prime_two.dvd_iff_one_le_factorization hNonzero).mp hTwo
  have hHi : (p + 1).factorization 2 < 2 := lt_of_not_ge fun h =>
    hNoFour ((Nat.prime_two.pow_dvd_iff_le_factorization hNonzero).mpr h)
  rw [← Nat.factorization_def _ Nat.prime_two]
  exact Nat.le_antisymm (Nat.le_of_lt_succ hHi) hLo

private theorem core_binary_weight :
    ∀ b ∈ partners, (∑ p ∈ coreWith2179742219647188991 b, padicValNat 2 (p + 1)) = 379 := by
  decide +kernel

private theorem exterior_binary_weight {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    m = (∑ p ∈ P \ coreWith2179742219647188991 b, padicValNat 2 (p + 1)) + 379 := by
  have hVal := (exact_of_balance hP E hm4 he4).1
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at hVal
  simp only [Nat.factorization_def _ Nat.prime_two] at hVal
  rw [← Finset.sum_sdiff hCore, core_binary_weight b hb] at hVal
  exact hVal.symm

private theorem exists_large_weight_after_insert {T U : Finset ℕ} {w : ℕ → ℕ}
    {m d A p q : ℕ} (hCount : T.card ≤ 14) (hU : U ⊆ T) (hSize : U.card = d)
    (hSum : (∑ u ∈ U, w u) ≤ A)
    (hpT : p ∈ T) (hqT : q ∈ T) (hpq : p ≠ q) (hpU : p ∉ U) (hqU : q ∉ U)
    (hpW : w p = 1) (hqW : w q = 1)
    (hVal : m = (∑ t ∈ T, w t) + 379) (hBudget : 381 + A < m) :
    ∃ r ∈ T, r ∉ U ∧ r ≠ p ∧ r ≠ q ∧ m ≤ 381 + A + (12 - d) * w r := by
  let W := insert p (insert q U)
  let V := T \ W
  have hpNo : p ∉ insert q U := by simp [hpq, hpU]
  have hW : W ⊆ T := Finset.insert_subset hpT (Finset.insert_subset hqT hU)
  have hWSize : W.card = d + 2 := by
    rw [show W = insert p (insert q U) from rfl,
      Finset.card_insert_of_notMem hpNo, Finset.card_insert_of_notMem hqU, hSize]
  have hWSum : (∑ x ∈ W, w x) ≤ A + 2 := by
    rw [show W = insert p (insert q U) from rfl,
      Finset.sum_insert hpNo, Finset.sum_insert hqU, hpW, hqW]
    omega
  have hVCard : V.card ≤ 12 - d := by
    rw [show V = T \ W from rfl, Finset.card_sdiff_of_subset hW, hWSize]
    omega
  have hSplit : m = (∑ x ∈ V, w x) + (∑ x ∈ W, w x) + 379 := by
    rw [hVal, show V = T \ W from rfl, Finset.sum_sdiff hW]
  have hVNE : V.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty] at hSplit
    omega
  obtain ⟨r, hr, hMax⟩ := V.exists_max_image w hVNE
  have hVSum : (∑ x ∈ V, w x) ≤ (12 - d) * w r := by
    calc
      (∑ x ∈ V, w x) ≤ ∑ _x ∈ V, w r := Finset.sum_le_sum hMax
      _ = V.card * w r := by simp
      _ ≤ (12 - d) * w r := Nat.mul_le_mul_right _ hVCard
  obtain ⟨hrT, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hOut : r ≠ p ∧ r ≠ q ∧ r ∉ U := by
    simpa [W, not_or] using hrOut
  exact ⟨r, hrT, hOut.2.2, hOut.1, hOut.2.1, by omega⟩

/-- In a window of fourteen exteriors, subtracting a small prefix and
one contributor from each seed leaves an exterior prime with the stated valuation budget. -/
theorem core45_binary_budget_after_prefix {n b d A : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) (hBudget : 381 + A < padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 14 →
    (∃ U ⊆ T, U.card = d ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ A) →
    ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p ≠ q ∧ r ≠ p ∧ r ≠ q ∧
      p ∣ (2 ^ m + 1) / 5 ∧ q ∣ (1 + 11 ^ e) / 122 ∧ 10 ^ 52 < p ∧ 10 ^ 39 < q ∧
      m ≤ 381 + A + (12 - d) * padicValNat 2 (r + 1) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  change T.card ≤ 14 →
    (∃ U ⊆ T, U.card = d ∧ (∀ p ∈ U, p < 10 ^ 39) ∧
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ A) → _
  intro hCount hPrefix
  obtain ⟨U, hU, hSize, hSmall, hSum⟩ := hPrefix
  obtain ⟨p, hp, q, hq, hpq, hpX, hqY, hpLarge, hqLarge, _, _⟩ :=
    core45_two_large_seed_exteriors h hS hm4 he4 hb hCore he382 hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hVal : m = (∑ p ∈ T, padicValNat 2 (p + 1)) + 379 :=
    exterior_binary_weight hP E hm4 he4 hb hCoreP
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hpB := hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hqF := hqY.trans (Nat.div_dvd_of_dvd h122)
  have hqF' : q ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hqF
  obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hp).1
  obtain ⟨hqPrime, hqTwo⟩ := hP q (Finset.mem_sdiff.mp hq).1
  have hpVal := binary_weight_of_even_seed hpPrime hpTwo (by omega) hpB
  have hqVal := binary_weight_of_even_seed hqPrime hqTwo (by omega) hqF'
  have hpU : p ∉ U := fun hpU => (hSmall p hpU).not_ge
    ((by decide : 10 ^ 39 ≤ (10 ^ 52 : ℕ)).trans hpLarge.le)
  have hqU : q ∉ U := fun hqU => (hSmall q hqU).not_ge hqLarge.le
  obtain ⟨r, hr, _, hrp, hrq, hBound⟩ :=
    exists_large_weight_after_insert hCount hU hSize hSum hp hq hpq hpU hqU hpVal hqVal hVal hBudget
  exact ⟨p, hp, q, hq, r, hr, hpq, hrp, hrq, hpX, hqY, hpLarge, hqLarge, hBound⟩

end OMA.Erdos1052Z11ExteriorBinaryBudget
