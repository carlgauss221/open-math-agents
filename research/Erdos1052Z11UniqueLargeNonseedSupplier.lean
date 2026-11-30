import Erdos1052Z11FiveLargeElevenSupplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueLargeNonseedSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

/-- With one large prime outside both seeds, its binary weight makes it too
large for a binary seed divisor to supply it. -/
theorem core45_unique_large_nonseed_supplier {n b r y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    S.card ≤ 12 → G.card ≤ 6 → r ∈ G → y ∈ G → r ≠ y →
    (¬ r ∣ 2 ^ m + 1) → (¬ r ∣ 1 + 11 ^ e) → y ∣ 1 + 11 ^ e →
    (∀ x ∈ G, x ≠ r → x ∣ 2 ^ m + 1 ∨ x = y) →
    2 ^ (m - 2172) ∣ r + 1 ∧ r < y ∧ r ∣ y + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change S.card ≤ 12 → G.card ≤ 6 → r ∈ G → y ∈ G → r ≠ y →
    (¬ r ∣ 2 ^ m + 1) → (¬ r ∣ 1 + 11 ^ e) → y ∣ 1 + 11 ^ e →
    (∀ x ∈ G, x ≠ r → x ∣ 2 ^ m + 1 ∨ x = y) →
    2 ^ (m - 2172) ∣ r + 1 ∧ r < y ∧ r ∣ y + 1
  intro hSCount hGCount hrG hyG _ hrNotB hrNotE hyE hType
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hGP {p : ℕ} (hp : p ∈ G) : p ∈ P :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have hyWeight : w y = 1 := by
    obtain ⟨hyPrime, hyTwo⟩ := hP y (hGP hyG)
    exact binary_weight_of_even_seed hyPrime hyTwo (by omega : e % 2 = 0)
      (by simpa only [Nat.add_comm] using hyE)
  have hRestWeight {x : ℕ} (hx : x ∈ G.erase r) : w x = 1 := by
    obtain ⟨hxNe, hxG⟩ := Finset.mem_erase.mp hx
    rcases hType x hxG hxNe with hxB | rfl
    · obtain ⟨hxPrime, hxTwo⟩ := hP x (hGP hxG)
      exact binary_weight_of_even_seed hxPrime hxTwo (by omega : m % 2 = 0) hxB
    · exact hyWeight
  have hRestCount : (G.erase r).card ≤ 5 := by
    rw [Finset.card_erase_of_mem hrG]
    omega
  have hRestSum : (∑ x ∈ G.erase r, w x) ≤ 5 := calc
    _ = ∑ _x ∈ G.erase r, 1 := Finset.sum_congr rfl (fun _ hx => hRestWeight hx)
    _ = (G.erase r).card := by simp
    _ ≤ 5 := hRestCount
  have hSmallSum : (∑ p ∈ S, w p) ≤ 12 * 149 := calc
    _ ≤ ∑ _p ∈ S, 149 := Finset.sum_le_sum fun p hp =>
      binary_weight_le_of_bound (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        (by decide +kernel)
    _ = S.card * 149 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hSCount
  have hPartition : (∑ p ∈ S, w p) + (∑ p ∈ G, w p) = ∑ p ∈ T, w p := by
    simpa only [S, G, not_le] using
      Finset.sum_filter_add_sum_filter_not T (fun p => p ≤ (10 : ℕ) ^ 45) w
  have hErase : (∑ p ∈ G.erase r, w p) + w r = ∑ p ∈ G, w p :=
    Finset.sum_erase_add G w hrG
  have hTotal : m = (∑ p ∈ T, w p) + 379 :=
    exterior_binary_weight hP E hm4 he4 hb hCP
  have hrPow : (2 : ℕ) ^ (m - 2172) ∣ r + 1 :=
    (pow_dvd_pow 2 (by omega : m - 2172 ≤ w r)).trans pow_padicValNat_dvd
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨q, hqG, hrq, hrqDvd⟩ :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore
      (Finset.mem_filter.mpr ⟨hrG, hrNotB, hrNotE⟩)
  have hqAboveBinary : (2 : ℕ) ^ (m / 2 + 1) < q :=
    (Nat.pow_lt_pow_right (by decide) (by omega : m / 2 + 1 < m - 2172)).trans_le
      ((Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hrq)
  have hqNotB : ¬ q ∣ 2 ^ m + 1 := by
    intro hDiv
    have hqPrime := (hP q (hGP hqG)).1
    obtain ⟨A, B, hEq, hALo, hBLo, hAHi, hBHi, _, _⟩ :=
      binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
    rw [hEq] at hDiv
    rcases hqPrime.dvd_mul.mp hDiv with hqA | hqB
    · exact hqAboveBinary.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hALo) hqA).trans hAHi)
    · exact hqAboveBinary.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hBLo) hqB).trans hBHi)
  have hqy := (hType q hqG (by omega : q ≠ r)).resolve_left hqNotB
  subst q
  exact ⟨hrPow, hrq, hrqDvd⟩

#print axioms core45_unique_large_nonseed_supplier

end OMA.Erdos1052Z11UniqueLargeNonseedSupplier
