import Erdos1052Z11FiveLargeNonseedWeightBudget
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11SixLargeShortEleven
import Erdos1052Z11SeedExponentRatios

namespace OMA.Erdos1052Z11FiveLargeStrongerLowerRelation

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeNonseedWeightBudget
  (core45_far_large_nonseed_weight_budget core45_near_large_nonseed_weight_budget)
open OMA.Erdos1052Z11FiveLargeSupportDistribution
  (core45_five_large_support_distribution eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FiveLargeElevenSupplier
  (core45_direct_eleven_supplier_of_unique_large_nonseed core45_large_nonseed_has_successor_supplier
   core45_max_nonseed_eleven_supplier_of_five_large)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers
  (high_weight_nonseed_supplier_not_binary two_nonseed_suppliers_bound_eleven)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)
open OMA.Erdos1052Z11SeedExponentRatios (binary_exponent_le_of_power_le_eleven)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

private theorem stronger_lower_relation_of_weight_budget {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hdLo : 1794 ≤ d) (hdHi : d ≤ 1864) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 5 → m ≤ d + ∑ p ∈ N, padicValNat 2 (p + 1) →
      15051 * (2 * (m / 2) - (m / 2) / 2 - (d + 6)) ≤ 104140 * (e / 2) := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let k := m - m / 4 - (d + 5)
  change T.card ≤ 18 → G.card ≤ 5 → m ≤ d + ∑ p ∈ N, w p →
    15051 * (2 * (m / 2) - (m / 2) / 2 - (d + 6)) ≤ 104140 * (e / 2)
  intro hCount hG hBudget
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have he838 : 838 ≤ e := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : 122 ≤ (10 : ℕ) ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hPower : (2 : ℕ)^k ≤ 1 + 11 ^ e := by
    by_cases hOne : N.card ≤ 1
    · obtain ⟨r, _, y, _, _, _, hy, hry, hDvd, _⟩ :=
        core45_direct_eleven_supplier_of_unique_large_nonseed h hS hm4 he4 hb hCore he838 hCount hG hOne
      have hk : k ≤ m - 2320 := by dsimp only [k]; omega
      exact ((Nat.pow_le_pow_right Nat.zero_lt_two hk).trans
        (Nat.le_of_dvd (Nat.succ_pos r) hDvd)).trans
        (hry.trans (Nat.le_of_dvd (by positivity) hy))
    have hCards : E.card = 1 ∧ N.card = 2 := by
      rcases core45_five_large_support_distribution h hS hm4 he4 hb hCore hCount hG with hTwo | hOneE | hOneB
      · exact hTwo.2
      · exact False.elim (hOne hOneE.2.2.le)
      · exact False.elim (hOne hOneB.2.2.le)
    by_cases hHigh : ∀ p ∈ N, m / 4 + 6 ≤ w p
    · obtain ⟨r, q, hrq, hPair⟩ := Finset.card_eq_two.mp hCards.2
      obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hCards.1
      have hrN : r ∈ N := by rw [hPair]; simp
      have hqN : q ∈ N := by rw [hPair]; simp
      have hyE : y ∈ E := by rw [hSingleton]; simp
      have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
      have hyDvd : y ∣ 1 + 11 ^ e :=
        (eleven_normalized_dvd_iff he4 (hPrime y hyG) (hBig y hyG)).mp (Finset.mem_filter.mp hyE).2
      have hSupplier (p : ℕ) (hp : p ∈ N) :
          ∃ z ∈ ({r, q, y} : Finset ℕ), p + 1 ≤ z ∧ p ∣ z + 1 := by
        obtain ⟨z, hzG, hPZ, hpDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hp
        have hpPos : 0 < p := (hPrime p (Finset.mem_of_mem_filter _ hp)).pos
        have hzPrime := hPrime z hzG
        have hzB : ¬ z ∣ 2 ^ m + 1 :=
          high_weight_nonseed_supplier_not_binary hm4 hmLo hpPos hzPrime hpDvd (hHigh p hp)
        refine ⟨z, ?_, hPZ, hpDvd⟩
        by_cases hzE : z ∣ 1 + 11 ^ e
        · have hzMem : z ∈ E := Finset.mem_filter.mpr ⟨hzG,
            (eleven_normalized_dvd_iff he4 hzPrime (hBig z hzG)).mpr hzE⟩
          rw [hSingleton, Finset.mem_singleton] at hzMem
          simp [hzMem]
        · have hzN : z ∈ N := Finset.mem_filter.mpr ⟨hzG, hzB, hzE⟩
          rw [hPair] at hzN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzN ⊢
          rcases hzN with hzR | hzQ
          · exact Or.inl hzR
          · exact Or.inr (Or.inl hzQ)
      have hrG := Finset.mem_of_mem_filter _ hrN
      have hqG := Finset.mem_of_mem_filter _ hqN
      have hWeight : k + 2 < w r + w q := by
        rw [hPair, Finset.sum_pair hrq] at hBudget
        dsimp only [k]
        omega
      exact (two_nonseed_suppliers_bound_eleven (hPrime r hrG) (hPrime q hqG)
        (by have := hBig r hrG; omega) (by have := hBig q hqG; omega)
        hrq (hSupplier r hrN) (hSupplier q hqN) hWeight).trans
        (Nat.le_of_dvd (by positivity) hyDvd)
    · push Not at hHigh
      obtain ⟨q, hqN, hqSmall⟩ := hHigh
      obtain ⟨r, _, y, _, hyDvd, hOrder, hMax⟩ :=
        core45_max_nonseed_eleven_supplier_of_five_large h hS hm4 he4 hb hCore he838 hCount hG
      have hErase : (N.erase q).card ≤ 1 := by rw [Finset.card_erase_of_mem hqN, hCards.2]
      have hSum : (∑ p ∈ N.erase q, w p) ≤ w r := calc
        _ ≤ ∑ _p ∈ N.erase q, w r := Finset.sum_le_sum
          (fun p hp => hMax p (Finset.mem_of_mem_erase hp))
        _ = (N.erase q).card * w r := by simp
        _ ≤ _ := by simpa only [one_mul] using Nat.mul_le_mul_right (w r) hErase
      rw [← Finset.sum_erase_add N w hqN] at hBudget
      have hrW : k ≤ w r := by dsimp only [k]; omega
      have hrDvd : 2 ^ k ∣ r + 1 := (Nat.pow_dvd_pow 2 hrW).trans pow_padicValNat_dvd
      exact (Nat.le_of_dvd (Nat.succ_pos r) hrDvd).trans
        (hOrder.trans (Nat.le_of_dvd (by positivity) hyDvd))
  have hkPos : 0 < k := by dsimp only [k]; omega
  have hHalfPower : (2 : ℕ) ^ (k - 1) * 2 ≤ 11 ^ e * 2 := calc
    _ = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel hkPos]
    _ ≤ 1 + 11 ^ e := hPower
    _ ≤ _ := by have : 1 ≤ (11 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide); omega
  have hRelations := binary_exponent_le_of_power_le_eleven
    ((Nat.mul_le_mul_right_iff (by decide : 0 < (2 : ℕ))).mp hHalfPower)
  dsimp only [k] at hRelations
  omega

/-- The sharper small-exterior weight budget strengthens the lower relation in the far case. -/
theorem core45_far_five_large_stronger_lower_relation {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      15051 * (2 * s - s / 2 - 1800) ≤ 104140 * t := by
  dsimp only
  intro hCount hG
  exact stronger_lower_relation_of_weight_budget (d := 1794) h hS hm4 he4 hb hCore
    (by decide) (by decide) hCount hG
    (core45_far_large_nonseed_weight_budget h hS hm4 he4 hb hCore hAbsent hCount hG)

/-- The same lower relation with the close-profile weight budget. -/
theorem core45_near_five_large_stronger_lower_relation {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let s := padicValNat 2 n / 2
    let t := n.factorization 11 / 2
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      15051 * (2 * s - s / 2 - 1870) ≤ 104140 * t := by
  dsimp only
  intro hCount hG
  exact stronger_lower_relation_of_weight_budget (d := 1864) h hS hm4 he4 hb hCore
    (by decide) (by decide) hCount hG
    (core45_near_large_nonseed_weight_budget h hS hm4 he4 hb hCore hc hcD hCount hG)

#print axioms core45_far_five_large_stronger_lower_relation
#print axioms core45_near_five_large_stronger_lower_relation

end OMA.Erdos1052Z11FiveLargeStrongerLowerRelation
