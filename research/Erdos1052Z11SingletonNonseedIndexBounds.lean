import Erdos1052Z11FiveLargeNonseedWeightBudget
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11SixLargeShortEleven
import Erdos1052Z11SeedExponentRatios

namespace OMA.Erdos1052Z11SingletonNonseedIndexBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11FiveLargeNonseedWeightBudget
  (core45_far_large_nonseed_weight_budget core45_near_large_nonseed_weight_budget)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_max_nonseed_eleven_supplier_of_five_large)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)
open OMA.Erdos1052Z11SeedExponentRatios (binary_exponent_le_of_power_le_eleven)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

private theorem singleton_nonseed_index_bounds_of_budget {n b d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → G.card ≤ 5 → N.card = 1 →
      m ≤ d + (∑ p ∈ N, padicValNat 2 (p + 1)) →
      15051 * (2 * (m / 2) - (d - 5)) ≤ 104140 * (e / 2) ∧
        (2 ≤ V.card → 15051 * (2 * (m / 2) - (d - 155)) ≤ 104140 * (e / 2)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let V := G.filter (fun p => p ∣ Y)
  let j := m - d
  change T.card ≤ 18 → G.card ≤ 5 → N.card = 1 →
      m ≤ d + (∑ p ∈ N, padicValNat 2 (p + 1)) →
      15051 * (2 * (m / 2) - (d - 5)) ≤ 104140 * (e / 2) ∧
        (2 ≤ V.card → 15051 * (2 * (m / 2) - (d - 155)) ≤ 104140 * (e / 2))
  intro hCount hG hN hBudget
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have he838 : 838 ≤ e := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨r, hrN, y, hyG, hyRaw, hry, _⟩ :=
    core45_max_nonseed_eleven_supplier_of_five_large h hS hm4 he4 hb hCore he838 hCount hG
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))
  have hyBig : 122 < y :=
    (by decide : 122 ≤ (10 : ℕ) ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyY : y ∣ Y := (eleven_normalized_dvd_iff he4 (hPrime y hyG) hyBig).mpr hyRaw
  have hyV : y ∈ V := Finset.mem_filter.mpr ⟨hyG, hyY⟩
  have hSingleton : N = {r} := by
    obtain ⟨q, hOne⟩ := Finset.card_eq_one.mp hN
    have hrq : r = q := Finset.mem_singleton.mp (hOne ▸ hrN)
    simpa only [hrq] using hOne
  rw [hSingleton, Finset.sum_singleton] at hBudget
  have hj : j ≤ padicValNat 2 (r + 1) := by dsimp only [j]; omega
  have hjDvd : (2 : ℕ) ^ j ∣ r + 1 := (pow_dvd_pow 2 hj).trans pow_padicValNat_dvd
  have hjSize : (2 : ℕ) ^ j ≤ y := (Nat.le_of_dvd (Nat.succ_pos r) hjDvd).trans hry
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hSeedFactorLe {a : ℕ} (ha : a ∣ Y) : 61 * a ≤ 11 ^ e := by
    have hRawMul : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
    have haRaw : 122 * a ∣ 1 + 11 ^ e := by
      rw [← hRawMul]
      exact Nat.mul_dvd_mul_left 122 ha
    have hSize := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ e) haRaw
    have hOne : 1 ≤ (11 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide)
    omega
  have hTranslate {k : ℕ} (hPow : (2 : ℕ) ^ (j + k) ≤ 11 ^ e) :
      15051 * (2 * (m / 2) - (d - k)) ≤ 104140 * (e / 2) := by
    have hRel := binary_exponent_le_of_power_le_eleven hPow
    dsimp only [j] at hRel
    omega
  constructor
  · apply hTranslate (k := 5)
    rw [pow_add]
    calc
      _ ≤ y * 61 := Nat.mul_le_mul hjSize (by decide)
      _ = 61 * y := Nat.mul_comm _ _
      _ ≤ 11 ^ e := hSeedFactorLe hyY
  · intro hVCard
    have hEraseCard : 0 < (V.erase y).card := by
      have hCard := Finset.card_erase_add_one hyV
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hEraseCard
    obtain ⟨hzNe, hzV⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzG, hzY⟩ := Finset.mem_filter.mp hzV
    have hyzY : y * z ∣ Y :=
      ((Nat.coprime_primes (hPrime y hyG) (hPrime z hzG)).mpr hzNe.symm).mul_dvd_of_dvd_of_dvd hyY hzY
    have hzBig := (Finset.mem_filter.mp hzG).2
    have hScale : (2 : ℕ) ^ 155 ≤ 61 * z :=
      (by decide +kernel : (2 : ℕ) ^ 155 ≤ 61 * 10 ^ 45).trans
        (Nat.mul_le_mul_left 61 hzBig.le)
    apply hTranslate (k := 155)
    rw [pow_add]
    calc
      _ ≤ y * (61 * z) := Nat.mul_le_mul hjSize hScale
      _ = 61 * (y * z) := by ac_rfl
      _ ≤ 11 ^ e := hSeedFactorLe hyzY

/-- The far weight budget and a singleton nonseed give the two lower bounds,
with the stronger bound available when two large eleven factors contribute. -/
theorem core45_far_singleton_nonseed_index_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let s := m / 2
    let t := e / 2
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → G.card ≤ 5 → N.card = 1 →
      15051 * (2 * s - 1789) ≤ 104140 * t ∧
        (2 ≤ V.card → 15051 * (2 * s - 1639) ≤ 104140 * t) := by
  dsimp only
  intro hCount hG hN
  exact singleton_nonseed_index_bounds_of_budget (d := 1794) h hS hm4 he4 hb hCore hCount hG hN
    (core45_far_large_nonseed_weight_budget h hS hm4 he4 hb hCore hAbsent hCount hG)

/-- The same singleton bounds with the close-profile weight budget. -/
theorem core45_near_singleton_nonseed_index_bounds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let s := m / 2
    let t := e / 2
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let V := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → G.card ≤ 5 → N.card = 1 →
      15051 * (2 * s - 1859) ≤ 104140 * t ∧
        (2 ≤ V.card → 15051 * (2 * s - 1709) ≤ 104140 * t) := by
  dsimp only
  intro hCount hG hN
  exact singleton_nonseed_index_bounds_of_budget (d := 1864) h hS hm4 he4 hb hCore hCount hG hN
    (core45_near_large_nonseed_weight_budget h hS hm4 he4 hb hCore hc hcD hCount hG)

#print axioms core45_far_singleton_nonseed_index_bounds
#print axioms core45_near_singleton_nonseed_index_bounds

end OMA.Erdos1052Z11SingletonNonseedIndexBounds
