import Erdos1052Z11SixLargeElevenSupplier
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeShortElevenBinaryBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SixLargeNonseedBudget
  (core45_six_large_nonseed_budget_of_large_eleven)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts
  (core45_nonseed_supplier_facts_of_high_m)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix
open private large_eleven_supplier_of_weight_budget from Erdos1052Z11SixLargeElevenSupplier

set_option exponentiation.threshold 1400

/-- With a short eleven exponent and at most six large exteriors,
the binary exponent is less than 10000. -/
theorem core45_m_lt_10000_of_short_eleven_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → padicValNat 2 n < 10000 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → G.card ≤ 6 → m < 10000
  intro hCount hG
  by_contra! hmHigh
  change e = 382 ∨ e = 386 at heShort
  have hElevenSizes : (10 : ℕ) ^ 361 < Y ∧ 1 + 11 ^ e < 2 ^ 1336 := by
    dsimp only [Y]
    rcases heShort with h382 | h386
    · rw [h382]
      decide +kernel
    · rw [h386]
      decide +kernel
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (hP p (Finset.mem_sdiff.mp hp).1).1
  obtain ⟨hJoint, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hYProd : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hJoint
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 361 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  obtain ⟨y, hyOutside, hyY⟩ := exists_factor_outside_prefix
    (Finset.filter_subset _ _) hTPrime hYProd (hSProd.trans_lt hElevenSizes.1)
  obtain ⟨hyT, hyOutside⟩ := Finset.mem_sdiff.mp hyOutside
  have hyBig : 10 ^ 45 < y :=
    lt_of_not_ge fun hSmall => hyOutside (Finset.mem_filter.mpr ⟨hyT, hSmall⟩)
  have hyG : y ∈ G := Finset.mem_filter.mpr ⟨hyT, hyBig⟩
  have hyPrime := hTPrime y hyT
  have hy122 := (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt hyBig
  have hyE : y ∣ 1 + 11 ^ e := (eleven_normalized_dvd_iff he4 hyPrime hy122).mp hyY
  have hyNotB : ¬ y ∣ 2 ^ m + 1 := by
    intro hyB
    have hyX := (binary_normalized_dvd_iff hm4 hyPrime ((by decide : 5 ≤ 122).trans_lt hy122)).mpr hyB
    exact hyPrime.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm hyX
  obtain ⟨hNonempty, hNCount, hBudget⟩ := core45_six_large_nonseed_budget_of_large_eleven
    h hS hm4 he4 hb hCore hCount hG hyG hyE hyNotB
  obtain ⟨hPrime, hNext, hNoBinary, hBinaryBound⟩ :=
    core45_nonseed_supplier_facts_of_high_m h hS hm4 he4 hb hCore hmHigh
  obtain ⟨r, _, q, _, hqE, hrq, hWeight⟩ :=
    large_eleven_supplier_of_weight_budget hmHigh hNonempty hNCount hBudget
      hPrime hNext hNoBinary hBinaryBound
  have hWeightPow : (2 : ℕ) ^ (m / 3 - 724) ∣ r + 1 :=
    (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  have hqLower : (2 : ℕ) ^ 1336 < q :=
    (Nat.pow_lt_pow_right (by decide) (by omega : 1336 < m / 3 - 724)).trans_le
      ((Nat.le_of_dvd (Nat.succ_pos r) hWeightPow).trans hrq)
  exact hqLower.not_ge ((Nat.le_of_dvd (by positivity) hqE).trans hElevenSizes.2.le)

#print axioms core45_m_lt_10000_of_short_eleven_six_large

end OMA.Erdos1052Z11SixLargeShortElevenBinaryBound
