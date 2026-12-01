import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11ExteriorBinaryBudget
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45TwentyNoLargeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- If all prime factors of the eleven seed are small, at least nine of the
small exteriors contribute exactly one to the binary valuation. -/
theorem core45_small_binary_budget_without_large_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    E.card = 0 →
      9 ≤ U.card ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 9 + 150 * (S.card - 9) := by
  intro P T S G Y E U hE
  let e := n.factorization 11
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change e % 4 = 2 at he4
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    hP p (Finset.mem_sdiff.mp hp).1
  have hYDiv : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hEEmpty : E = ∅ := Finset.card_eq_zero.mp hE
  have hFilter : T.filter (fun p => p ∣ Y) = U := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
      have hpSmall : p ≤ 10 ^ 45 := by
        by_contra! hpBig
        have hpE : p ∈ E :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpBig⟩, hpY⟩
        simp [hEEmpty] at hpE
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpY⟩
    · intro hp
      obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpS).1, hpY⟩
  have hYProduct : (∏ p ∈ U, p) = Y := by
    simpa only [hFilter] using prime_divisor_filter_product_eq (fun p hp => (hPrime p hp).1) hYDiv
  obtain ⟨_, _, hEleven⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  change e = 382 ∨ e = 386 ∨ 838 ≤ e at hEleven
  have heLo : 382 ≤ e := by omega
  have hYLo : 10 ^ 360 < Y := calc
    _ < (1 + (11 : ℕ) ^ 382) / 122 := by decide +kernel
    _ ≤ _ := Nat.div_le_div_right (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heLo) 1)
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hUCard : 9 ≤ U.card := by
    by_contra! hTooFew
    have hProdLe : (∏ p ∈ U, p) ≤ 10 ^ 360 := calc
      _ ≤ ∏ _p ∈ U, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun p hp =>
        (Finset.mem_filter.mp (hUS hp)).2
      _ = ((10 : ℕ) ^ 45) ^ U.card := by simp
      _ ≤ ((10 : ℕ) ^ 45) ^ 8 :=
        Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ) ^ 45) (by omega)
      _ = _ := by decide +kernel
    exact hYLo.not_ge (hYProduct ▸ hProdLe)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hUWeight (p : ℕ) (hp : p ∈ U) : w p = 1 := by
    obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (Finset.mem_filter.mp hpS).1
    have hpRaw : p ∣ 1 + 11 ^ e := hpY.trans (Nat.div_dvd_of_dvd h122)
    exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
      (by simpa only [Nat.add_comm 1] using hpRaw)
  have hUSum : (∑ p ∈ U, w p) = U.card := calc
    _ = ∑ _p ∈ U, (1 : ℕ) := Finset.sum_congr rfl hUWeight
    _ = _ := by simp
  have hSmallWeight (p : ℕ) (hp : p ∈ S \ U) : w p ≤ 150 := by
    have hpHi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    by_contra! hTooLarge
    have hDvd : (2 : ℕ) ^ 151 ∣ p + 1 :=
      (pow_dvd_pow 2 (by omega : 151 ≤ w p)).trans pow_padicValNat_dvd
    have hPow : p + 1 < (2 : ℕ) ^ 151 :=
      (Nat.add_le_add_right hpHi 1).trans_lt (by decide +kernel)
    exact hPow.not_ge (Nat.le_of_dvd (Nat.succ_pos p) hDvd)
  have hRestSum : (∑ p ∈ S \ U, w p) ≤ 150 * (S \ U).card := calc
    _ ≤ ∑ _p ∈ S \ U, (150 : ℕ) := Finset.sum_le_sum hSmallWeight
    _ = _ := by simp [Nat.mul_comm]
  rw [Finset.card_sdiff_of_subset hUS] at hRestSum
  have hCards := Finset.card_le_card hUS
  have hPartition : (∑ p ∈ S \ U, w p) + ∑ p ∈ U, w p = ∑ p ∈ S, w p :=
    Finset.sum_sdiff hUS
  exact ⟨hUCard, by change (∑ p ∈ S, w p) ≤ 9 + 150 * (S.card - 9); omega⟩

/-- With exactly four large exteriors, the small-exterior valuation budget is 1059. -/
theorem core45_twenty_small_binary_budget_without_large_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 4 → E.card = 0 →
      9 ≤ U.card ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1059 := by
  intro P T S G Y E U hCount hG hE
  obtain ⟨hU, hWeight⟩ :=
    core45_small_binary_budget_without_large_eleven h hS hm4 he4 hb hCore hE
  change (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 9 + 150 * (S.card - 9) at hWeight
  have hSumCard : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  exact ⟨hU, by omega⟩

#print axioms core45_small_binary_budget_without_large_eleven
#print axioms core45_twenty_small_binary_budget_without_large_eleven

end OMA.Erdos1052Z11Core45TwentyNoLargeEleven
