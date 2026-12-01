import Erdos1052Z11Core45SixLargeSeedCases
import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Erdos1052Z11Core45ElevenExponentCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeTwoElevenExponent

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks (core45_six_large_two_nonseed_links)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45FiveLargeSeedWeight (core45_twenty_seed_weight_budget)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private distinct_mate_of_card_two from Erdos1052Z11Core45SixLargeTwoNonseedLinks

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4000

private theorem eleven_exponent_gt_of_size {e k L : ℕ}
    (hSize : (2 : ℕ) ^ L * 10 ^ 45 ≤ (1 + 11 ^ e) / 122)
    (hCut : (1 + (11 : ℕ) ^ k) / 122 < 2 ^ L * 10 ^ 45) : k < e := by
  by_contra! he
  have hPow : (11 : ℕ) ^ e ≤ 11 ^ k := Nat.pow_le_pow_right (by decide) he
  have hSeed : (1 + (11 : ℕ) ^ e) / 122 ≤ (1 + 11 ^ k) / 122 :=
    Nat.div_le_div_right (Nat.add_le_add_left hPow 1)
  exact hCut.not_ge (hSize.trans hSeed)

/-- Two large factors of the normalized eleven seed exclude the small
exponents. A lone large nonseed gives the stronger floor of 866. -/
theorem core45_six_large_two_eleven_exponent_lower_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → E.card = 2 →
      838 ≤ e ∧ (N.card = 1 → 866 ≤ e) := by
  intro P T G m e E N hCount hG hE
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let U := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hEP : E ⊆ P :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hSeedSize {r y L : ℕ} (hy : y ∈ E) (hAfter : r + 1 ≤ y) (hWeight : L ≤ w r) :
      2 ^ L * 10 ^ 45 ≤ (1 + 11 ^ e) / 122 := by
    obtain ⟨y', hy', hNe, _⟩ := distinct_mate_of_card_two hE hy
    have hyPrime : y.Prime := (hP y (hEP hy)).1
    have hy'Prime : y'.Prime := (hP y' (hEP hy')).1
    have hy'G : y' ∈ G := Finset.mem_of_mem_filter _ hy'
    have hDiv : y * y' ∣ (1 + 11 ^ e) / 122 :=
      Nat.Prime.dvd_mul_of_dvd_ne hNe hyPrime hy'Prime
        (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy').2
    have hPow : (11 : ℕ) ^ 2 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have hYPos : 0 < (1 + (11 : ℕ) ^ e) / 122 := Nat.div_pos (by omega) (by decide)
    have hrPow : (2 : ℕ) ^ w r ∣ r + 1 := pow_padicValNat_dvd
    have hLy : (2 : ℕ) ^ L ≤ y :=
      (Nat.pow_le_pow_right (by decide) hWeight).trans
        ((Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hAfter)
    exact (Nat.mul_le_mul hLy (Finset.mem_filter.mp hy'G).2.le).trans (Nat.le_of_dvd hYPos hDiv)
  have hOne (hN : N.card = 1) : 866 ≤ e := by
    obtain ⟨r, hrN, y, hyE, hAfter, _, _, _⟩ :=
      (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hN
    change r ∈ N at hrN
    change y ∈ E at hyE
    have hNSingle : N = {r} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrN) (by simp [hN])).symm
    obtain ⟨hU, hBudget⟩ := core45_twenty_seed_weight_budget h hS hm4 he4 hb hCore hCount
    change U.card ≤ 20 - G.card at hU
    change m ≤ 379 + (G.card - N.card) + (U.card + 150 * (20 - G.card - U.card)) +
      ∑ p ∈ N, w p at hBudget
    rw [hG, hN, hNSingle, Finset.sum_singleton] at hBudget
    have hrWeight : 2830 ≤ w r := by omega
    have heLo : 863 < e :=
      eleven_exponent_gt_of_size (hSeedSize hyE hAfter hrWeight) (by decide +kernel)
    omega
  refine ⟨?_, hOne⟩
  rcases core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG with
    hThree | hOther | hTwo | hOther
  · exact (by decide : 838 ≤ 866).trans (hOne hThree.2.2)
  · have hOtherE : E.card = 1 := hOther.2.1
    omega
  · obtain ⟨_, _, _, _, r, _, y, hyE, _, _, _, _, _, _, _, _, _, _, _, _, hrWeight, _,
      hAfter, _, _, _, _, _, _⟩ :=
      core45_six_large_two_nonseed_links h hS hm4 he4 hb hCore hCount hG hTwo.1 hTwo.2.2
    change y ∈ E at hyE
    change m - m / 4 - 2488 ≤ w r at hrWeight
    have hrLo : 1498 ≤ w r := by omega
    have heLo : 478 < e :=
      eleven_exponent_gt_of_size (hSeedSize hyE hAfter hrLo) (by decide +kernel)
    have heCases : e = 382 ∨ e = 386 ∨ 838 ≤ e :=
      (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    omega
  · have hOtherE : E.card = 1 := hOther.2.1
    omega

#print axioms core45_six_large_two_eleven_exponent_lower_bounds

end OMA.Erdos1052Z11Core45SixLargeTwoElevenExponent
