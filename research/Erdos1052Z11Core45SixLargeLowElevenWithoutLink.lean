import Erdos1052Z11Core45SixLargeNoElevenLinkCases
import Erdos1052Z11Core45SixLargeNoElevenLinkExponent
import Erdos1052Z11SixLargeHighElevenUnlinkedResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SixLargeLowElevenWithoutLink

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11Core45SixLargeNoElevenLinkCases
  (core45_six_large_without_eleven_link_index_cases)
open OMA.Erdos1052Z11Core45SixLargeNoElevenLinkExponent
  (core45_eleven_successor_power_constraints_without_link)
open OMA.Erdos1052Z11SixLargeHighElevenUnlinkedResidues
  (high_eleven_unlinked_seed_product_impossible)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1500

/-- In the six-large case with two binary factors, one eleven factor and
three nonseeds, the absence of a large successor divisor of the eleven
factor forces the eleven exponent to be 382 or 386. -/
theorem core45_six_large_low_eleven_exponent_without_link {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 → E.card = 1 → N.card = 3 →
      (∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1) → e = 382 ∨ e = 386 := by
  intro P T G m e B E N hCount hG hB hE hN hNoLink
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  let U := S.filter (fun p => p ∣ Y)
  let d := ∏ p ∈ U, p
  obtain ⟨⟨_, _, hCases, hHighCard⟩, _⟩ :=
    core45_six_large_without_eleven_link_index_cases h hS hm4 he4 hb hCore
      hCount hG hB hE hN hNoLink
  change e = 382 ∨ e = 386 ∨ e = 838 ∨ e = 842 at hCases
  rcases hCases with hLow | hLow | hHigh
  · exact Or.inl hLow
  · exact Or.inr hLow
  exfalso
  have hUCard : U.card = 4 := (hHighCard hHigh).1
  have hd : d ≤ 10 ^ 180 := calc
    _ ≤ ∏ _p ∈ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)).2
    _ = _ := by rw [Finset.prod_const, ← pow_mul, hUCard]
  have hProd := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  have hConstraints :=
    core45_eleven_successor_power_constraints_without_link h hS hm4 he4 hb hCore hE hNoLink hProd
  change d ∣ Y ∧ ∃ j, (11 : ℕ) ^ j ∣ 1 + 122 * d ∧ 11 ^ e ≤ 244 * 11 ^ j * 10 ^ 194 * 10 ^ 503 at hConstraints
  obtain ⟨hdY, j, hj, hPower⟩ := hConstraints
  have hBudget : 11 ^ e ≤ 244 * 11 ^ j * 10 ^ 697 := by
    simpa only [Nat.mul_assoc, ← pow_add, show 194 + 503 = 697 by decide] using hPower
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have ht : (e / 2).Prime :=
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.2 hE
  change e % 4 = 2 at he4
  have htOdd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have heEq : 2 * (e / 2) = e := by omega
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hpMod (p : ℕ) (hp : p ∈ U) : p ≡ 1 [MOD 4 * (e / 2)] := by
    obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
    have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpS
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hpT
    have hpPrime := (hP p hpP).1
    have hpFloor := (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP p hpP hpOut).1
    have hpRaw : p ∣ 1 + (11 : ℕ) ^ (2 * (e / 2)) := by
      rw [heEq]
      exact hpY.trans (Nat.div_dvd_of_dvd h122)
    have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime
      (by omega : 61 < p) ht htOdd hpRaw
    have hZero : p - 1 ≡ 0 [MOD 4 * (e / 2)] := Nat.modEq_zero_iff_dvd.mpr hOrder
    simpa only [Nat.sub_add_cancel hpPrime.one_le, Nat.zero_add] using hZero.add_right 1
  have hProdMod (V : Finset ℕ) (hVU : V ⊆ U) : (∏ p ∈ V, p) ≡ 1 [MOD 4 * (e / 2)] := by
    induction V using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
    | @insert p V hp ih =>
      rw [Finset.prod_insert hp]
      simpa only [Nat.mul_one] using
        (hpMod p (hVU (Finset.mem_insert_self p V))).mul (ih ((Finset.subset_insert p V).trans hVU))
  exact high_eleven_unlinked_seed_product_impossible hHigh hd hdY (hProdMod U le_rfl) hj hBudget

#print axioms core45_six_large_low_eleven_exponent_without_link

end OMA.Erdos1052Z11Core45SixLargeLowElevenWithoutLink
