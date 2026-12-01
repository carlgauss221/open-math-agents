import Erdos1052Z11Core45LowElevenLinkedBinaryCases
import Erdos1052Z11Core45SixLargeLowElevenWithoutLink
import Erdos1052Z11LowElevenSuccessorWeight

namespace OMA.Erdos1052Z11Core45SixLargeElevenLinkDichotomy

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45LowElevenLinkedBinaryCases (core45_low_eleven_linked_weight_budget)
open OMA.Erdos1052Z11SixLargeLowElevenSmallWeights
  (core45_six_large_small_weight_at_382 core45_six_large_small_weight_at_386)
open OMA.Erdos1052Z11Core45SixLargeLowElevenWithoutLink
  (core45_six_large_low_eleven_exponent_without_link)
open OMA.Erdos1052Z11LowElevenSuccessorWeight (low_eleven_successor_weight_impossible)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option maxRecDepth 15000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 1500

/-- A large nonseed supplied directly by the unique large eleven factor
forces the eleven exponent past both 382 and 386. -/
theorem core45_six_large_three_nonseed_eleven_exponent_of_link {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → E.card = 1 → N.card = 3 →
      (∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1) → 838 ≤ e := by
  intro P T G m e E N hCount hG hE hN hLink
  obtain ⟨y, hyE, r, hrN, hrDiv⟩ := hLink
  let W := ∑ p ∈ T.filter (fun p => p ≤ 10 ^ 45), padicValNat 2 (p + 1)
  by_contra! heHigh
  have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
  change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
  have heLow : e = 382 ∨ e = 386 := by omega
  have hW : W ≤ 1528 := by
    rcases heLow with h382 | h386
    · exact (core45_six_large_small_weight_at_382 h hS hm4 he4 hb hCore hCount hG h382).1
    · exact (core45_six_large_small_weight_at_386 h hS hm4 he4 hb hCore hCount hG hE h386).1.trans (by decide)
  have hBudget := (core45_low_eleven_linked_weight_budget h hS hm4 he4 hb hCore
    hCount hG hE hN (show e ≤ 386 by omega) y hyE r hrN hrDiv).1
  change m / 2 ≤ 392 + W + padicValNat 2 (r + 1) at hBudget
  have hmLo : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hrPow : (2 : ℕ) ^ 737 ∣ r + 1 :=
    (pow_dvd_pow 2 (show 737 ≤ padicValNat 2 (r + 1) by omega)).trans pow_padicValNat_dvd
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hyPos : 1 ≤ y := (by decide : (1 : ℕ) ≤ 10 ^ 45).trans (Finset.mem_filter.mp hyG).2.le
  change e % 4 = 2 at he4
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hyE).2
  have hSeed : (122 * d) * y = 1 + 11 ^ e := calc
    _ = 122 * (y * d) := by ac_rfl
    _ = 122 * ((1 + 11 ^ e) / 122) := by rw [← hd]
    _ = _ := Nat.mul_div_cancel' h122
  exact low_eleven_successor_weight_impossible heLow hyPos hSeed hrDiv hrPow

/-- With two large binary factors, one large eleven factor and three large
nonseeds, the eleven exponent is high exactly when its large factor supplies
a large nonseed directly. -/
theorem core45_six_large_three_nonseed_eleven_link_iff {n b : ℕ}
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
      ((∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1) ↔ 838 ≤ e) := by
  intro P T G m e B E N hCount hG hB hE hN
  refine ⟨core45_six_large_three_nonseed_eleven_exponent_of_link h hS hm4 he4 hb hCore hCount hG hE hN, ?_⟩
  intro hHigh
  by_contra hNone
  have hNoLink : ∀ r ∈ N, ∀ y ∈ E, ¬ r ∣ y + 1 := fun r hr y hy hd => hNone ⟨y, hy, r, hr, hd⟩
  have hCases := core45_six_large_low_eleven_exponent_without_link h hS hm4 he4 hb hCore
    hCount hG hB hE hN hNoLink
  change e = 382 ∨ e = 386 at hCases
  omega

#print axioms core45_six_large_three_nonseed_eleven_exponent_of_link
#print axioms core45_six_large_three_nonseed_eleven_link_iff

end OMA.Erdos1052Z11Core45SixLargeElevenLinkDichotomy
