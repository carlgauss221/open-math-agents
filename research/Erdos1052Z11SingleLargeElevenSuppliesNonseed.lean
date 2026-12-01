import Erdos1052Z11SixLargeSeedCountCases
import Erdos1052Z11SixLargeElevenWeightBounds
import Erdos1052Z11ExcludeBelow2764
import Erdos1052Z11SeedSuccessorShapeBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleLargeElevenSuppliesNonseed

open scoped BigOperators
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeBelow2764 (core45_eleven_exponent_ge_2894_at_most_six_large)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.Erdos1052Z11SixLargeElevenWeightBounds (core45_single_large_eleven_seed_successor_bounds)
open OMA.Erdos1052Z11SixLargeSeedCountCases
  (core45_six_large_has_binary_nonseed_successor_divisor core45_six_large_seed_count_cases)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1600

/-- The unique large divisor of the normalized eleven seed supplies a large
exterior prime outside both seeds. -/
theorem core45_single_large_eleven_has_nonseed_successor_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → E.card = 1 → ∃ y ∈ E, ∃ r ∈ N, r ∣ y + 1 := by
  intro P T G m e Y E N hCount hG hE
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨y, hSingle⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := by rw [hSingle]; exact Finset.mem_singleton_self y
  refine ⟨y, hyE, ?_⟩
  by_contra hNone
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyE
  have hyT := (Finset.mem_filter.mp hyG).1
  obtain ⟨d, hY, _, _, hdCap, hyWeight⟩ :=
    core45_single_large_eleven_seed_successor_bounds h hS hm4 he4 hb hCore hCount hE hyG hyY
  change Y = y * d at hY
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hyRaw : y ∣ 1 + 11 ^ e := hyY.trans (Nat.div_dvd_of_dvd h122)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hyP : y ∈ P := (Finset.mem_sdiff.mp hyT).1
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hFactors (p : ℕ) (hpT : p ∈ T) (hpDiv : p ∣ y + 1) : p ∈ S := by
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
    obtain ⟨hpPrime, hp2⟩ := hP p hpP
    have hp11 : p ∉ ({11} : Finset ℕ) := (Finset.mem_filter.mp hpP).2
    refine Finset.mem_filter.mpr ⟨hpT, ?_⟩
    by_contra! hpBig
    have hpB : ¬ p ∣ 2 ^ m + 1 := fun hd => hNoB p hpPrime hp2 hp11 hd y hyP hpDiv
    have hpE : ¬ p ∣ 1 + 11 ^ e := fun hd => hNoE p hpPrime hp2 hp11 hd y hyP hpDiv
    have hpN : p ∈ N :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpBig⟩, hpB, hpE⟩
    exact hNone ⟨p, hpN, hpDiv⟩
  have hyOut : y ∉ S := fun hs => (Finset.mem_filter.mp hyG).2.not_ge (Finset.mem_filter.mp hs).2
  obtain ⟨j, hjDvd, hBound⟩ := core45_seed_successor_shape_bound h hS hm4 he4 hb hCore
    hyT (Or.inr hyRaw) (Finset.filter_subset _ _) hyOut hFactors
  have hj : j ≤ 348 :=
    ((padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1)
      (Nat.succ_ne_zero y)).mp hjDvd).trans hyWeight
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 361 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hyBound : y ≤ 2 * 11 ^ 348 * (10 ^ 194 * 10 ^ 361) := calc
    _ ≤ y + 1 := Nat.le_succ y
    _ ≤ 2 * 11 ^ j * (10 ^ 194 * ∏ p ∈ S, p) := hBound
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))
      (Nat.mul_le_mul_left _ hSProd)
  have heBound : 11 ^ e ≤ 244 * 11 ^ 348 * 10 ^ 916 := calc
    _ ≤ 1 + 11 ^ e := Nat.le_add_left _ _
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ = 122 * y * d := by rw [hY, Nat.mul_assoc]
    _ ≤ 122 * (2 * 11 ^ 348 * (10 ^ 194 * 10 ^ 361)) * 10 ^ 361 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hyBound) hdCap
    _ = _ := by decide +kernel
  have heLo : 2894 ≤ e := core45_eleven_exponent_ge_2894_at_most_six_large
    h hS hm4 he4 hb hCore hCount hG
  have hStrict : 244 * (11 : ℕ) ^ 348 * 10 ^ 916 < 11 ^ 1230 := by decide +kernel
  exact (hStrict.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 1230 ≤ e))).not_ge heBound

/-- With three large exteriors outside both seeds, different such primes
have suppliers in the binary and eleven seed supports. -/
theorem core45_three_large_nonseeds_have_binary_and_eleven_successor_divisors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 →
      ∃ p ∈ B, ∃ y ∈ E, ∃ r ∈ N, ∃ s ∈ N, p ≠ y ∧ r ≠ s ∧ r ∣ p + 1 ∧ s ∣ y + 1 := by
  intro P T G m e X Y B E N hCount hG hN
  have hCases := core45_six_large_seed_count_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨ (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hCases
  have hE : E.card = 1 := by omega
  obtain ⟨p, hp, r, hr, hrDiv⟩ := core45_six_large_has_binary_nonseed_successor_divisor
    h hS hm4 he4 hb hCore hCount hG
  obtain ⟨y, hy, s, hs, hsDiv⟩ := core45_single_large_eleven_has_nonseed_successor_divisor
    h hS hm4 he4 hb hCore hCount hG hE
  change p ∈ B at hp
  change r ∈ N at hr
  change y ∈ E at hy
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hpP := hGP (Finset.mem_of_mem_filter _ hp)
  have hyP := hGP (Finset.mem_of_mem_filter _ hy)
  have hrP := hGP (Finset.mem_of_mem_filter _ hr)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hpy : p ≠ y := by
    intro hEq
    have hpY : p ∣ Y := hEq.symm ▸ (Finset.mem_filter.mp hy).2
    exact ((hP p hpP).1.coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hpY).symm)
      (Finset.mem_filter.mp hp).2
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hrs : r ≠ s := by
    intro hEq
    have hrDiv' : r ∣ y + 1 := hEq.symm ▸ hsDiv
    exact hpy (hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
      p hpP y hyP hrDiv hrDiv')
  exact ⟨p, hp, y, hy, r, hr, s, hs, hpy, hrs, hrDiv, hsDiv⟩

#print axioms core45_single_large_eleven_has_nonseed_successor_divisor
#print axioms core45_three_large_nonseeds_have_binary_and_eleven_successor_divisors

end OMA.Erdos1052Z11SingleLargeElevenSuppliesNonseed
