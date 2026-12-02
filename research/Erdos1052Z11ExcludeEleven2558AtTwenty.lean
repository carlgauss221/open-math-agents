import Erdos1052Z11NoSmallElevenSeedAt2558
import Erdos1052Z11LatticeRows2558NoSmall
import Erdos1052Z11SmallElevenDivisorsAfter2458

namespace OMA.Erdos1052Z11ExcludeEleven2558AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NoSmallElevenSeedAt2558 (core45_eleven_seed_has_no_small_divisor_at_2558)
open OMA.Erdos1052Z11SmallSeedPackingAt2558 (core45_small_seed_packing_at_2558)
open OMA.Erdos1052Z11SingleNonseedWeightCut2558AtTwenty (core45_single_nonseed_2558_weight_le_4389_at_twenty)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetAt2558 (core45_eleven_seed_cofactor_budget_at_2558)
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558)
open OMA.Erdos1052Z11TerminalCofactorRelations2558 (terminal_cofactor_relations_at_2558)
open OMA.Erdos1052Z11TerminalLatticeLimits2558 (smallSuccessorProductLimit2558 elevenSeedHighWeight2558)
open OMA.Erdos1052Z11ElevenWeightsForLattice2558
  (small_eleven_weight_le_of_successor_product2558 terminal_eleven_weight_le_of_odd_part2558
    large_eleven_seed_successor_high2558)
open OMA.Erdos1052Z11LatticeRows2558NoSmall (terminal_lattice_no_small_at_2558)
open OMA.Erdos1052Z11SmallElevenDivisorsAfter2458 (core45_eleven_eq_2558_or_ge_2766_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- The eleven exponent 2558 is impossible with six large exteriors and
a unique large nonseed among at most twenty exteriors. -/
theorem core45_eleven_exponent_ne_2558_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2558 := by
  intro P T G m e N hCount hG hOne he
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
  have hJ : J = ∅ :=
    core45_eleven_seed_has_no_small_divisor_at_2558 h hS hm4 he4 hb hCore he hCount hG hOne
  obtain ⟨_, _, _, _, _, hProdSmall, _, _, r, hrN, hwLo, hwHi, hmEq, hmW, _, _⟩ :=
    core45_small_seed_packing_at_2558 h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change (∏ p ∈ S, (p + 1)) ≤ smallSuccessorProductLimit2558 at hProdSmall
  change N = {r} at hrN
  change 4067 ≤ w at hwLo
  change w ≤ 4389 at hwHi
  change m = W + 384 + w at hmEq
  change (m = 5314 ∧ 541 ≤ W) ∨ (m = 5318 ∧ 545 ≤ W) at hmW
  obtain ⟨u, v, hResidue, hSmallLimit, hRLimit, hCheck⟩ :=
    terminal_lattice_no_small_at_2558 hwLo hwHi
  have hmLo : 5314 ≤ m := by rcases hmW with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  have hmHi : m ≤ 5318 := by rcases hmW with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  have hWBase : 4930 - w ≤ W := by omega
  have hW11 : W11 ≤ u :=
    small_eleven_weight_le_of_successor_product2558 hProdSmall hWBase hSmallLimit
  have hrMem : r ∈ N := hrN.symm ▸ Finset.mem_singleton_self r
  have hrT : r ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hrMem).1).1
  have hrP : r ∈ P := (Finset.mem_sdiff.mp hrT).1
  have hrPrime : r.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hrP))
  have hrEleven : r ≠ 11 := by simpa using (Finset.mem_filter.mp hrP).2
  have hrNo11 : ¬ 11 ∣ r := by
    intro hD
    rcases (Nat.dvd_prime hrPrime).mp hD with hEq | hEq
    · omega
    · exact hrEleven hEq.symm
  obtain ⟨r₀, hr₀N, _, y, hyG, d, hOrder, hLink, hProduct, _⟩ :=
    core45_single_nonseed_2558_weight_le_4389_at_twenty h hS hm4 he4 hb hCore he hCount hOne
  change N = {r₀} at hr₀N
  have hrEq := Finset.singleton_inj.mp (hr₀N.symm.trans hrN)
  subst r₀
  obtain ⟨z, _, hdEq, hBudget⟩ :=
    core45_eleven_seed_cofactor_budget_at_2558 (r := r) (y := y) (d := d)
      h hS hm4 he4 hb hCore he hCount hG hOne hmHi hrN hyG hProduct
  change d = z * ∏ p ∈ J, p at hdEq
  rw [hJ, Finset.prod_empty] at hdEq
  have hYProduct : elevenSeed2558 = y * (z * 1) := by simpa only [hdEq] using hProduct
  let q := (r + 1) / 2 ^ w
  have hSucc : r + 1 = 2 ^ w * q := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  obtain ⟨t, ht, hq, hqCap, hBounds, hyCong, hzCong⟩ :=
    terminal_cofactor_relations_at_2558 (a := elevenSeedHighWeight2558 0 u v)
      hrPrime.two_le hrNo11 hOrder hLink hProduct hSucc hResidue hdEq
  have hr11 := terminal_eleven_weight_le_of_odd_part2558 hSucc (hqCap.trans_lt hRLimit)
  change e ≤ 1618 + W11 + padicValNat 11 (r + 1) + padicValNat 11 (y + 1) +
    padicValNat 11 (z + 1) at hBudget
  have hTotal : 2558 ≤ 1618 + u + v + padicValNat 11 (y + 1) + padicValNat 11 (z + 1) := by omega
  have hHigh := large_eleven_seed_successor_high2558 (j := 0)
    (by decide) (by decide) (by decide) hYProduct hTotal
  refine hCheck ht hq hqCap hBounds (hHigh.imp hyCong ?_)
  intro hz
  simpa only [Nat.cast_one, one_mul] using hzCong hz

/-- The surviving exponent is therefore at least 2766 in these exterior profiles. -/
theorem core45_single_large_nonseed_eleven_ge_2766_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2766 ≤ e := by
  intro P T G m e N hCount hG hOne
  exact (core45_eleven_eq_2558_or_ge_2766_at_twenty h hS hm4 he4 hb hCore hCount hG hOne).resolve_left
    (core45_eleven_exponent_ne_2558_at_twenty h hS hm4 he4 hb hCore hCount hG hOne)

#print axioms core45_eleven_exponent_ne_2558_at_twenty
#print axioms core45_single_large_nonseed_eleven_ge_2766_at_twenty

end OMA.Erdos1052Z11ExcludeEleven2558AtTwenty
