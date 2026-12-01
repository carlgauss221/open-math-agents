import Erdos1052Z11ExcludeExceptionalTerminalAt2458
import Erdos1052Z11TerminalCofactorRelations2458
import Erdos1052Z11TerminalLatticeChecks2458
import Erdos1052Z11ElevenWeightsForLattice2458
import Erdos1052Z11ExcludeNearAt2446AtTwenty

namespace OMA.Erdos1052Z11ExcludeEleven2458AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeExceptionalTerminalAt2458 (core45_single_nonseed_weight_le_4185_at_2458)
open OMA.Erdos1052Z11SingleNonseedWeightCut2458AtTwenty
  (core45_single_nonseed_2458_weight_le_4216_at_twenty)
open OMA.Erdos1052Z11ElevenSeedCofactorBudgetAt2458 (core45_eleven_seed_cofactor_budget_at_2458)
open OMA.Erdos1052Z11TerminalCofactorRelations2458 (terminal_cofactor_relations_at_2458)
open OMA.Erdos1052Z11TerminalLatticeChecks2458
  (terminal_lattice_bounds_at_2458 terminal_lattice_false_at_2458)
open OMA.Erdos1052Z11ElevenWeightsForLattice2458
  (small_eleven_weight_le_389 terminal_r_eleven_weight_le_105 high_eleven_seed_successor_at_2458)
open OMA.Erdos1052Z11ExcludeNearAt2446AtTwenty (core45_single_large_nonseed_eleven_ge_2458_at_twenty)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- With a unique large nonseed and six large primes among at most twenty
exteriors, the normalized eleven seed cannot have exponent 2458. -/
theorem core45_eleven_exponent_ne_2458_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2458 := by
  intro P T G m e N hCount hG hOne he
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let W11 := ∑ p ∈ S, padicValNat 11 (p + 1)
  obtain ⟨_, hSCard, _, hJ, r, hrN, hwLo, hwHi, _, _, hmW⟩ :=
    core45_single_nonseed_weight_le_4185_at_2458 h hS hm4 he4 hb hCore he hCount hG hOne
  let w := padicValNat 2 (r + 1)
  change S.card = 14 at hSCard
  change J = ∅ at hJ
  change N = {r} at hrN
  change 4067 ≤ w at hwLo
  change w ≤ 4185 at hwHi
  change (m = 5314 ∧ 745 ≤ W) ∨ (m = 5318 ∧ 749 ≤ W) at hmW
  have hmHi : m ≤ 5318 := by rcases hmW with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega
  have hWLo : 745 ≤ W := by rcases hmW with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega
  have hW11 : W11 ≤ 389 :=
    small_eleven_weight_le_389 hSCard.le (fun _ hp => (Finset.mem_filter.mp hp).2) hWLo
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
    core45_single_nonseed_2458_weight_le_4216_at_twenty h hS hm4 he4 hb hCore he hCount hOne
  change N = {r₀} at hr₀N
  have hrEq := Finset.singleton_inj.mp (hr₀N.symm.trans hrN)
  subst r₀
  obtain ⟨z, _, hdEq, hBudget⟩ :=
    core45_eleven_seed_cofactor_budget_at_2458 (r := r) (y := y) (d := d)
      h hS hm4 he4 hb hCore he hCount hG hOne hmHi hrN hyG hProduct
  change d = z * ∏ p ∈ J, p at hdEq
  rw [hJ, Finset.prod_empty, Nat.mul_one] at hdEq
  change e ≤ 1618 + W11 + padicValNat 11 (r + 1) + padicValNat 11 (y + 1) +
    padicValNat 11 (z + 1) at hBudget
  rw [← hdEq] at hBudget
  let q := (r + 1) / 2 ^ w
  have hSucc : r + 1 = 2 ^ w * q := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  obtain ⟨hResidue, hQHi⟩ := terminal_lattice_bounds_at_2458 hwLo hwHi
  obtain ⟨t, htPos, hqPos, hqHi, hV, hyHigh, hdHigh⟩ :=
    terminal_cofactor_relations_at_2458 hrPrime.two_le hrNo11 hOrder hLink hProduct hSucc hResidue
  have hr11 := terminal_r_eleven_weight_le_105 hSucc (hqHi.trans_lt hQHi)
  have hTotal : 2458 ≤ 1618 + 389 + 105 + padicValNat 11 (y + 1) + padicValNat 11 (d + 1) := by omega
  have hHigh := high_eleven_seed_successor_at_2458 hProduct hTotal
  exact terminal_lattice_false_at_2458 hwLo hwHi htPos hqPos hV (hHigh.imp hyHigh hdHigh)

private theorem eleven_half_window_1229_through_1278 :
    elevenSurvivors.filter (fun t => 1229 ≤ t ∧ t < 1279) = {1229} := by
  decide +kernel

/-- In these exterior profiles the eleven exponent reaches the next surviving
index in the sieve, so it is at least 2558. -/
theorem core45_single_large_nonseed_eleven_ge_2558_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2558 ≤ e := by
  intro P T G m e N hCount hG hOne
  by_contra! hSmall
  have hPrev : 2458 ≤ e := core45_single_large_nonseed_eleven_ge_2458_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have hIndex : e / 2 ∈ elevenSurvivors := core45_six_large_at_twenty_eleven_mem_sieve
    h hS hm4 he4 hb hCore hCount hG (by omega) (by omega)
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1229 ≤ t ∧ t < 1279) :=
    Finset.mem_filter.mpr ⟨hIndex, by omega⟩
  rw [eleven_half_window_1229_through_1278, Finset.mem_singleton] at hWindow
  change e % 4 = 2 at he4
  exact core45_eleven_exponent_ne_2458_at_twenty h hS hm4 he4 hb hCore hCount hG hOne (by omega)

#print axioms core45_eleven_exponent_ne_2458_at_twenty
#print axioms core45_single_large_nonseed_eleven_ge_2558_at_twenty

end OMA.Erdos1052Z11ExcludeEleven2458AtTwenty
