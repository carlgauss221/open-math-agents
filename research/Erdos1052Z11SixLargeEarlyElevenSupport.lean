import Erdos1052Z11SixLargeRelativeElevenBound
import Erdos1052Z11SixLargeEarlyElevenCatalog
import Erdos1052Z11TwoNonseedElevenChain
import Erdos1052Z11SixLargeSupportCountsOfThreeNonseeds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeEarlyElevenSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11ExcludeShortElevenAtSixLarge (core45_eleven_ge_838_at_six_large)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11TwoNonseedElevenChain (eleven_successor_chain_of_two_nonseeds)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open OMA.Erdos1052Z11SixLargeEarlyElevenCatalog (core45_early_eleven_exponents_at_six_large)
open OMA.Erdos1052Z11SixLargeSupportCountsOfThreeNonseeds (core45_six_large_support_counts_of_three_nonseeds)
open private eleven_residue_at_exponent from Erdos1052Z11SixLargeRelativeElevenBound

set_option maxRecDepth 14500
set_option maxHeartbeats 5000000

/-- In the early eleven window, exactly three large exterior primes
are outside both seeds. -/
theorem core45_three_large_nonseeds_of_eleven_le_1034 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1034) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 → N.card = 3 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 3
  change e ≤ 1034 at heHi
  intro hCount hG
  obtain ⟨_, _, _, hNE, hNCard, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  change N.card ≤ 3 at hNCard
  by_contra hThree
  have hTwo : N.card ≤ 2 := by omega
  have hm : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨hPrime, hNext, hNoBinary, hBCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 0) h hS hm4 he4 hb hCore
      (by omega : 12 * (0 + 6) ≤ m)
  obtain ⟨r, _, y, hyG, hyRaw, hChain, hrWeight⟩ :=
    eleven_successor_chain_of_two_nonseeds hm hNE hTwo hBudget hPrime hNext hNoBinary hBCap
  have hyLo : 122 < y :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyY := (eleven_normalized_dvd_iff he4 (hPrime y hyG).1 hyLo).2 hyRaw
  have heLo : 838 ≤ e := core45_eleven_ge_838_at_six_large h hS hm4 he4 hb hCore hCount hG
  obtain ⟨hM, hYPos, hYBound, hYResidue⟩ :=
    eleven_residue_at_exponent heLo (by omega) he4
  change (m - 1408) / 2 ≤ padicValNat 2 (r + 1) at hrWeight
  have hPower : (2 : ℕ) ^ (7 * e / 4 - 15) ∣ r + 1 := by
    have hExponent : 7 * e / 4 - 15 ≤ padicValNat 2 (r + 1) := by omega
    exact (pow_dvd_pow 2 hExponent).trans pow_padicValNat_dvd
  exact no_terminal_of_chain_of_residue hM hPower hYPos hYBound hYResidue hyY hChain

/-- In the early eleven window the six large exteriors have a fixed
seed-support count, and the exponent belongs to the five surviving values. -/
theorem core45_early_eleven_large_support_profile {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1034) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 →
      e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ) ∧
        G.card = 6 ∧ B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by
  dsimp only
  intro hCount hG
  have hE := core45_early_eleven_exponents_at_six_large h hS hm4 he4 hb hCore hCount hG heHi
  have hThree := core45_three_large_nonseeds_of_eleven_le_1034 h hS hm4 he4 hb hCore heHi hCount hG
  obtain ⟨hAll, hB, hSingle⟩ :=
    core45_six_large_support_counts_of_three_nonseeds h hS hm4 he4 hb hCore hCount hG hThree
  exact ⟨hE, hAll, hB, hSingle, hThree⟩

#print axioms core45_three_large_nonseeds_of_eleven_le_1034
#print axioms core45_early_eleven_large_support_profile

end OMA.Erdos1052Z11SixLargeEarlyElevenSupport
