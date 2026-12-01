import Erdos1052Z11FarSixLargeMiddleBinaryCatalog
import Erdos1052Z11SixLargeMiddleElevenThreeNonseeds
import Erdos1052Z11NearMiddleElevenPacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixLargeMiddleBinaryCatalog

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SixLargeMiddleElevenThreeNonseeds (core45_six_large_middle_eleven_seed_cases)
open OMA.Erdos1052Z11FarSixLargeMiddleBinaryCatalog
  (farMiddleBinaryHalves core45_six_large_middle_binary_half_cap_of_seed_counts)
open OMA.Erdos1052Z11NearMiddleElevenPacking (core45_near_middle_small_weight_le_1019)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11ElevenSupplierArithmetic1214And1294 (middleElevenDirectWeightCutoff)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open private common_small_weight_le_1463 from Erdos1052Z11SixLargeSingleNonseedEarlyWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

private def nearInitialMiddleBinaryHalves : List ℕ := farMiddleBinaryHalves ++ [3761, 4019]

private theorem checked_near_initial_halves :
    nearEighteenBinaryHalfIndices.filter (fun s => decide (2657 ≤ s ∧ s ≤ 4084 ∧ s ≠ 3041)) =
      nearInitialMiddleBinaryHalves := by decide +kernel

private theorem checked_seed_catalog :
    nearInitialMiddleBinaryHalves.all (fun s => decide (s ∈ binaryHalvesThrough1294)) = true := by
  decide +kernel

private theorem checked_near_final_halves :
    nearInitialMiddleBinaryHalves.filter (fun s => decide (s ≤ 3640)) = farMiddleBinaryHalves := by
  decide +kernel

/-- The close profiles at the two middle eleven exponents yield the same
eight binary half-indices as the distant profiles. -/
theorem core45_near_six_large_middle_binary_halves {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let s := padicValNat 2 n / 2
    T.card ≤ 20 → G.card = 6 → 1198 ≤ e → e < 1574 → s ∈ farMiddleBinaryHalves := by
  intro P T G e s hCount hG heLo heHi
  let m := padicValNat 2 n
  change m % 4 = 2 at hm4
  have hsEq : s = m / 2 := rfl
  obtain ⟨he, hB, hE, hN⟩ := core45_six_large_middle_eleven_seed_cases
    h hS hm4 he4 hb hCore hCount hG heLo heHi
  change e = 1214 ∨ e = 1294 at he
  have hW := common_small_weight_le_1463 h hS hm4 he4 hb hCore hCount hG
  have hsCap : s ≤ 1463 + 391 + middleElevenDirectWeightCutoff e :=
    core45_six_large_middle_binary_half_cap_of_seed_counts (M := 1463) h hS hm4 he4 hb hCore
      hCount hG he hB hE hN hW
  have hsHi : s ≤ 4084 := by
    rcases he with hEq | hEq <;>
      simp [hEq, middleElevenDirectWeightCutoff] at hsCap <;> omega
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hsNe : s ≠ 3041 := core45_binary_half_ne_3041 h hS hm4 he4 hb hCore
  have hsCatalog := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore (by
    change m ≤ 109630
    omega)).1
  have hsInitial : s ∈ nearEighteenBinaryHalfIndices.filter
      (fun s => decide (2657 ≤ s ∧ s ≤ 4084 ∧ s ≠ 3041)) :=
    List.mem_filter.mpr ⟨hsCatalog, decide_eq_true ⟨hsLo, hsHi, hsNe⟩⟩
  rw [checked_near_initial_halves] at hsInitial
  have hsTable : s ∈ binaryHalvesThrough1294 :=
    of_decide_eq_true (List.all_eq_true.mp checked_seed_catalog s hsInitial)
  have hW' := core45_near_middle_small_weight_le_1019 h hS hm4 he4 hb hCore hc hcD
    hCount hG hB hE hsTable he
  have hsCap' : s ≤ 1019 + 391 + middleElevenDirectWeightCutoff e :=
    core45_six_large_middle_binary_half_cap_of_seed_counts (M := 1019) h hS hm4 he4 hb hCore
      hCount hG he hB hE hN hW'
  have hsLast : s ≤ 3640 := by
    rcases he with hEq | hEq <;>
      simp [hEq, middleElevenDirectWeightCutoff] at hsCap' <;> omega
  rw [← checked_near_final_halves]
  exact List.mem_filter.mpr ⟨hsInitial, decide_eq_true hsLast⟩

#print axioms core45_near_six_large_middle_binary_halves

end OMA.Erdos1052Z11NearSixLargeMiddleBinaryCatalog
