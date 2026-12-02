import Erdos1052Z11NineSingleElevenFermatCut
import Erdos1052Z11NineSingleEleven6500Coverage
import Erdos1052Z11NineTwoNonseedHigherBinaryCut
import Erdos1052Z11NineSingleEleven6500Fermat5393
import Erdos1052Z11NineSingleEleven6500Fermat5651
import Erdos1052Z11NineSingleEleven6500Fermat5683
import Erdos1052Z11NineSingleEleven6500Fermat5807
import Erdos1052Z11NineSingleEleven6500Fermat5839
import Erdos1052Z11NineSingleEleven6500Fermat5867
import Erdos1052Z11NineSingleEleven6500Fermat5897
import Erdos1052Z11NineSingleEleven6500Fermat6091
import Erdos1052Z11NineSingleEleven6500Fermat6173
import Erdos1052Z11NineSingleEleven6500Fermat6199
import Erdos1052Z11NineSingleEleven6500Fermat6271
import Erdos1052Z11NineSingleEleven6500Fermat6301
import Erdos1052Z11NineSingleEleven6500Fermat6311
import Erdos1052Z11NineSingleEleven6500Fermat6481

namespace OMA.Erdos1052Z11NineSingleEleven6500Cut

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SingleElevenFinalCandidates
  (singleElevenFinalCandidates core45_nine_single_eleven_half_in_final_window)
open OMA.Erdos1052Z11NineSingleElevenFermatCut (core45_nine_single_eleven_exp_ge_10002)
open OMA.Erdos1052Z11NineSingleElevenSuppliers (core45_nine_single_eleven_prime_and_index_bounds)
open OMA.Erdos1052Z11NineSingleEleven6500Indices (singleEleven6500Indices)
open OMA.Erdos1052Z11NineSingleEleven6500Coverage (mem_single_eleven_6500_indices)
open OMA.Erdos1052Z11NineSingleEleven6500Fermat
open OMA.Erdos1052Z11NineTwoNonseedHigherBinaryCut (core45_nine_two_nonseeds_higher_binary_cut)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- Every remaining half-index from 5001 through 6546 gives a composite seed. -/
theorem single_eleven_candidate_not_prime_in_5001_to_6546 {t : ℕ}
    (ht : t ∈ singleElevenFinalCandidates) (hLo : 5001 ≤ t) (hHi : t ≤ 6546) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  have hIndex := mem_single_eleven_6500_indices ht hLo hHi
  simp only [singleEleven6500Indices, List.mem_cons, List.not_mem_nil, or_false] at hIndex
  rcases hIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_5393_composite
  · exact fermat_5651_composite
  · exact fermat_5683_composite
  · exact fermat_5807_composite
  · exact fermat_5839_composite
  · exact fermat_5867_composite
  · exact fermat_5897_composite
  · exact fermat_6091_composite
  · exact fermat_6173_composite
  · exact fermat_6199_composite
  · exact fermat_6271_composite
  · exact fermat_6301_composite
  · exact fermat_6311_composite
  · exact fermat_6481_composite

/-- One large eleven factor in either profile forces eleven valuation at least 13094. -/
theorem core45_nine_single_eleven_exp_ge_13094 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → 13094 ≤ e := by
  intro P T G e Y E hCount hNine hOne
  have heLo : 10002 ≤ e :=
    core45_nine_single_eleven_exp_ge_10002 h hS hm4 he4 hb hCore hCount hNine hOne
  obtain ⟨hPrime, _, _⟩ :=
    core45_nine_single_eleven_prime_and_index_bounds h hS hm4 he4 hb hCore hCount hNine hOne
  have hIndex := core45_nine_single_eleven_half_in_final_window h hS hm4 he4 hb hCore
    hCount hNine hOne
  change e % 4 = 2 at he4
  by_contra! he
  have hNotPrime := single_eleven_candidate_not_prime_in_5001_to_6546 hIndex
    (show 5001 ≤ e / 2 by omega) (show e / 2 ≤ 6546 by omega)
  rw [show 2 * (e / 2) = e by omega] at hNotPrime
  exact hNotPrime hPrime

#print axioms single_eleven_candidate_not_prime_in_5001_to_6546
#print axioms core45_nine_single_eleven_exp_ge_13094

/-- With two large nonseeds, the eleven cutoff raises the binary cutoff in both profiles. -/
theorem core45_nine_two_nonseeds_binary_lower_after_eleven_cut {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      19646 ≤ m ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → 19790 ≤ m) := by
  intro P T G m e Y E N hCount hNine hOne hTwo
  have he := core45_nine_single_eleven_exp_ge_13094 h hS hm4 he4 hb hCore hCount hNine hOne
  exact core45_nine_two_nonseeds_higher_binary_cut h hS hm4 he4 hb hCore hCount hNine hOne hTwo he

#print axioms core45_nine_two_nonseeds_binary_lower_after_eleven_cut

end OMA.Erdos1052Z11NineSingleEleven6500Cut
