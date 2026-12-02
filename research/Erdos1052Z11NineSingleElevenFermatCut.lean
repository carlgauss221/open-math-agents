import Erdos1052Z11NineSingleElevenFermatCoverage
import Erdos1052Z11NineSingleElevenLowFermatRows
import Erdos1052Z11NineSingleElevenHighFermatRows
import Erdos1052Z11NineSingleElevenSuppliers

namespace OMA.Erdos1052Z11NineSingleElevenFermatCut

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleElevenFinalCandidates
  (singleElevenFinalCandidates core45_nine_single_eleven_half_in_final_window)
open OMA.Erdos1052Z11NineSingleElevenFermatIndices
open OMA.Erdos1052Z11NineSingleElevenFermatCoverage (mem_single_eleven_fermat_indices_of_small)
open OMA.Erdos1052Z11NineSingleElevenLowFermatRows (single_eleven_low_fermat_composite)
open OMA.Erdos1052Z11NineSingleElevenHighFermatRows (single_eleven_high_fermat_composite)
open OMA.Erdos1052Z11NineSingleElevenSuppliers (core45_nine_single_eleven_prime_and_index_bounds)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- Every half-index in the lower part of the catalog yields a composite
eleven quotient. -/
theorem single_eleven_candidate_not_prime_in_246_to_5000 {t : ℕ}
    (ht : t ∈ singleElevenFinalCandidates) (hLo : 246 ≤ t) (hHi : t ≤ 5000) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  have hIndex := mem_single_eleven_fermat_indices_of_small ht hLo hHi
  rcases List.mem_append.mp hIndex with hLow | hHigh
  · exact single_eleven_low_fermat_composite hLow
  · exact single_eleven_high_fermat_composite hHigh

/-- A single eleven factor in either nine-large profile forces the
eleven valuation to lie above the checked lower part of the catalog. -/
theorem core45_nine_single_eleven_exp_ge_10002 {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → 10002 ≤ e := by
  intro P T G e Y E hCount hNine hOne
  obtain ⟨hPrime, hLo, _⟩ :=
    core45_nine_single_eleven_prime_and_index_bounds h hS hm4 he4 hb hCore hCount hNine hOne
  have hIndex := core45_nine_single_eleven_half_in_final_window h hS hm4 he4 hb hCore
    hCount hNine hOne
  change 246 ≤ e / 2 at hLo
  change e % 4 = 2 at he4
  by_contra! he
  have hNotPrime := single_eleven_candidate_not_prime_in_246_to_5000 hIndex hLo
    (show e / 2 ≤ 5000 by omega)
  rw [show 2 * (e / 2) = e by omega] at hNotPrime
  exact hNotPrime hPrime

#print axioms single_eleven_candidate_not_prime_in_246_to_5000
#print axioms core45_nine_single_eleven_exp_ge_10002

end OMA.Erdos1052Z11NineSingleElevenFermatCut
