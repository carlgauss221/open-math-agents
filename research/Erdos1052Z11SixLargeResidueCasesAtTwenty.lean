import Erdos1052Z11TwoLargeNonseedsAtTwenty
import Erdos1052Z11ExcludeTwoLargeNonseedsAtTwenty
import Erdos1052Z11ThreeNonseedBoundsAfterResidueAtTwenty
import Erdos1052Z11ElevenCatalogThrough2210AtTwenty

namespace OMA.Erdos1052Z11SixLargeResidueCasesAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeSeedCases (core45_six_large_at_twenty_seed_cases)
open OMA.Erdos1052Z11TwoLargeNonseedsAtTwenty (core45_two_large_nonseeds_at_twenty)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsAtTwenty (core45_two_large_nonseeds_impossible_at_twenty)
open OMA.Erdos1052Z11ThreeNonseedBoundsAfterResidueAtTwenty
  (core45_three_nonseed_bounds_after_residue_at_twenty)
open OMA.Erdos1052Z11ElevenCatalogThrough2210AtTwenty (core45_eleven_mem_through_2210_at_twenty)

set_option maxRecDepth 17500
set_option maxHeartbeats 14000000

/-- The six-large profile at twenty exteriors reduces to the two binary
and five eleven exponents given here, in either 45-prime core. -/
theorem core45_six_large_residue_cases_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun z => 10 ^ 45 < z)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun z => z ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun z => z ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun z => ¬ z ∣ 2 ^ m + 1 ∧ ¬ z ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → B.card = 2 ∧ E.card = 1 ∧ N.card = 3 ∧
      (m = 5314 ∨ m = 5318) ∧ e ∈ ({1574, 1646, 1658, 1906, 1954} : Finset ℕ) := by
  intro P T G m e B E N hCount hG
  have hAtLeast : 2 ≤ N.card := core45_two_large_nonseeds_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hNotTwo : N.card ≠ 2 := core45_two_large_nonseeds_impossible_at_twenty
    h hS hm4 he4 hb hCore hCount hG
  have hClass := core45_six_large_at_twenty_seed_cases h hS hm4 he4 hb hCore hCount hG
  change (B.card = 3 ∧ E.card = 2 ∧ N.card = 1) ∨
    (B.card = 3 ∧ E.card = 1 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 2 ∧ N.card = 2) ∨
    (B.card = 2 ∧ E.card = 1 ∧ N.card = 3) at hClass
  have hExact : B.card = 2 ∧ E.card = 1 ∧ N.card = 3 := by omega
  obtain ⟨hmCases, heCap⟩ := core45_three_nonseed_bounds_after_residue_at_twenty
    h hS hm4 he4 hb hCore hCount hG hExact.2.2
  refine ⟨hExact.1, hExact.2.1, hExact.2.2, hmCases, ?_⟩
  simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] using
    core45_eleven_mem_through_2210_at_twenty h hS hm4 he4 hb hCore hCount hG heCap

#print axioms core45_six_large_residue_cases_at_twenty

end OMA.Erdos1052Z11SixLargeResidueCasesAtTwenty
