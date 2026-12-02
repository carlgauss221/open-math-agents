import Erdos1052Z11SingleNonseedBinaryBoundAtTwenty
import Erdos1052Z11SingleNonseedBinaryCatalogAtTwenty

namespace OMA.Erdos1052Z11SingleNonseedBinaryCasesAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SingleNonseedBinaryBoundAtTwenty (core45_single_nonseed_binary_bounds_at_twenty)
open OMA.Erdos1052Z11SingleNonseedBinaryCatalogAtTwenty
  (singleNonseedBinaryHalves singleNonseedFarBinaryHalves single_nonseed_binary_half_catalog_bounds
    core45_single_nonseed_binary_half_catalog_at_twenty)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- The one-large-nonseed profile has a finite binary half-index catalog
with a smaller window in the distant profiles. -/
theorem core45_single_nonseed_binary_cases_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (m / 2 ∈ singleNonseedBinaryHalves ∧ m ≤ 35842) ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → m / 2 ∈ singleNonseedFarBinaryHalves ∧ m ≤ 32738) := by
  intro P T G m e N hCount hG hN
  obtain ⟨hGeneral, hFar⟩ :=
    core45_single_nonseed_binary_bounds_at_twenty h hS hm4 he4 hb hCore hCount hG hN
  obtain ⟨hCatalog, hFarCatalog⟩ :=
    core45_single_nonseed_binary_half_catalog_at_twenty h hS hm4 he4 hb hCore
  have hHalf := hCatalog hGeneral
  have hMax := single_nonseed_binary_half_catalog_bounds.1 hHalf
  change m % 4 = 2 at hm4
  change m / 2 ≤ 17921 at hMax
  refine ⟨⟨hHalf, by omega⟩, ?_⟩
  intro hAbsent
  have hFarHalf := hFarCatalog (hFar hAbsent)
  have hFarMax := single_nonseed_binary_half_catalog_bounds.2 hFarHalf
  change m / 2 ≤ 16369 at hFarMax
  exact ⟨hFarHalf, by omega⟩

#print axioms core45_single_nonseed_binary_cases_at_twenty

end OMA.Erdos1052Z11SingleNonseedBinaryCasesAtTwenty
