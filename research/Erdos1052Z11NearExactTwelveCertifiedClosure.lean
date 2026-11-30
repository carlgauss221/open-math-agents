import Erdos1052Z11NearExactTwelveClosureSupport
import Erdos1052Z11NearExactTwelveEighthBroadCatalog
import Erdos1052Z11NearExactTwelveEighthCriticalVerified
import Erdos1052Z11ExcludeExactTwelveExterior

namespace OMA.Erdos1052Z11NearExactTwelveCertifiedClosure

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable before_eighth_of_catalogs)
open OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog (w_tree_mem w_tree_valid)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical
  (critical_eighth_window_of_checks critical_profile_check)
open OMA.Erdos1052Z11NearExactTwelveNinthCut (EighthCriticalWindowCertificate)
open OMA.Erdos1052Z11NearExactTwelveClosureSupport
  (exclude_near_exact_twelve_of_eighth_windows near_fourteen_exterior_primes_of_eighth_windows)
open OMA.Erdos1052Z11ExcludeExactTwelveExterior (fourteen_exterior_primes)

set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

/-- The sorted successor catalog excludes every critical eighth interval. -/
theorem eighth_critical_windows {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    EighthCriticalWindowCertificate b c := by
  intro p q r s t u v w hp hq hr hs ht hu hv hCounts hT6 hT7 hwLower hwFloor hwCap hwCut
    hwPrime hwShape hScales
  have hBefore : ([p,q,r,s,t,u,v] : List ℕ).toFinset ⊆ beforeEighthTable b c := by
    have hEq : ([p,q,r,s,t,u,v] : List ℕ).toFinset = ({p,q,r,s,t,u,v} : Finset ℕ) := by
      ext d
      simp
    rw [hEq]
    exact before_eighth_of_catalogs hb hc hp hq hr hs ht hu hv
  have hw := w_tree_mem hb hc hwPrime hwFloor hwCap hBefore hwShape
  exact critical_eighth_window_of_checks hb hc (w_tree_valid hb hc) (critical_profile_check hb hc)
    hp hq hr hs ht hu hv hCounts hT6 hT7 hwLower hwCap hwCut hw hScales

/-- Exactly twelve exteriors to the original core are impossible in all four
profiles obtained by adjoining a close divisor. -/
theorem exclude_near_exact_twelve {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≠ 12 :=
  exclude_near_exact_twelve_of_eighth_windows h hS hm4 he4 hb hCore hc hcD
    (eighth_critical_windows hb hc)

/-- At least fourteen exteriors to the original core are required with a close divisor. -/
theorem near_fourteen_exterior_primes {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 422 ≤ padicValNat 2 n :=
  near_fourteen_exterior_primes_of_eighth_windows h hS hm4 he4 hb hCore hc hcD
    (eighth_critical_windows hb hc)

/-- Either original 45-prime core requires at least fourteen exterior simple primes. -/
theorem fourteen_exterior_primes_for_either_core {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 394 ≤ padicValNat 2 n := by
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hClose
    obtain ⟨hCount,hm⟩ := near_fourteen_exterior_primes h hS hm4 he4 hb hCore hc hcD
    exact ⟨hCount,(by decide : 394 ≤ 422).trans hm⟩
  · exact fourteen_exterior_primes h hS hm4 he4 hb hCore (fun c hc hcD => hClose ⟨c,hc,hcD⟩)

end OMA.Erdos1052Z11NearExactTwelveCertifiedClosure
