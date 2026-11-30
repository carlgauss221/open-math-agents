import Erdos1052Z11NearExactTwelveNinthCut
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveClosureSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearExactTenBaseCount (near_count_sub_after_close near_exterior_card_odd_of_balance)
open OMA.Erdos1052Z11ExcludeNearExactTen (near_twelve_exterior_primes)
open OMA.Erdos1052Z11NearExactTwelveNinthCut (EighthCriticalWindowCertificate near_exact_twelve_ninth_cut_of_windows)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (no_small_third_with_binary_split)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11TwelveElevenBound (binary_eleven_seeds_dvd_simple_product)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45

set_option maxRecDepth 21000
set_option maxHeartbeats 5000000

/-- After the eighth windows are certified, the binary seed split eliminates
exactly twelve simple exteriors outside the original core. -/
theorem exclude_near_exact_twelve_of_eighth_windows {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hWindows : EighthCriticalWindowCertificate b c) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≠ 12 := by
  dsimp only
  intro hExact
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨_,_,_,_,_,_,_,_,z,_,y,_,_,_,hz,hRest,_,_,hzCap,_,_,_,_,_,_,hySeed,_,_,hCover⟩ :=
    near_exact_twelve_ninth_cut_of_windows h hS hm4 he4 hb hCore hc hcD hWindows hExact
  obtain ⟨hP,E,_⟩ := balance_of_n_with_core h hS hb hCore
  have hmLower := (near_twelve_exterior_primes h hS hm4 he4 hb hCore hc hcD).2
  have hTail := (Finset.insert_erase hz).symm
  rw [hRest] at hTail
  have hSeeds : (2 ^ (padicValNat 2 n) + 1) * elevenSeed (n.factorization 11) ∣ ∏ d ∈ P, d := by
    simpa only [elevenSeed, Nat.add_comm] using binary_eleven_seeds_dvd_simple_product E hm4 he4
  exact no_small_third_with_binary_split (fun d hd => (hP d hd).1) hTail hzCap hm4 hmLower
    hSeeds hySeed hCover

/-- Excluding twelve and applying the exterior parity gives fourteen. -/
theorem near_fourteen_exterior_primes_of_eighth_windows {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hWindows : EighthCriticalWindowCertificate b c) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    14 ≤ (P \ coreWith2179742219647188991 b).card ∧ 422 ≤ padicValNat 2 n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_,hc2,hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  let A := (P \ coreWith2179742219647188991 b).card
  let B := (P \ insert c (coreWith2179742219647188991 b)).card
  have hMin : 12 ≤ A ∧ 422 ≤ padicValNat 2 n :=
    near_twelve_exterior_primes h hS hm4 he4 hb hCore hc hcD
  have hNoTwelve : A ≠ 12 :=
    exclude_near_exact_twelve_of_eighth_windows h hS hm4 he4 hb hCore hc hcD hWindows
  have hParity : B % 2 = 1 := near_exterior_card_odd_of_balance hP E hm4 he4 hb hc hCoreP hcP
  have hShift : B + 1 = A := near_count_sub_after_close hb hc hcP
  change 14 ≤ A ∧ 422 ≤ padicValNat 2 n
  exact ⟨by omega, hMin.2⟩

end OMA.Erdos1052Z11NearExactTwelveClosureSupport

#print axioms OMA.Erdos1052Z11NearExactTwelveClosureSupport.exclude_near_exact_twelve_of_eighth_windows
#print axioms OMA.Erdos1052Z11NearExactTwelveClosureSupport.near_fourteen_exterior_primes_of_eighth_windows
