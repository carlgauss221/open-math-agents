import Erdos1052Z11NearExactTwelveSeedPrimesSupport
import Erdos1052Z11NearExactTwelveSeedCatalogChecks
import Erdos1052Z11NearExactTwelveSeedCore
import Erdos1052Z11NearExactTwelveEighthSeedSupport
import Batteries.Tactic.OpenPrivate
import Erdos1052Z11NearExactTwelveBeforeEighth

namespace OMA.Erdos1052Z11NearExactTwelveSeedPrimes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11ExcludeNearExactTen (near_twelve_exterior_primes)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport
  (EighthSuccessorSupport seedPrefixOfEight near_exact_twelve_seed_primes_of_small_residues)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth
  (beforeEighthList beforeEighthTable mem_before_eighth_table)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport
  (eighth_seed_candidate_of_shape eighth_seed_candidates_eq_toFinset)
open OMA.Erdos1052Z11NearExactTwelveSeedCatalogChecks
  (before_eighth_avoids_seed_windows eighth_avoids_seed_windows)
open OMA.Erdos1052Z11NearExactTwelveSeedWindowProducts
  (windowProductsAvoid no_binary_seed_of_products_avoid no_eleven_seed_of_products_avoid)
open OMA.Erdos1052Z11NearExactTwelveSeedCore
  (binary_seed_mem_core_factors eleven_seed_mem_core_factors)
open OMA.Erdos1052Z11NearExactTwelveSeedSmall
  (binary_seed_residue_gt_of_small_cover eleven_seed_residue_gt_of_small_cover)
open private seed_divisor_mod_four from Erdos1052Z11NearExactTenSeedLarge
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 27000
set_option maxHeartbeats 8000000

private theorem eighth_shape_mono {b c w : ℕ} {A B : Finset ℕ}
    (hSub : A ⊆ B) (hShape : EighthSuccessorSupport b c w A) :
    EighthSuccessorSupport b c w B := by
  rcases hShape with hCore | ⟨a,j,d,ha,hA,hJ,hd,hEq⟩ | ⟨a,j,d,f,ha,hA,hJ,hd,hf,hF,hEq⟩
  · exact .inl hCore
  · exact .inr (.inl ⟨a,j,d,ha,hA,hJ,hSub hd,hEq⟩)
  · exact .inr (.inr ⟨a,j,d,f,ha,hA,hJ,hSub hd,hf,hF,hEq⟩)

private theorem prefix_seed_divisor_mem_core {b c v w seed d : ℕ} {U : Finset ℕ}
    (hd : d ∈ seedPrefixOfEight b c v w U) (hDiv : d ∣ seed)
    (hAvoid : ∀ p ∈ insert w (insert v U), p % 4 = 1 → windowProductsAvoid p = true)
    (hMod : d % 4 = 1)
    (hNoSeed : windowProductsAvoid d = true → ¬ d ∣ seed) :
    d ∈ insert c (coreWith2179742219647188991 b) := by
  simp only [seedPrefixOfEight, Finset.mem_insert, Finset.mem_union] at hd
  rcases hd with hdW | hdV | hdCore | hdU
  · exact (hNoSeed (hAvoid d (Finset.mem_insert.mpr (.inl hdW)) hMod) hDiv).elim
  · have hdOut : d ∈ insert w (insert v U) :=
      Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inl hdV))
    exact (hNoSeed (hAvoid d hdOut hMod) hDiv).elim
  · exact Finset.mem_insert.mpr hdCore
  · exact (hNoSeed (hAvoid d (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hdU)) hMod) hDiv).elim

open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (before_eighth_of_catalogs)

/-- With exactly twelve exteriors in a close-prime profile, two of the
three after the eighth are distinct large divisors of the binary and eleven seeds. -/
theorem near_exact_twelve_seed_primes {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 12) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w : ℕ,
      let D := seedPrefixOfEight b c v w ([p,q,r,s,t,u] : List ℕ).toFinset
      D ⊆ P ∧ (P \ D).card = 3 ∧
      (∀ d ∈ [p,q,r,s,t,u,v,w], d ∈ P \ C) ∧
      ([p,q,r,s,t,u,v,w] : List ℕ).Pairwise (· < ·) ∧
      (∀ d ∈ P \ D, w < d) ∧
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ u ∈ nearExactTwelveSixthCandidates b c p q r s t ∧
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) < w ∧
      41000000000000000000 < w ∧
      w < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t,u,v]) ∧ w < 201 * 10 ^ 29 ∧
      EighthSuccessorSupport b c w ([p,q,r,s,t,u,v] : List ℕ).toFinset ∧
      ∃ x ∈ P \ D, ∃ y ∈ P \ D,
        x ≠ y ∧ 10 ^ 41 ≤ x ∧ 10 ^ 39 ≤ y ∧
        x ∣ 2 ^ (padicValNat 2 n) + 1 ∧ y ∣ elevenSeed (n.factorization 11) := by
  have hmLo := (near_twelve_exterior_primes h hS hm4 he4 hb hCore hc hcD).2
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have heLo := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  apply near_exact_twelve_seed_primes_of_small_residues h hS hm4 he4 hb hCore hc hcD
    (hExact := hExact)
  intro p q r s t u v w hp hq hr hs ht hu hv hwFloor hwCap hwShape
  dsimp only
  intro hDPrime
  let U := ([p,q,r,s,t,u] : List ℕ).toFinset
  let D := seedPrefixOfEight b c v w U
  let m := padicValNat 2 n
  let e := n.factorization 11
  have hPrior : insert v U ⊆ beforeEighthTable b c := by
    have hEq : insert v U = ({p,q,r,s,t,u,v} : Finset ℕ) := by
      ext d
      simp [U,or_comm,or_left_comm]
    rw [hEq]
    exact before_eighth_of_catalogs hb hc hp hq hr hs ht hu hv
  have hPriorList : ([p,q,r,s,t,u,v] : List ℕ).toFinset = insert v U := by
    ext d
    simp [U,or_comm,or_left_comm]
  have hWShape : EighthSuccessorSupport b c w (beforeEighthTable b c) :=
    eighth_shape_mono (hPriorList.symm ▸ hPrior) hwShape
  have hAvoid (d : ℕ) (hd : d ∈ insert w (insert v U)) (hd4 : d % 4 = 1) :
      windowProductsAvoid d = true := by
    rcases Finset.mem_insert.mp hd with rfl | hdPrior
    · have hW := eighth_seed_candidate_of_shape hb hc hwFloor hwCap hd4 hWShape
      have hTable : beforeEighthTable b c = (beforeEighthList b c).toFinset := by
        ext f
        rw [mem_before_eighth_table, List.mem_toFinset]
      rw [hTable, eighth_seed_candidates_eq_toFinset] at hW
      exact eighth_avoids_seed_windows hb hc (List.mem_toFinset.mp hW)
    · exact before_eighth_avoids_seed_windows hb hc (hPrior hdPrior)
  have hmEven : m % 2 = 0 := by omega
  have heEven : e % 2 = 0 := by omega
  have hPrimes (d : ℕ) (hd : d ∈ D) : d.Prime := (hDPrime d hd).1
  constructor
  · intro hmHi
    apply binary_seed_residue_gt_of_small_cover hPrimes hm4 hmLo
    intro d hd hDiv
    have hMod := seed_divisor_mod_four (m := m) (e := e) (hDPrime d hd).1 (hDPrime d hd).2
      hmEven heEven (.inl hDiv)
    have hdCore := prefix_seed_divisor_mem_core hd hDiv hAvoid hMod
      (no_binary_seed_of_products_avoid hm4 hmLo hmHi)
    exact binary_seed_mem_core_factors hb hc hm4 hmLo hmHi hdCore hDiv
  · intro heHi
    apply eleven_seed_residue_gt_of_small_cover hPrimes he4 heLo
    intro d hd hDiv
    have hMod := seed_divisor_mod_four (m := m) (e := e) (hDPrime d hd).1 (hDPrime d hd).2
      hmEven heEven (.inr hDiv)
    have hdCore := prefix_seed_divisor_mem_core hd hDiv hAvoid hMod
      (no_eleven_seed_of_products_avoid he4 heLo heHi)
    exact eleven_seed_mem_core_factors hb hc he4 heLo heHi hdCore hDiv

end OMA.Erdos1052Z11NearExactTwelveSeedPrimes
