import Erdos1052Z11TwelveExteriorTailBounds
import Erdos1052Z11TwelveSeedCancellation
import Erdos1052Z11TwelveXSeedExclusions
import Erdos1052Z11TwelveSeedCatalogCoverage
import Erdos1052Z11TwelveValuationWindows
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeExactTwelveExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwelveExteriorTailBounds (exact_twelve_tail_bounds)
open OMA.Erdos1052Z11TwelveSeedCancellation (no_twelve_tail_of_seed_residuals)
open OMA.Erdos1052Z11TwelveSeedResiduals (earlySeedCandidates elevenSeed)
open OMA.Erdos1052Z11TwelveXSeedExclusions (tenth_not_dvd_eleven_seed)
open OMA.Erdos1052Z11TwelveSeedCatalogCoverage (twelve_seed_catalog_coverage early_seed_candidates_of_prefix)
open OMA.Erdos1052Z11TwelveValuationWindows (valuation_windows)
open OMA.Erdos1052Z11TwelveElevenBound (eleven_exponent_le_993_of_balance binary_eleven_seeds_dvd_simple_product)
open OMA.Erdos1052Z11ExcludeExactTenExterior (twelve_exterior_primes)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private far_floor from Erdos1052Z11SuppliesFirstShape

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem complete_prefix_with_tail {D P : Finset ℕ} {x z Z : ℕ} (hD : D ⊆ P)
    (hTail : P \ D = {x, z, Z}) : P = insert Z (insert z (insert x D)) := by
  have hUnion := Finset.sdiff_union_of_subset hD
  rw [hTail] at hUnion
  rw [← hUnion]
  ext t
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc, or_left_comm]

/-- The two seed residues exclude exactly twelve exterior primes in either far profile. -/
theorem no_exact_twelve_exterior {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card ≠ 12 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  change (P \ C).card ≠ 12
  intro hTwelve
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, x, z, Z, hTail,
    hPair, hrList, hsList, htList, huList, hvList, hwList, hyList, hsFloor, _, _,
    hpq, hqr, hrs, hst, htu, huv, hvw, hwy, hyx, hxz, hzZ, _, htHi, huHi, hvHi, hwHi, hyHi,
    hxHi, hzHi, hxSupport, hmLo, heLo, hmVal⟩ := exact_twelve_tail_bounds h hS hm4 he4 hb hCore hAbsent hTwelve
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  let D9 := insert y (insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))))
  let D11 := insert z (insert x D9)
  let U : Finset ℕ := {p, q, r, s, t, u, v, w, y}
  have hD9P : D9 ⊆ P :=
    Finset.insert_subset (Finset.mem_sdiff.mp hy).1
      (Finset.insert_subset (Finset.mem_sdiff.mp hw).1 (Finset.insert_subset (Finset.mem_sdiff.mp hv).1
        (Finset.insert_subset (Finset.mem_sdiff.mp hu).1 (Finset.insert_subset (Finset.mem_sdiff.mp ht).1
          (Finset.insert_subset (Finset.mem_sdiff.mp hs).1 (Finset.insert_subset (Finset.mem_sdiff.mp hr).1
            (Finset.insert_subset (Finset.mem_sdiff.mp hq).1 (Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hCP))))))))
  have hUnion : D9 = C ∪ U := by
    ext a
    simp only [D9, U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc, or_left_comm, or_comm]
  have hUP : U ⊆ P := Finset.Subset.trans (Finset.subset_union_right (s₁ := C)) (hUnion ▸ hD9P)
  have hxDiff : x ∈ P \ D9 := hTail ▸ Finset.mem_insert_self x {z, Z}
  have hZDiff : Z ∈ P \ D9 :=
    hTail ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self Z))
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hxDiff
  have hZOut : Z ∉ D11 := by
    intro hMem
    simp only [D11, Finset.mem_insert] at hMem
    rcases hMem with hEq | hEq | hMem
    · exact hzZ.ne hEq.symm
    · exact (hxz.trans hzZ).ne hEq.symm
    · exact (Finset.mem_sdiff.mp hZDiff).2 hMem
  have hInsert : P = insert Z D11 := complete_prefix_with_tail hD9P hTail
  have hUCatalog := twelve_seed_catalog_coverage hb hPair hrList hsList hsFloor htList huList hvList hwList hyList hrs htHi huHi hvHi
  have hAllowed : ∀ p ∈ D9, p % 4 = 1 → p ∈ earlySeedCandidates b :=
    hUnion.symm ▸ early_seed_candidates_of_prefix hb hUCatalog
  obtain ⟨hmCap, hSum, hProd⟩ := valuation_windows hb hPair hrs hsList htHi huHi hvHi hwHi hyHi hxHi hzHi
  have hmHi : padicValNat 2 n ≤ 1380 := hmVal.trans_le hmCap
  have heHi := (eleven_exponent_le_993_of_balance hP E hm4 he4 hInsert hZOut hSum hProd).trans (by decide : 993 ≤ 1000)
  obtain ⟨hIndependent, _⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProduct, _⟩ := Finset.mem_filter.mp hIndependent
  obtain ⟨hpFar, _⟩ := Finset.mem_product.mp hProduct
  have hxLo := (far_floor b hb p hpFar).trans
    (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans (huv.trans (hvw.trans (hwy.trans hyx)))))))).le
  have hNoX (heSmall : n.factorization 11 = 82 ∨ n.factorization 11 = 86) : ¬ x ∣ elevenSeed (n.factorization 11) :=
    tenth_not_dvd_eleven_seed hP E hm4 he4 hb hCP hUP hUCatalog hxP (hUnion ▸ hxOut)
      (hUnion ▸ hxSupport) hxLo hxHi heSmall
  exact no_twelve_tail_of_seed_residuals hP hb hD9P hTail hxz hzZ hxHi hzHi hmLo hmHi hm4 heLo heHi he4
    (binary_eleven_seeds_dvd_simple_product E hm4 he4) hAllowed hNoX

/-- Both far profiles require at least fourteen exterior primes. -/
theorem fourteen_exterior_primes {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    14 ≤ (P \ C).card ∧ 394 ≤ padicValNat 2 n := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hC : C.card = 45 := hCoreCard b hb
  have hSum : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCoreP
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  change 14 ≤ (P \ C).card ∧ 394 ≤ padicValNat 2 n
  have hTwelve : 12 ≤ (P \ C).card := (twelve_exterior_primes h hS hm4 he4 hb hCore hAbsent).1
  have hm : 394 ≤ padicValNat 2 n := (twelve_exterior_primes h hS hm4 he4 hb hCore hAbsent).2
  have hNo : (P \ C).card ≠ 12 := no_exact_twelve_exterior h hS hm4 he4 hb hCore hAbsent
  exact ⟨by omega, hm⟩

end OMA.Erdos1052Z11ExcludeExactTwelveExterior
