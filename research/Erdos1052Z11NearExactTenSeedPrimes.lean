import Erdos1052Z11NearExactTenSeedCover
import Erdos1052Z11NearExactTenSeedBounds
import Erdos1052Z11NearExactTenSeedLarge
import Erdos1052Z11NearExactTenSeventhCut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedPrimes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11NearExactTenBaseCount (near_count_sub_after_close)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearExactTenSeedCatalog (seed_catalog_covers_prefix seed_divisor_mod_four)
open OMA.Erdos1052Z11NearExactTenSeedCoverData (seedCoverTable)
open OMA.Erdos1052Z11NearExactTenSeedCover (seed_catalog_subset_cover)
open OMA.Erdos1052Z11NearExactTenSeedBounds
  (seedCatalogProduct binary_seed_residue_gt_small_m eleven_seed_residue_gt_small_e)
open OMA.Erdos1052Z11NearExactTenSeedLarge
  (binary_exponent_ge_of_nine binary_seed_residue_gt_of_large_m eleven_seed_residue_gt_of_large_e)
open OMA.Erdos1052Z11TwoSeedResidues
  (prefix_gcd_dvd_of_cover lt_seed_residue_of_cover two_large_primes_of_seed_residues)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11TwelveElevenBound (binary_eleven_seeds_dvd_simple_product)
open OMA.Erdos1052Z11NearExactTenSeventhCut (near_exact_ten_base_seventh_cut)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem from Erdos1052Z11NearExactTenPrefixCuts
open private mem_base_tail from Erdos1052Z11ExcludeNearExactSix

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

/-- Cancelling the known six exterior factors and core from the two seeds
forces two distinct large primes among the three remaining simple primes. -/
theorem near_exact_ten_large_seed_divisors {m e b c p q r s t u : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hOrdered : p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u)
    (huCap : u < 33 * 10 ^ 27)
    (hD : let C := insert c (coreWith2179742219647188991 b)
      insert u (insert t (insert s (insert r (insert q (insert p C))))) ⊆ P)
    (hNine : (P \ insert c (coreWith2179742219647188991 b)).card = 9)
    (hTail : let C := insert c (coreWith2179742219647188991 b)
      (P \ insert u (insert t (insert s (insert r (insert q (insert p C)))))).card = 3) :
    let C := insert c (coreWith2179742219647188991 b)
    let D := insert u (insert t (insert s (insert r (insert q (insert p C)))))
    ∃ x ∈ P \ D, ∃ y ∈ P \ D, x ≠ y ∧ 10 ^ 41 ≤ x ∧ 10 ^ 39 ≤ y ∧
      x ∣ 2 ^ m + 1 ∧ y ∣ elevenSeed e := by
  let C := insert c (coreWith2179742219647188991 b)
  let D := insert u (insert t (insert s (insert r (insert q (insert p C)))))
  let F : Finset ℕ := {p,q,r,s,t,u}
  have hUnion : D = C ∪ F := by
    ext x
    simp only [D, F, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hCD : C ⊆ D := hUnion ▸ Finset.subset_union_left
  have hDPrime (x : ℕ) (hx : x ∈ D) : x.Prime ∧ x ≠ 2 := hP x (hD hx)
  have hInF : D \ C ⊆ F := by
    intro x hx
    have hm := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hUnion ▸ hm.1)).resolve_left hm.2
  have hCard : (D \ C).card ≤ 6 := (Finset.card_le_card hInF).trans
    (by simpa [F] using
      (List.toFinset_card_le (l := [p,q,r,s,t,u])))
  have hBound (x : ℕ) (hx : x ∈ D \ C) : x < 33 * 10 ^ 27 := by
    have hm := hInF hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hOrdered with ⟨hpq,hqr,hrs,hst,htu⟩
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hCoreP : coreWith2179742219647188991 b ⊆ P :=
    (Finset.subset_insert c _).trans (hCD.trans hD)
  have hmLo := binary_exponent_ge_of_nine hP E hm4 he4 hb hc (hCD.trans hD) hNine
  have heLo := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have hCover (x : ℕ) (hx : x ∈ D) (hd : x ∣ 2 ^ m + 1 ∨ x ∣ elevenSeed e) :
      x ∈ seedCoverTable b c :=
    seed_catalog_subset_cover hb hc (seed_catalog_covers_prefix hp hq hr hs ht hu hx
      (seed_divisor_mod_four (hDPrime x hx).1 (hDPrime x hx).2 hm4 he4 hd))
  have hB : 10 ^ 123 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (∏ x ∈ D, x) := by
    by_cases hm : 1114 ≤ m
    · exact binary_seed_residue_gt_of_large_m hb hc hDPrime hCD hCard hBound hm4 hm
    · have hGcd := prefix_gcd_dvd_of_cover (fun x hx => (hDPrime x hx).1)
        (fun x hx hd => hCover x hx (.inl hd))
      exact lt_seed_residue_of_cover (by positivity) hGcd
        (binary_seed_residue_gt_small_m hb hc hm4 hmLo (by omega))
  have hE : 10 ^ 78 < elevenSeed e / Nat.gcd (elevenSeed e) (∏ x ∈ D, x) := by
    by_cases he : 282 ≤ e
    · exact eleven_seed_residue_gt_of_large_e hb hc hDPrime hCD hCard hBound he4 he
    · have hGcd := prefix_gcd_dvd_of_cover (fun x hx => (hDPrime x hx).1)
        (fun x hx hd => hCover x hx (.inr hd))
      have hPos : 0 < elevenSeed e := by
        unfold elevenSeed
        have hPow : 0 < (11 : ℕ) ^ e := by positivity
        exact Nat.div_pos (Nat.succ_le_succ (Nat.succ_le_of_lt hPow)) (by decide)
      exact lt_seed_residue_of_cover hPos hGcd
        (eleven_seed_residue_gt_small_e hb hc he4 heLo (by omega))
  have hB' : (10 ^ 41) ^ 3 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (∏ x ∈ D, x) := by
    rwa [show (10 ^ 41 : ℕ) ^ 3 = 10 ^ 123 by decide +kernel]
  have hE' : (10 ^ 39) ^ 2 < elevenSeed e / Nat.gcd (elevenSeed e) (∏ x ∈ D, x) := by
    rwa [show (10 ^ 39 : ℕ) ^ 2 = 10 ^ 78 by decide +kernel]
  have hProduct : (2 ^ m + 1) * elevenSeed e ∣ ∏ x ∈ P, x := by
    simpa only [elevenSeed, Nat.add_comm 1 (11 ^ e)] using
      (binary_eleven_seeds_dvd_simple_product E hm4 he4)
  exact two_large_primes_of_seed_residues (fun x hx => (hP x hx).1) hD hTail
    hProduct (by decide) (by decide) hB' hE'

/-- With exactly ten primes outside the original core, the eighth and ninth
positions beyond the enlarged core contain the two distinct large seed primes. -/
theorem near_exact_ten_two_seed_primes {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 10) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v x y : ℕ,
      let D := insert u (insert t (insert s (insert r (insert q (insert p C)))))
      D ⊆ P ∧ P \ D = {v,x,y} ∧ (∀ d ∈ [p,q,r,s,t,u], d ∈ P \ C) ∧
      x ≠ y ∧ 10 ^ 41 ≤ x ∧ 10 ^ 39 ≤ y ∧
      x ∣ 2 ^ (padicValNat 2 n) + 1 ∧ y ∣ elevenSeed (n.factorization 11) ∧
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ u ∈ nearExactTenSixthCandidates b c p q r s t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < 52 * 10 ^ 28 ∧
      p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t]) ∧
      u < 33 * 10 ^ 27 ∧ lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_,hc2,hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hNine : (P \ C).card = 9 := by
    have hShift := near_count_sub_after_close hb hc hcP
    change (P \ coreWith2179742219647188991 b).card = 10 at hExact
    change (P \ C).card + 1 = _ at hShift
    omega
  obtain ⟨p,hp,q,hq,r,hr,s,hs,t,ht,u,hu,v,hv,hpList,hqList,hrList,hsList,htList,huList,
    hpq,hqr,hrs,hst,htu,huv,hpCut,hqCut,hrCut,hsCut,htCut,huCut,huCap,hThreshold,_,
    hvCap,hTwo,_,_,_,_,_,_,_⟩ :=
      near_exact_ten_base_seventh_cut h hS hm4 he4 hb hCore hc hcD hExact
  let D := insert u (insert t (insert s (insert r (insert q (insert p C)))))
  have hDP : D ⊆ P :=
    Finset.insert_subset (Finset.mem_sdiff.mp hu).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp ht).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hs).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hr).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hq).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hp).1 (Finset.insert_subset hcP hCoreP)
  change v ∈ P \ D at hv
  have hThree : (P \ D).card = 3 := by
    have hDrop := card_sdiff_insert_of_mem hv
    change (P \ insert v D).card = 2 at hTwo
    omega
  obtain ⟨x,hx,y,hy,hxy,hxBound,hyBound,hxSeed,hySeed⟩ :=
    near_exact_ten_large_seed_divisors hP E hm4 he4 hb hc hpList hqList hrList hsList htList huList
      ⟨hpq,hqr,hrs,hst,htu⟩ huCap hDP hNine hThree
  have hvx : v ≠ x := by omega
  have hvy : v ≠ y := by omega
  have hSub : ({v,x,y} : Finset ℕ) ⊆ P \ D := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hEqual : P \ D = {v,x,y} := (Finset.eq_of_subset_of_card_le hSub
    (by simp [hThree,hvx,hvy,hxy])).symm
  have hCp : C ⊆ insert p C := Finset.subset_insert p C
  have hCq := hCp.trans (Finset.subset_insert q (insert p C))
  have hCr := hCq.trans (Finset.subset_insert r (insert q (insert p C)))
  have hCs := hCr.trans (Finset.subset_insert s (insert r (insert q (insert p C))))
  have hCt := hCs.trans (Finset.subset_insert t (insert s (insert r (insert q (insert p C)))))
  have hOuter (d : ℕ) (hd : d ∈ [p,q,r,s,t,u]) : d ∈ P \ C := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hp,mem_base_tail hCp hq,mem_base_tail hCq hr,mem_base_tail hCr hs,
      mem_base_tail hCs ht,mem_base_tail hCt hu]
  exact ⟨p,q,r,s,t,u,v,x,y,hDP,hEqual,hOuter,hxy,hxBound,hyBound,hxSeed,hySeed,hpList,hqList,
    hrList,hsList,htList,huList,hpq,hqr,hrs,hst,htu,huv,hvCap,
    hpCut,hqCut,hrCut,hsCut,htCut,huCut,huCap,hThreshold⟩

end OMA.Erdos1052Z11NearExactTenSeedPrimes
