import Erdos1052Z11NearExactTwelveEighthCertified
import Erdos1052Z11NearExactTwelveSeedLarge
import Erdos1052Z11ExcludeNearExactTen
import Erdos1052Z11TwoSeedResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearExactTwelveEighthCertified (near_exact_twelve_eighth_cut)
open OMA.Erdos1052Z11ExcludeNearExactTen (near_twelve_exterior_primes)
open OMA.Erdos1052Z11NearExactTwelveSeedLarge
  (binary_seed_residue_gt_of_large_m eleven_seed_residue_gt_of_large_e)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11TwelveElevenBound (binary_eleven_seeds_dvd_simple_product)
open OMA.Erdos1052Z11TwoSeedResidues (two_large_primes_of_seed_residues)
open private first_floor mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 27000
set_option maxHeartbeats 8000000

/-- The finite successor alternatives for an eighth exterior at the proved cutoff. -/
def EighthSuccessorSupport (b c w : ℕ) (earlier : Finset ℕ) : Prop :=
  (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 103 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
    F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
  (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 38 ∧ j ≤ 10 ∧ d ∈ earlier ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∨
  (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ earlier ∧ f ∈ availableFactors b c ∧
    f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f)

def seedPrefixOfEight (b c v w : ℕ) (firstSix : Finset ℕ) : Finset ℕ :=
  insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ firstSix))

/-- A finite residue check gives the two distinct large prime sources
among the three exteriors after the eighth. -/
theorem near_exact_twelve_seed_primes_of_small_residues {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hSmall : ∀ p q r s t u v w : ℕ,
      p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
      r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
      t ∈ nearFifthCandidates b c p q r s → u ∈ nearExactTwelveSixthCandidates b c p q r s t →
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u →
      41000000000000000000 < w → w < 201 * 10 ^ 29 →
      EighthSuccessorSupport b c w ([p,q,r,s,t,u,v] : List ℕ).toFinset →
      let D := seedPrefixOfEight b c v w ([p,q,r,s,t,u] : List ℕ).toFinset
      let m := padicValNat 2 n
      let e := n.factorization 11
      (∀ d ∈ D, d.Prime ∧ d ≠ 2) →
      (m < 1318 → 10 ^ 123 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (∏ d ∈ D, d)) ∧
      (e < 338 → 10 ^ 78 < elevenSeed e / Nat.gcd (elevenSeed e) (∏ d ∈ D, d)))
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
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  let m := padicValNat 2 n
  let e := n.factorization 11
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_,hc2,hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw,
    hpList, hqList, hrList, hsList, htList, huList, hvList, hpq, hqr, hrs, hst, htu, huv, hvw,
    hpCut, hqCut, hrCut, hsCut, htCut, _, huCap, hT6, _, _, hvCap, hT7, hwLower,
    hwCut, hwCap, hwShape, hThree,
    _, _, _, _, _, _, _, hwMin⟩ := near_exact_twelve_eighth_cut h hS hm4 he4 hb hCore hc hcD hExact
  let Dp := insert p C
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let Du := insert u Dt
  let Dv := insert v Du
  let Dw := insert w Dv
  let U := ([p,q,r,s,t,u] : List ℕ).toFinset
  let D := seedPrefixOfEight b c v w U
  have hC : C ⊆ P := Finset.insert_subset hcP hCoreP
  have hDwP : Dw ⊆ P :=
    Finset.insert_subset (Finset.mem_sdiff.mp hw).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hv).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hu).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp ht).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hs).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hr).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hq).1 <|
    Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hC
  have hD : D = Dw := by
    ext d
    simp [D,seedPrefixOfEight,U,Dw,Dv,Du,Dt,Ds,Dr,Dq,Dp,C,or_left_comm]
  have hDP : D ⊆ P := hD.symm ▸ hDwP
  have hDPrime (d : ℕ) (hd : d ∈ D) := hP d (hDP hd)
  have hTail : (P \ D).card = 3 := by
    rw [hD]
    exact hThree
  have hUCard : U.card ≤ 6 := List.toFinset_card_le [p,q,r,s,t,u]
  have hUCap (d : ℕ) (hd : d ∈ U) : d < 481 * 10 ^ 26 := by
    have hd' := List.mem_toFinset.mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd'
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans huCap))))
    · exact hqr.trans (hrs.trans (hst.trans (htu.trans huCap)))
    · exact hrs.trans (hst.trans (htu.trans huCap))
    · exact hst.trans (htu.trans huCap)
    · exact htu.trans huCap
    · exact huCap
  have hDen : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun d hd => (hP d (hC hd)).1.pos
  have hpFloor := (first_floor hb hc).trans_lt
    (threshold_lt_of_balance hC hp (hP p (Finset.mem_sdiff.mp hp).1).1.pos hDen
      (near_weight_eq hb hc hP hC) (abundance_eq_of_balance hP E))
  have hwFloor : 41000000000000000000 < w := by omega
  obtain ⟨smallB,smallF⟩ := hSmall p q r s t u v w hpList hqList hrList hsList htList huList hvList
    hwFloor hwCap hwShape hDPrime
  have hB : 10 ^ 123 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1) (∏ d ∈ D, d) := by
    by_cases hm : m < 1318
    · exact smallB hm
    · exact binary_seed_residue_gt_of_large_m hb hc hDPrime hUCard hUCap hvCap hwCap hm4
        (Nat.le_of_not_gt hm)
  have hF : 10 ^ 78 < elevenSeed e / Nat.gcd (elevenSeed e) (∏ d ∈ D, d) := by
    by_cases he : e < 338
    · exact smallF he
    · exact eleven_seed_residue_gt_of_large_e hb hc hDPrime hUCard hUCap hvCap hwCap he4
        (Nat.le_of_not_gt he)
  have hSeeds : (2 ^ m + 1) * elevenSeed e ∣ ∏ d ∈ P, d := by
    simpa only [elevenSeed, Nat.add_comm] using binary_eleven_seeds_dvd_simple_product E hm4 he4
  obtain ⟨x,hx,y,hy,hXY,hxLo,hyLo,hxB,hyF⟩ := two_large_primes_of_seed_residues
    (fun d hd => (hP d hd).1) hDP hTail hSeeds (by decide : 1 ≤ 10 ^ 41)
    (by decide : 1 ≤ 10 ^ 39)
    ((by decide : (10 ^ 41 : ℕ) ^ 3 ≤ 10 ^ 123).trans_lt hB)
    ((by decide : (10 ^ 39 : ℕ) ^ 2 ≤ 10 ^ 78).trans_lt hF)
  have hCp : C ⊆ Dp := Finset.subset_insert p C
  have hCq : C ⊆ Dq := hCp.trans (Finset.subset_insert q Dp)
  have hCr : C ⊆ Dr := hCq.trans (Finset.subset_insert r Dq)
  have hCs : C ⊆ Ds := hCr.trans (Finset.subset_insert s Dr)
  have hCt : C ⊆ Dt := hCs.trans (Finset.subset_insert t Ds)
  have hCu : C ⊆ Du := hCt.trans (Finset.subset_insert u Dt)
  have hCv : C ⊆ Dv := hCu.trans (Finset.subset_insert v Du)
  have hOutside (d : ℕ) (hd : d ∈ [p,q,r,s,t,u,v,w]) : d ∈ P \ C := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hCp hq
    · exact mem_base_tail hCq hr
    · exact mem_base_tail hCr hs
    · exact mem_base_tail hCs ht
    · exact mem_base_tail hCt hu
    · exact mem_base_tail hCu hv
    · exact mem_base_tail hCv hw
  have hOrder : ([p,q,r,s,t,u,v,w] : List ℕ).Pairwise (· < ·) := by simp; omega
  have hLarger (d : ℕ) (hd : d ∈ P \ D) : w < d := by
    rw [hD] at hd
    have hdV := Finset.sdiff_subset_sdiff_right P (Finset.subset_insert w Dv) hd
    have hLow := hwMin d hdV
    have hNe : w ≠ d := fun h => (Finset.mem_sdiff.mp hd).2 (h ▸ Finset.mem_insert_self w Dv)
    exact lt_of_le_of_ne hLow hNe
  exact ⟨p,q,r,s,t,u,v,w,hDP,hTail,hOutside,hOrder,hLarger,hpList,hqList,hrList,hsList,htList,
    huList,hvList,hpCut,hqCut,hrCut,hsCut,htCut,hT6,hT7,hwLower,hwFloor,hwCut,hwCap,hwShape,
    x,hx,y,hy,hXY,hxLo,hyLo,hxB,hyF⟩

end OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport
