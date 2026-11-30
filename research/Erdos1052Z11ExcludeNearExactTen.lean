import Erdos1052Z11NearExactTenSeedPrimes
import Erdos1052Z11NearExactTenSeedPrefixFeasibility
import Erdos1052Z11NearExactTenSeventhSourceGap
import Erdos1052Z11NearExactTenSeventhSuccessorShapes
import Erdos1052Z11NearExactTenSeedCore
import Erdos1052Z11NearExactTenEarlySourceGaps
import Erdos1052Z11ExcludeNearExactEight
import Erdos1052Z11NearExactTenSeedTraversal
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeNearExactTen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data near_core_twopow_dvd)
open OMA.Erdos1052Z11NearExactTenBaseCount (near_count_sub_after_close near_exterior_card_odd_of_balance)
open OMA.Erdos1052Z11OutsideCountLowerBinary (binary_ge_core_add_card)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11ExcludeNearExactEight (near_ten_exterior_primes)
open OMA.Erdos1052Z11ExcludeExactTwelveExterior (fourteen_exterior_primes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearExactTenSeedCatalog (basesBeforeFifth basesBeforeSixth)
open OMA.Erdos1052Z11NearExactTenSeedFifthCover (bases_before_sixth_subset beforeSixthTable)
open OMA.Erdos1052Z11NearExactTenSeedPrimes (near_exact_ten_two_seed_primes)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenCountBalance (raw_products_lt_two_of_balance)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTenSeedWindowBalance
  (seventh_seed_window_of_balance seed_window_upper_lt_of_threshold)
open OMA.Erdos1052Z11NearExactTenSeedWindowRound
  (roundedSeedWindowUpper seed_window_upper_le_rounded)
open OMA.Erdos1052Z11NearExactTenSeedCuts (seededRemainingCutoff)
open OMA.Erdos1052Z11NearExactTenSeedPrefixFeasibility (seeded_prefix_cut_of_balance)
open OMA.Erdos1052Z11NearExactTenSeventhSuccessorShapes (near_exact_ten_seventh_successor_shape)
open OMA.Erdos1052Z11NearExactTenSeedCore
open OMA.Erdos1052Z11NearExactTenEarlySourceGaps
open OMA.Erdos1052Z11NearExactTenSeventhSourceGap
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private second_mem third_mem fourth_mem from Erdos1052Z11NearExactTenSeedCatalog
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512

private theorem first_five_covered {b c p q r s t d : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hd : d ∈ ({p,q,r,s,t} : Finset ℕ)) : d ∈ beforeSixthTable b c := by
  have hp' : p ∈ basesBeforeFifth b c := Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hq' := second_mem hq
  have hr' := third_mem hr
  have hs' := fourth_mem hs
  have hBase (z : ℕ) (hz : z ∈ basesBeforeFifth b c) : z ∈ basesBeforeSixth b c :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  have ht' : t ∈ basesBeforeSixth b c := by
    unfold nearFifthCandidates at ht
    rcases Finset.mem_union.mp (Finset.mem_filter.mp ht).1 with hCore | hSource
    · rcases Finset.mem_union.mp hCore with hCore | hExtra
      · exact hBase t (Finset.mem_union_right _ (Finset.mem_union_left _ hCore))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hExtra)
    · obtain ⟨z,hz,htSource⟩ := Finset.mem_biUnion.mp hSource
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨z,?_ ,htSource⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hp',hq',hr',hs']
  apply bases_before_sixth_subset hb hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  exacts [hBase _ hp',hBase _ hq',hBase _ hr',hBase _ hs',ht']

private theorem first_clears_core_floor {b c p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) : coreFloor < p := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ p ∈ nearMinimumCandidates b c,
      coreFloor < p := by decide +kernel
  exact hCheck b hb c hc p hp

/-- Closing-window certificates for the first six minimum choices. -/
def NearTenWindowCertificate (b c : ℕ) : Prop :=
  ∀ p q r s t u : ℕ,
    p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
    r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
    t ∈ nearFifthCandidates b c p q r s → u ∈ nearExactTenSixthCandidates b c p q r s t →
    (p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s])) →
    (p < seededRemainingCutoff 7 (nearPrefixProducts b c []) ∧
      q < seededRemainingCutoff 6 (nearPrefixProducts b c [p]) ∧
      r < seededRemainingCutoff 5 (nearPrefixProducts b c [p,q]) ∧
      s < seededRemainingCutoff 4 (nearPrefixProducts b c [p,q,r]) ∧
      t < seededRemainingCutoff 3 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < seededRemainingCutoff 2 (nearPrefixProducts b c [p,q,r,s,t])) →
    let T := lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u])
    let H := roundedSeedWindowUpper T
    ∃ lo hi i j : ℕ, lo ≤ T ∧ H ≤ hi ∧ nearSeedCoreGapOK b c i lo hi = true ∧
      nearSeedEarlyGapOK b c j lo hi = true ∧ seventhSeedSourceEmpty u T H = true ∧
      seventhSeedMixedEmpty u T H = true

/-- The seventh minimum cannot have any admissible successor in the checked interval. -/
theorem exclude_exact_ten_with_close_of_windows {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hWindows : NearTenWindowCertificate b c)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 10) : False := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_,hc2,hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hCP : C ⊆ P := Finset.insert_subset hcP hCoreP
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  obtain ⟨p,q,r,s,t,u,v,x,y,hDP,hTail,hOuter,hxy,hxFloor,hyFloor,_,_,hp,hq,hr,hs,ht,hu,
    hpq,hqr,hrs,hst,htu,huv,hvCap,hpCut,hqCut,hrCut,hsCut,htCut,_,_,hThreshold⟩ :=
    near_exact_ten_two_seed_primes h hS hm4 he4 hb hCore hc hcD hExact
  let U : Finset ℕ := {p,q,r,s,t,u}
  let D := C ∪ U
  let L : List ℕ := [p,q,r,s,t,u,v]
  let R := nearPrefixProducts b c [p,q,r,s,t,u]
  have hUeq : ([p,q,r,s,t,u] : List ℕ).toFinset = U := by simp [U]
  have hDeq : D = insert u (insert t (insert s (insert r (insert q (insert p C))))) := by
    ext a
    simp [D,U,or_left_comm]
  rw [← hDeq] at hDP hTail
  have hUP : U ⊆ P \ C := fun a ha => hOuter a (List.mem_toFinset.mp (hUeq.symm ▸ ha))
  have hTail' : P \ C = U ∪ {v,x,y} := by
    ext a
    constructor
    · intro ha
      by_cases haU : a ∈ U
      · exact Finset.mem_union_left _ haU
      · have haD : a ∉ D := fun hd => (Finset.mem_union.mp hd).elim (Finset.mem_sdiff.mp ha).2 haU
        exact Finset.mem_union_right _ (hTail ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,haD⟩)
    · intro ha
      rcases Finset.mem_union.mp ha with haU | haTail
      · exact hUP haU
      · have ham := Finset.mem_sdiff.mp (hTail.symm ▸ haTail)
        exact Finset.mem_sdiff.mpr ⟨ham.1,fun haC => ham.2 (Finset.mem_union_left _ haC)⟩
  have hL : P \ C = L.toFinset ∪ {x,y} := by
    rw [hTail']
    ext a
    simp [U,L,or_left_comm]
  have hOrder : L.Pairwise (· < ·) := by
    simp [L]
    omega
  have hvx : v ≠ x := by omega
  have hvy : v ≠ y := by omega
  have hXno : x ∉ L := by simp [L]; omega
  have hYno : y ∉ L := by simp [L]; omega
  have hCuts {i : ℕ} (hi : i < 6) :=
    seeded_prefix_cut_of_balance hP E hm he hb hc hCP (xs := L) rfl hOrder hL
      hXno hYno hxy hxFloor hyFloor hThreshold (i := i) hi
  obtain ⟨lo,hi,i,j,hLo,hHi,hCoreGap,hEarlyGap,hUS,hUM⟩ :=
    hWindows p q r s t u hp hq hr hs ht hu ⟨hpCut,hqCut,hrCut,hsCut,htCut⟩
      ⟨hCuts (i := 0) (by decide),hCuts (i := 1) (by decide),hCuts (i := 2) (by decide),
        hCuts (i := 3) (by decide),hCuts (i := 4) (by decide),hCuts (i := 5) (by decide)⟩
  have hNodup : ([p,q,r,s,t,u] : List ℕ).Nodup := by simp; omega
  obtain ⟨hDen,hW⟩ := near_prefix_products_data hP hb hc hCP hNodup hOuter
  rw [hUeq] at hW
  have hRaw : R.1 < 2 * R.2 := raw_products_lt_two_of_balance hP E hDP hDen hW
  obtain ⟨hNumLt,hUniform⟩ := seed_window_upper_lt_of_threshold hRaw hThreshold
  obtain ⟨hvLow,hvHigh⟩ := seventh_seed_window_of_balance hP E hm he hDP hTail hvx hvy hxy
    hxFloor hyFloor hDen hW hNumLt
  have hvRounded := hvHigh.trans (seed_window_upper_le_rounded hRaw hThreshold)
  have hvHi : v < coreUpper := hvHigh.trans_lt hUniform
  have hpFloor := first_clears_core_floor hb hc hp
  have hvFloor : coreFloor < v := hpFloor.trans (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans huv)))))
  have hUFloor (a : ℕ) (ha : a ∈ U) : 41000000000000000000 ≤ a := by
    change 41000000000000000000 < p at hpFloor
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hv : v ∈ P \ D := by rw [hTail]; simp
  have hvMin (a : ℕ) (ha : a ∈ P \ D) : v ≤ a := by
    rw [hTail] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  have hShape := near_exact_ten_seventh_successor_shape hP E hm4 he4 hb hc hCP hUP hUFloor hv hvMin hvHi
  have hEarlier (a : ℕ) (ha : a ∈ U) (hua : a ≠ u) : a ∈ beforeSixthTable b c := by
    apply first_five_covered hb hc hp hq hr hs ht
    simpa only [U,Finset.mem_insert,Finset.mem_singleton,hua,or_false] using ha
  have hvUpper : v ≤ hi := hvRounded.trans hHi
  have hvLower : lo < v := hLo.trans_lt hvLow
  rcases hShape with hCoreOnly | hSource | hMixed
  · obtain ⟨a,j,F,ha,hA,hJ,hF,hFCard,hEq⟩ := hCoreOnly
    exact (not_lt_of_ge hvUpper)
      (near_seed_core_gap_excludes hb hc hvFloor hvHi hF hFCard ha hA hJ hEq hCoreGap hvLower)
  · obtain ⟨a,k,d,ha,hA,hJ,hd,hEq⟩ := hSource
    by_cases hdu : d = u
    · subst d
      exact (not_lt_of_ge hvRounded) (seventh_seed_source_window_excludes
        (by have := hUFloor u hd; omega) hUS ha hA hJ hEq hvLow)
    · have hMem := early_source_mem hb hc (hEarlier d hd hdu) hvFloor hvHi ha hA hJ hEq
      exact (not_lt_of_ge hvUpper) (CoreTree.gap_excludes (early_source_tree_valid hb hc)
        hEarlyGap hMem hvLower)
  · obtain ⟨d,f,hd,_,rfl,hEq⟩ := hMixed
    by_cases hdu : d = u
    · subst d
      exact (not_lt_of_ge hvRounded) (seventh_seed_mixed_window_excludes hUM hEq hvLow)
    · have hMem := early_mixed_source_mem hb hc (hEarlier d hd hdu) hvFloor hvHi hEq
      exact (not_lt_of_ge hvUpper) (CoreTree.gap_excludes (early_source_tree_valid hb hc)
        hEarlyGap hMem hvLower)

/-- The close-prime profiles require twelve exteriors and binary exponent at least 422. -/
theorem near_twelve_exterior_primes_of_windows {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (hWindows : NearTenWindowCertificate b c) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    12 ≤ (P \ coreWith2179742219647188991 b).card ∧ 422 ≤ padicValNat 2 n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_,hc2,hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hTen : 10 ≤ (P \ coreWith2179742219647188991 b).card :=
    (near_ten_exterior_primes h hS hm4 he4 hb hCore hc hcD).1
  have hNo : (P \ coreWith2179742219647188991 b).card ≠ 10 :=
    exclude_exact_ten_with_close_of_windows h hS hm4 he4 hb hCore hc hcD hWindows
  have hParity : (P \ insert c (coreWith2179742219647188991 b)).card % 2 = 1 :=
    near_exterior_card_odd_of_balance hP E hm4 he4 hb hc hCoreP hcP
  have hShift : (P \ insert c (coreWith2179742219647188991 b)).card + 1 =
      (P \ coreWith2179742219647188991 b).card := near_count_sub_after_close hb hc hcP
  have hCount : 12 ≤ (P \ coreWith2179742219647188991 b).card := by omega
  have hBinary : 409 + (P \ insert c (coreWith2179742219647188991 b)).card ≤ padicValNat 2 n :=
    binary_ge_core_add_card hP E hm4 he4 (Finset.insert_subset hcP hCoreP)
      (near_core_twopow_dvd hb hc)
  exact ⟨hCount,by omega⟩

private theorem certified_close_windows {b c : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) : NearTenWindowCertificate b c := by
  intro p q r s t u hp hq hr hs ht hu hOriginal hSeed
  exact OMA.Erdos1052Z11NearExactTenSeedTraversal.near_exact_ten_seed_windows_checked
    hb hc hp hq hr hs ht hu hOriginal hSeed

/-- Ten primes outside the original 45-prime core are impossible when a close prime divides n. -/
theorem exclude_exact_ten_with_close {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 10) : False :=
  exclude_exact_ten_with_close_of_windows h hS hm4 he4 hb hCore hc hcD
    (certified_close_windows hb hc) hExact

/-- A close prime forces at least twelve exteriors and binary exponent at least 422. -/
theorem near_twelve_exterior_primes {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    12 ≤ (P \ coreWith2179742219647188991 b).card ∧ 422 ≤ padicValNat 2 n :=
  near_twelve_exterior_primes_of_windows h hS hm4 he4 hb hCore hc hcD (certified_close_windows hb hc)

/-- Either original core has at least twelve exteriors. -/
theorem twelve_exterior_primes_of_core45 {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    12 ≤ (P \ coreWith2179742219647188991 b).card ∧ 394 ≤ padicValNat 2 n := by
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · obtain ⟨hCount,hm⟩ := fourteen_exterior_primes h hS hm4 he4 hb hCore hAbsent
    exact ⟨(by decide : 12 ≤ 14).trans hCount,hm⟩
  · push Not at hAbsent
    obtain ⟨c,hc,hcD⟩ := hAbsent
    obtain ⟨hCount,hm⟩ := near_twelve_exterior_primes h hS hm4 he4 hb hCore hc hcD
    exact ⟨hCount,(by decide : 394 ≤ 422).trans hm⟩

end OMA.Erdos1052Z11ExcludeNearExactTen
