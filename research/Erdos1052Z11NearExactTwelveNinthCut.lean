import Erdos1052Z11NearExactTwelveSeedPrimes
import Erdos1052Z11NearExactTwelveNinthCutSupport
import Erdos1052Z11NearExactTwelveCriticalTail
import Erdos1052Z11NearExactTwelveBinaryValuation
import Erdos1052Z11NearExactTwelveBinaryPrefixCover
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveNinthCut

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases (nearExactTwelveSeventhCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearFourthThresholds (criticalLower)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTwelveFifthThresholds (near_exact_twelve_fifth_threshold)
open OMA.Erdos1052Z11NearExactTenSeventhThresholds (scaledCritical)
open OMA.Erdos1052Z11NearExactTwelveCriticalTail (threshold_le_of_critical_tail)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimesSupport (EighthSuccessorSupport seedPrefixOfEight)
open OMA.Erdos1052Z11NearExactTwelveSeedPrimes (near_exact_twelve_seed_primes)
open OMA.Erdos1052Z11NearExactTwelveNinthCutSupport (ninth_cut_of_threshold)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11NearExactTwelveBinaryValuation (binary_valuation_le_1306)
open OMA.Erdos1052Z11NearExactTwelveBinaryPrefixCover (binary_seed_cover_of_eight)
open OMA.Erdos1052Z11NearExactTwelveSeedSmall (binaryCoreFactors)
open OMA.Erdos1052Z11ExcludeNearExactTen (near_twelve_exterior_primes)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthTable before_eighth_of_catalogs)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private extend_gap_of_above_threshold from Erdos1052Z11NearExactTenSeventhThresholds

set_option maxRecDepth 28000
set_option maxHeartbeats 9000000

/-- In a critical window a candidate eighth successor lies above the upper endpoint. -/
def EighthCriticalWindowCertificate (b c : ℕ) : Prop :=
  ∀ {p q r s t u v w : ℕ},
    p ∈ nearMinimumCandidates b c → q ∈ nearSecondCandidates b c p →
    r ∈ nearThirdCandidates b c p q → s ∈ nearFourthCandidates b c p q r →
    t ∈ nearFifthCandidates b c p q r s → u ∈ nearExactTwelveSixthCandidates b c p q r s t →
    v ∈ nearExactTwelveSeventhCandidates b c p q r s t u →
    (p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s])) →
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 →
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30 →
    max v (lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v])) < w →
    41000000000000000000 < w → w < 201 * 10 ^ 29 →
    w < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t,u,v]) →
    w.Prime → EighthSuccessorSupport b c w ([p,q,r,s,t,u,v] : List ℕ).toFinset →
    (p ≤ scaledCritical (nearPrefixProducts b c []) (10 ^ 37) 8 ∧
      q ≤ scaledCritical (nearPrefixProducts b c [p]) (10 ^ 37) 7 ∧
      r ≤ scaledCritical (nearPrefixProducts b c [p,q]) (10 ^ 37) 6 ∧
      s ≤ scaledCritical (nearPrefixProducts b c [p,q,r]) (10 ^ 37) 5 ∧
      t ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s]) (10 ^ 37) 4 ∧
      u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) (10 ^ 37) 3 ∧
      v ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t,u]) (10 ^ 37) 2) →
    criticalLower (nearPrefixProducts b c [p,q,r,s,t,u,v]) (10 ^ 37) < w

private theorem threshold_after_eight_of_window {b c p q r s t u v w : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s)
    (hu : u ∈ nearExactTwelveSixthCandidates b c p q r s t)
    (hv : v ∈ nearExactTwelveSeventhCandidates b c p q r s t u)
    (hT7 : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v]) ≤ 5 * 10 ^ 30)
    (hOrder : ([p,q,r,s,t,u,v,w] : List ℕ).Pairwise (· < ·))
    (hWindow :
      p ≤ scaledCritical (nearPrefixProducts b c []) (10 ^ 37) 8 →
      q ≤ scaledCritical (nearPrefixProducts b c [p]) (10 ^ 37) 7 →
      r ≤ scaledCritical (nearPrefixProducts b c [p,q]) (10 ^ 37) 6 →
      s ≤ scaledCritical (nearPrefixProducts b c [p,q,r]) (10 ^ 37) 5 →
      t ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s]) (10 ^ 37) 4 →
      u ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t]) (10 ^ 37) 3 →
      v ≤ scaledCritical (nearPrefixProducts b c [p,q,r,s,t,u]) (10 ^ 37) 2 →
      criticalLower (nearPrefixProducts b c [p,q,r,s,t,u,v]) (10 ^ 37) < w) :
    lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u,v,w]) ≤ 10 ^ 37 := by
  have htLower : lowerThreshold (nearPrefixProducts b c [p,q,r,s]) < t :=
    (Finset.mem_filter.mp ht).2.2.1
  have huLower : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) < u :=
    (Finset.mem_filter.mp hu).2.2.1
  have hvLower : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v :=
    (Finset.mem_filter.mp hv).2.2.1
  have hProper4 := (near_fifth_threshold_bounds hb hc hp hq hr hs).2.1
  have hProper5 := extend_gap_of_above_threshold hProper4 htLower
  have hProper6 := extend_gap_of_above_threshold hProper5 huLower
  have hProper7 := extend_gap_of_above_threshold hProper6 hvLower
  have hBound := hT7.trans (by decide : 5 * 10 ^ 30 ≤ 10 ^ 37)
  apply threshold_le_of_critical_tail
    (R := nearPrefixProducts b c []) (xs := [p,q,r,s,t,u,v,w]) hProper7 hBound hOrder
  exact hWindow

/-- The eighth interval certificate places the ninth minimum below both seed divisors. -/
theorem near_exact_twelve_ninth_cut_of_windows {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hWindows : EighthCriticalWindowCertificate b c)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 12) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let C := insert c (coreWith2179742219647188991 b)
    ∃ p q r s t u v w z x y : ℕ,
      let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
      let D := C ∪ xs.toFinset
      (∀ d ∈ xs, d ∈ P \ C) ∧ xs.Pairwise (· < ·) ∧
      (P \ D).card = 3 ∧ z ∈ P \ D ∧ ((P \ D).erase z = {x,y}) ∧
      w < z ∧ z < remainingCountCutoff 3 (nearPrefixProducts b c xs) ∧ z < 3 * 10 ^ 37 + 7 ∧
      z < x ∧ z < y ∧ x ≠ y ∧ 10 ^ 41 ≤ x ∧ 10 ^ 39 ≤ y ∧
      x ∣ 2 ^ (padicValNat 2 n) + 1 ∧ y ∣ elevenSeed (n.factorization 11) ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ 10 ^ 37 ∧
      padicValNat 2 n ≤ 1306 ∧
      (∀ d ∈ D, d ∣ 2 ^ (padicValNat 2 n) + 1 → d ∈ binaryCoreFactors) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let C := insert c (coreWith2179742219647188991 b)
  obtain ⟨p,q,r,s,t,u,v,w,hDP,hThree,hOutside,hOrder,hLarger,hp,hq,hr,hs,ht,hu,hv,
    hpCut,hqCut,hrCut,hsCut,htCut,hT6,hT7,hwLower,hwFloor,hwCut,hwCap,hwShape,
    x,hx,y,hy,hxy,hxLo,hyLo,hxSeed,hySeed⟩ :=
    near_exact_twelve_seed_primes h hS hm4 he4 hb hCore hc hcD hExact
  let xs := ([p,q,r,s,t,u,v,w] : List ℕ)
  let D := C ∪ xs.toFinset
  have hD : seedPrefixOfEight b c v w ([p,q,r,s,t,u] : List ℕ).toFinset = D := by
    ext d
    simp [seedPrefixOfEight,C,xs,D,or_left_comm]
  rw [hD] at hDP hThree hx hy hLarger
  have hWP := (Finset.mem_sdiff.mp (hOutside w (by simp))).1
  have hwPrime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hWP).1).2).1
  have hvw : v < w := by
    have hEarlier := hOrder
    simp at hEarlier
    omega
  have hT8 := threshold_after_eight_of_window hb hc hp hq hr hs ht hu hv hT7 hOrder
    (fun hpK hqK hrK hsK htK huK hvK => hWindows hp hq hr hs ht hu hv
      ⟨hpCut,hqCut,hrCut,hsCut,htCut⟩ hT6 hT7 (max_lt_iff.mpr ⟨hvw,hwLower⟩)
      hwFloor hwCap hwCut hwPrime hwShape ⟨hpK,hqK,hrK,hsK,htK,huK,hvK⟩)
  have hDistinct : xs.Nodup := hOrder.imp (fun ha => ne_of_lt ha)
  obtain ⟨z,hz,hzCut,hzCap,hzx,hzy,hRest⟩ := ninth_cut_of_threshold h hS hm4 he4 hb hCore hc hcD
    hDistinct
    ⟨hOutside,hThree,hx,hy⟩ hxy hxLo hyLo hT8
  obtain ⟨hP,E,_⟩ := balance_of_n_with_core h hS hb hCore
  have hTail : P \ D = {z,x,y} := by rw [← hRest, Finset.insert_erase hz]
  have hT5 := near_exact_twelve_fifth_threshold hb hc hp hq hr hs ht
  have huBound : u < 481 * 10 ^ 26 := by
    have huCut : u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) :=
      (Finset.mem_filter.mp hu).2.2.2.1
    unfold remainingCountCutoff at huCut
    omega
  have hvBound : v < 851 * 10 ^ 27 := (Finset.mem_filter.mp hv).2.2.2.2.1
  have hmUpper := binary_valuation_le_1306 hP E hm4 he4 hb hc hDP hTail hOrder
    huBound hvBound hwCap hzCap hzx hzy hxy hxSeed hySeed
  have hmLower := (near_twelve_exterior_primes h hS hm4 he4 hb hCore hc hcD).2
  let U := ([p,q,r,s,t,u] : List ℕ).toFinset
  have hEarlier : ([p,q,r,s,t,u,v] : List ℕ).toFinset = insert v U := by
    ext d
    simp [U,or_comm,or_left_comm]
  have hLit : insert v U = ({p,q,r,s,t,u,v} : Finset ℕ) := by
    ext d
    simp [U,or_comm,or_left_comm]
  have hPrior : insert v U ⊆ beforeEighthTable b c := by
    rw [hLit]
    exact before_eighth_of_catalogs hb hc hp hq hr hs ht hu hv
  have hPrimePrefix (d : ℕ) (hd : d ∈ seedPrefixOfEight b c v w U) : d.Prime ∧ d ≠ 2 := by
    rw [hD] at hd
    exact hP d (hDP hd)
  have hCover := binary_seed_cover_of_eight hb hc hm4 hmLower (by omega : padicValNat 2 n < 1318)
    hPrior hwFloor hwCap (hEarlier ▸ hwShape) hPrimePrefix
  rw [hD] at hCover
  exact ⟨p,q,r,s,t,u,v,w,z,x,y,hOutside,hOrder,hThree,hz,hRest,hLarger z hz,
    hzCut,hzCap,hzx,hzy,hxy,hxLo,hyLo,hxSeed,hySeed,hT8,hmUpper,hCover⟩

end OMA.Erdos1052Z11NearExactTwelveNinthCut

#print axioms OMA.Erdos1052Z11NearExactTwelveNinthCut.near_exact_twelve_ninth_cut_of_windows
