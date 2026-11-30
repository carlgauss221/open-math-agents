import Erdos1052Z11NearEightCandidates
import Erdos1052Z11NearEightPrefixChecks
import Erdos1052Z11NearEightSuccessorShapes
import Erdos1052Z11NearEightPrefixArithmetic
import Erdos1052Z11NearEightBinaryCut
import Erdos1052Z11NearEightBinaryValuation
import Erdos1052Z11ExcludeNearExactSix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeNearExactEight

open scoped BigOperators
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearEightPrefixChecks
  (second_cut_check third_cut_check fourth_cut_check fifth_cut_check sixth_cut_check)
open OMA.Erdos1052Z11NearEightSuccessorShapes (near_eight_successor_shape)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds
open OMA.Erdos1052Z11NearSixPrefixArithmetic (near_feasible_of_balance)
open OMA.Erdos1052Z11NearEightPrefixArithmetic
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearEightBinaryCut (last_prime_ge_of_binary_seed)
open OMA.Erdos1052Z11NearEightBinaryValuation (near_eight_binary_valuation)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11ExcludeNearExactSix (near_eight_exterior_primes)
open private take_least lt_next insert_least_remainder first_floor mem_base_tail
  from Erdos1052Z11ExcludeNearExactSix
open OMA.Erdos1052Z11ExcludeExactTwelveExterior (fourteen_exterior_primes)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512

private theorem bounded_successor_ranges (rank : Fin 5) : nearEightLimit rank ≤ 94 * 10 ^ 24 := by
  fin_cases rank <;> decide

private theorem next_eligible {m e b c x : ℕ} {P U : Finset ℕ} {rank : Fin 5}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hParents : ∀ d ∈ U, d ∈ nearEightParents b c rank)
    (hx : x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hxMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), x ≤ q)
    (hxLo : nearEightFloor < x) (hxHi : x < nearEightLimit rank) :
    x ∈ nearEightCoreCandidates b c rank ∨ ∃ d ∈ U, (d, x) ∈ nearEightSourcePairs b c rank := by
  have hxPrime := (hP x (Finset.mem_sdiff.mp hx).1).1
  rcases near_eight_successor_shape hP E hm4 he4 hb hc hD hU hUFloor hx hxMin
    (hxHi.trans_le (bounded_successor_ranges rank)) with
    ⟨a, j, F, ha, _, _, hF, hCard, hShape⟩ | ⟨a, j, d, ha, _, _, hd, hShape⟩
  · exact Or.inl (near_eight_core_cases hb hc hxPrime hxLo hxHi hF hCard ha hShape)
  · exact Or.inr ⟨d, hd, near_eight_source_cases hb hc hxPrime hxLo hxHi (hParents d hd) ha hShape⟩

private theorem candidate_of_eligible {b c x : ℕ} {U : Finset ℕ} {rank : Fin 5}
    (hEligible : x ∈ nearEightCoreCandidates b c rank ∨ ∃ d ∈ U, (d, x) ∈ nearEightSourcePairs b c rank) :
    x ∈ nearEightCandidates b c rank := by
  rcases hEligible with hCore | ⟨d, _, hSource⟩
  · exact Finset.mem_union_left _ hCore
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d, x), hSource, rfl⟩)

/-- Exactly eight exterior primes are impossible when a close prime is present. -/
theorem no_near_exact_eight_of_balance {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ v ∈ P, v.Prime ∧ v ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ v ∈ P, (v + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ v ∈ P, v)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P) :
    (P \ coreWith2179742219647188991 b).card ≠ 8 := by
  let C := coreWith2179742219647188991 b
  let D := insert c C
  intro hEight
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hCountC : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCore
  have hCountD := Finset.card_sdiff_add_card_eq_card hDP
  have hDCard : D.card = C.card + 1 := Finset.card_insert_of_notMem (near_core_data hb hc).1
  change (P \ C).card = 8 at hEight
  have hSeven : (P \ D).card = 7 := by omega
  obtain ⟨p, hp, hpMin, hSix⟩ := take_least (k := 6) hSeven
  let Dp := insert p D
  obtain ⟨q, hq, hqMin, hFive⟩ := take_least (k := 5) hSix
  let Dq := insert q Dp
  obtain ⟨r, hr, hrMin, hFour⟩ := take_least (k := 4) hFive
  let Dr := insert r Dq
  obtain ⟨s, hs, hsMin, hThree⟩ := take_least (k := 3) hFour
  let Ds := insert s Dr
  obtain ⟨u, hu, huMin, hTwo⟩ := take_least (k := 2) hThree
  let Du := insert u Ds
  obtain ⟨v, hv, hvMin, hOne⟩ := take_least (k := 1) hTwo
  let Dv := insert v Du
  obtain ⟨z, hSingle⟩ := Finset.card_eq_one.mp hOne
  have hz : z ∈ P \ Dv := hSingle ▸ Finset.mem_singleton_self z
  have hpq := lt_next hpMin hq
  have hqr := lt_next hqMin hr
  have hrs := lt_next hrMin hs
  have hsu := lt_next hsMin hu
  have huv := lt_next huMin hv
  have hvz := lt_next hvMin hz
  have hEndTail : P \ Du = {v,z} := by
    rw [insert_least_remainder hv, hSingle]
  have hTail : P \ D = {p,q,r,s,u,v,z} := by
    calc
      P \ D = insert p (P \ Dp) := insert_least_remainder hp
      _ = insert p (insert q (P \ Dq)) :=
        congrArg (fun T => insert p T) (insert_least_remainder hq)
      _ = insert p (insert q (insert r (P \ Dr))) :=
        congrArg (fun T => insert p (insert q T)) (insert_least_remainder hr)
      _ = insert p (insert q (insert r (insert s (P \ Ds)))) :=
        congrArg (fun T => insert p (insert q (insert r T))) (insert_least_remainder hs)
      _ = insert p (insert q (insert r (insert s (insert u (P \ Du))))) :=
        congrArg (fun T => insert p (insert q (insert r (insert s T)))) (insert_least_remainder hu)
      _ = {p,q,r,s,u,v,z} := by rw [hEndTail]
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hpPos := (hP p hpP).1.pos
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hqPos := (hP q hqP).1.pos
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hDrP : Dr ⊆ P := Finset.insert_subset hrP hDqP
  have hrPos := (hP r hrP).1.pos
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  have hDsP : Ds ⊆ P := Finset.insert_subset hsP hDrP
  have hsPos := (hP s hsP).1.pos
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  have hDuP : Du ⊆ P := Finset.insert_subset huP hDsP
  have huPos := (hP u huP).1.pos
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  have hvPos := (hP v hvP).1.pos
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  have hAbundance := abundance_eq_of_balance hP E
  let R := nearProducts b c
  have hB : 0 < R.2 := by
    change 0 < (nearProducts b c).2
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hW := near_weight_eq hb hc hP hDP
  let Rp := extendProducts R p
  have hBp : 0 < Rp.2 := Nat.mul_pos hB hpPos
  have hWp := extend_weight_eq hpPos hpOut hW
  let Rq := extendProducts Rp q
  have hBq : 0 < Rq.2 := Nat.mul_pos hBp hqPos
  have hWq := extend_weight_eq hqPos hqOut hWp
  let Rr := extendProducts Rq r
  have hBr : 0 < Rr.2 := Nat.mul_pos hBq hrPos
  have hWr := extend_weight_eq hrPos hrOut hWq
  let Rs := extendProducts Rr s
  have hBs : 0 < Rs.2 := Nat.mul_pos hBr hsPos
  have hWs := extend_weight_eq hsPos hsOut hWr
  let Ru := extendProducts Rs u
  have hBu : 0 < Ru.2 := Nat.mul_pos hBs huPos
  have hWu := extend_weight_eq huPos huOut hWs
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hB hW hAbundance
  have hpFloor := (first_floor hb hc).trans_lt hpThreshold
  have hpHi : p < firstLimit :=
    lt_seeded_cut_of_balance hm he hDP hSeven hpMin hpPos (by decide) hB hW hAbundance (first_cut_check hb hc)
  have hP0 := next_eligible (rank := 0) (U := ∅) hP E hm4 he4 hb hc hDP
    (Finset.empty_subset _) (by simp) (by simp) (by simpa only [Finset.union_empty] using hp)
    (by simpa only [Finset.union_empty] using hpMin) hpFloor hpHi
  have hpCore : p ∈ nearEightCoreCandidates b c 0 := by simpa using hP0
  have hpCandidate : p ∈ nearEightCandidates b c 0 := Finset.mem_union_left _ hpCore
  have hFp := near_feasible_of_balance hm he hDP hSeven hp hpMin hpPos hB hW hAbundance
  have hqCut : belowSeededCut Rp 6 secondLimit :=
    second_cut_check hb hc hpCore hFp
  have hqHi : q < secondLimit :=
    lt_seeded_cut_of_balance hm he hDpP hSix hqMin hqPos (by decide) hBp hWp
      hAbundance hqCut
  have hqFloor := hpFloor.trans hpq
  have hFq := near_feasible_of_balance hm he hDpP hSix hq hqMin hqPos
    hBp hWp hAbundance
  have hUq : D ∪ ({p} : Finset ℕ) = Dp := by
    ext d
    simp [Dp]
  have hPastq (d : ℕ) (hd : d ∈ ({p} : Finset ℕ)) : d ∈ P \ D := by
    simp at hd
    rcases hd with rfl
    exact hp
  have hFloorq (d : ℕ) (hd : d ∈ ({p} : Finset ℕ)) : nearEightFloor ≤ d := by
    simp at hd
    rcases hd with rfl
    exact hpFloor.le
  have hParentsq (d : ℕ) (hd : d ∈ ({p} : Finset ℕ)) : d ∈ nearEightParents b c 1 := by
    simp at hd
    rcases hd with rfl
    exact near_eight_parent_mem hb hc (by decide : (0 : Fin 5) < 1) hpCandidate
  have hqEligible := next_eligible (rank := 1) hP E hm4 he4 hb hc hDP hPastq hFloorq hParentsq
    (hUq.symm ▸ hq) (hUq.symm ▸ hqMin) hqFloor hqHi
  have hqCandidate := candidate_of_eligible hqEligible
  have hrCut : belowSeededCut Rq 5 thirdLimit :=
    third_cut_check hb hc hpCore hFp hqEligible hpq hFq
  have hrHi : r < thirdLimit :=
    lt_seeded_cut_of_balance hm he hDqP hFive hrMin hrPos (by decide) hBq hWq
      hAbundance hrCut
  have hrFloor := hqFloor.trans hqr
  have hFr := near_feasible_of_balance hm he hDqP hFive hr hrMin hrPos
    hBq hWq hAbundance
  have hUr : D ∪ ({p,q} : Finset ℕ) = Dq := by
    ext d
    simp [Dq, Dp, or_left_comm]
  have hPastr (d : ℕ) (hd : d ∈ ({p,q} : Finset ℕ)) : d ∈ P \ D := by
    simp at hd
    rcases hd with rfl | rfl
    · exact hp
    · exact mem_base_tail (Finset.subset_insert p D) hq
  have hFloorr (d : ℕ) (hd : d ∈ ({p,q} : Finset ℕ)) : nearEightFloor ≤ d := by
    simp at hd
    rcases hd with rfl | rfl
    · exact hpFloor.le
    · exact hqFloor.le
  have hParentsr (d : ℕ) (hd : d ∈ ({p,q} : Finset ℕ)) : d ∈ nearEightParents b c 2 := by
    simp at hd
    rcases hd with rfl | rfl
    · exact near_eight_parent_mem hb hc (by decide : (0 : Fin 5) < 2) hpCandidate
    · exact near_eight_parent_mem hb hc (by decide : (1 : Fin 5) < 2) hqCandidate
  have hrEligible := next_eligible (rank := 2) hP E hm4 he4 hb hc hDP hPastr hFloorr hParentsr
    (hUr.symm ▸ hr) (hUr.symm ▸ hrMin) hrFloor hrHi
  have hrCandidate := candidate_of_eligible hrEligible
  have hsCut : belowSeededCut Rr 4 fourthLimit :=
    fourth_cut_check hb hc hpCore hFp hqEligible hpq hFq hrEligible hqr hFr
  have hsHi : s < fourthLimit :=
    lt_seeded_cut_of_balance hm he hDrP hFour hsMin hsPos (by decide) hBr hWr
      hAbundance hsCut
  have hsFloor := hrFloor.trans hrs
  have hFs := near_feasible_of_balance hm he hDrP hFour hs hsMin hsPos
    hBr hWr hAbundance
  have hUs : D ∪ ({p,q,r} : Finset ℕ) = Dr := by
    ext d
    simp [Dr, Dq, Dp, or_left_comm]
  have hPasts (d : ℕ) (hd : d ∈ ({p,q,r} : Finset ℕ)) : d ∈ P \ D := by
    simp at hd
    rcases hd with rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail (Finset.subset_insert p D) hq
    · exact mem_base_tail ((Finset.subset_insert p D).trans (Finset.subset_insert q Dp)) hr
  have hFloors (d : ℕ) (hd : d ∈ ({p,q,r} : Finset ℕ)) : nearEightFloor ≤ d := by
    simp at hd
    rcases hd with rfl | rfl | rfl
    · exact hpFloor.le
    · exact hqFloor.le
    · exact hrFloor.le
  have hParentss (d : ℕ) (hd : d ∈ ({p,q,r} : Finset ℕ)) : d ∈ nearEightParents b c 3 := by
    simp at hd
    rcases hd with rfl | rfl | rfl
    · exact near_eight_parent_mem hb hc (by decide : (0 : Fin 5) < 3) hpCandidate
    · exact near_eight_parent_mem hb hc (by decide : (1 : Fin 5) < 3) hqCandidate
    · exact near_eight_parent_mem hb hc (by decide : (2 : Fin 5) < 3) hrCandidate
  have hsEligible := next_eligible (rank := 3) hP E hm4 he4 hb hc hDP hPasts hFloors hParentss
    (hUs.symm ▸ hs) (hUs.symm ▸ hsMin) hsFloor hsHi
  have hsCandidate := candidate_of_eligible hsEligible
  have huCut : belowSeededCut Rs 3 fifthLimit :=
    fifth_cut_check hb hc hpCore hFp hqEligible hpq hFq hrEligible hqr hFr hsEligible hrs hFs
  have huHi : u < fifthLimit :=
    lt_seeded_cut_of_balance hm he hDsP hThree huMin huPos (by decide) hBs hWs
      hAbundance huCut
  have huFloor := hsFloor.trans hsu
  have hFu := near_feasible_of_balance hm he hDsP hThree hu huMin huPos
    hBs hWs hAbundance
  have hUu : D ∪ ({p,q,r,s} : Finset ℕ) = Ds := by
    ext d
    simp [Ds, Dr, Dq, Dp, or_left_comm]
  have hPastu (d : ℕ) (hd : d ∈ ({p,q,r,s} : Finset ℕ)) : d ∈ P \ D := by
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail (Finset.subset_insert p D) hq
    · exact mem_base_tail ((Finset.subset_insert p D).trans (Finset.subset_insert q Dp)) hr
    · exact mem_base_tail (((Finset.subset_insert p D).trans (Finset.subset_insert q Dp)).trans (Finset.subset_insert r Dq)) hs
  have hFlooru (d : ℕ) (hd : d ∈ ({p,q,r,s} : Finset ℕ)) : nearEightFloor ≤ d := by
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hpFloor.le
    · exact hqFloor.le
    · exact hrFloor.le
    · exact hsFloor.le
  have hParentsu (d : ℕ) (hd : d ∈ ({p,q,r,s} : Finset ℕ)) : d ∈ nearEightParents b c 4 := by
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact near_eight_parent_mem hb hc (by decide : (0 : Fin 5) < 4) hpCandidate
    · exact near_eight_parent_mem hb hc (by decide : (1 : Fin 5) < 4) hqCandidate
    · exact near_eight_parent_mem hb hc (by decide : (2 : Fin 5) < 4) hrCandidate
    · exact near_eight_parent_mem hb hc (by decide : (3 : Fin 5) < 4) hsCandidate
  have huEligible := next_eligible (rank := 4) hP E hm4 he4 hb hc hDP hPastu hFlooru hParentsu
    (hUu.symm ▸ hu) (hUu.symm ▸ huMin) huFloor huHi
  have huCandidate := candidate_of_eligible huEligible
  obtain ⟨hSixthCut, hEndCheck⟩ :=
    sixth_cut_check hb hc hpCore hFp hqEligible hpq hFq hrEligible hqr hFr
      hsEligible hrs hFs huEligible hsu hFu
  have hvHi : v < sixthLimit :=
    lt_seeded_cut_of_balance hm he hDuP hTwo hvMin hvPos (by decide) hBu hWu hAbundance hSixthCut
  have hvThreshold := threshold_lt_of_balance hDuP hv hvPos hBu hWu hAbundance
  obtain ⟨_, _, hmLo, hmHi⟩ := near_eight_binary_valuation hP E hm4 he4 hb hc hDP hTail hpThreshold
    hpq hqr hrs hsu huv hvz hpHi hqHi hrHi hsHi huHi hvHi
  have hzLarge := last_prime_ge_of_binary_seed hb hc hP E hm4 hmLo hmHi hCore hcP hTail
    hpq hqr hrs hsu huv hvz hpCandidate hqCandidate hrCandidate hsCandidate huCandidate hvHi
  exact no_two_tail_of_checks hm he hDuP hEndTail hvz hvThreshold hzLarge hBu hWu hAbundance hEndCheck

/-- The close-prime profiles require at least ten exterior simple primes. -/
theorem near_ten_exterior_primes {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    10 ≤ (P \ coreWith2179742219647188991 b).card ∧ 414 ≤ padicValNat 2 n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨hEight, hm⟩ := near_eight_exterior_primes h hS hm4 he4 hb hCore hc hcD
  have hNo := no_near_exact_eight_of_balance hP E hm4 he4 hb hCoreP hc hcP
  have hOdd := card_odd_of_balance hP E hm4 he4
  have hSize : (coreWith2179742219647188991 b).card = 45 :=
    (by decide +kernel : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45) b hb
  have hSum := Finset.card_sdiff_add_card_eq_card hCoreP
  exact ⟨by omega, hm⟩

/-- Either 45-prime core requires at least ten exterior simple primes. -/
theorem ten_exterior_primes_of_core45 {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    10 ≤ (P \ coreWith2179742219647188991 b).card ∧ 394 ≤ padicValNat 2 n := by
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · obtain ⟨hCount, hm⟩ := fourteen_exterior_primes h hS hm4 he4 hb hCore hAbsent
    exact ⟨(by decide : 10 ≤ 14).trans hCount, hm⟩
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    obtain ⟨hCount, hm⟩ := near_ten_exterior_primes h hS hm4 he4 hb hCore hc hcD
    exact ⟨hCount, (by decide : 394 ≤ 414).trans hm⟩

end OMA.Erdos1052Z11ExcludeNearExactEight
