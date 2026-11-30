import Erdos1052Z11NearSixCandidates
import Erdos1052Z11NearSixPrefixChecks
import Erdos1052Z11NearSixSuccessorShapes
import Erdos1052Z11NearSixPrefixArithmetic
import Erdos1052Z11NearSixBinaryCut
import Erdos1052Z11ExcludeNearExactFour
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeNearExactSix

open scoped BigOperators
open OMA.Erdos1052Z11NearSixCandidates
open OMA.Erdos1052Z11NearSixPrefixChecks (second_cut_check third_cut_check fourth_cut_check fifth_cut_check)
open OMA.Erdos1052Z11NearSixSuccessorShapes (near_six_successor_shape)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds
open OMA.Erdos1052Z11NearSixPrefixArithmetic
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearSixBinaryCut (no_five_near_tail_of_binary_cut)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11ExcludeNearExactFour (near_six_exterior_primes)
open OMA.Erdos1052Z11ExcludeExactTwelveExterior (fourteen_exterior_primes)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

private theorem take_least {P D : Finset ℕ} {k : ℕ} (hCard : (P \ D).card = k + 1) :
    ∃ p ∈ P \ D, (∀ q ∈ P \ D, p ≤ q) ∧ (P \ insert p D).card = k := by
  have hNE : (P \ D).Nonempty := Finset.card_pos.mp (by omega)
  let p := (P \ D).min' hNE
  have hp : p ∈ P \ D := (P \ D).min'_mem hNE
  refine ⟨p, hp, fun q hq => (P \ D).min'_le q hq, ?_⟩
  rw [Finset.sdiff_insert, Finset.card_erase_of_mem hp, hCard]
  omega

private theorem lt_next {P D : Finset ℕ} {p q : ℕ}
    (hMin : ∀ u ∈ P \ D, p ≤ u) (hq : q ∈ P \ insert p D) : p < q := by
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hqD : q ∈ P \ D := Finset.mem_sdiff.mpr ⟨hqP, fun h => hqOut (Finset.mem_insert_of_mem h)⟩
  exact lt_of_le_of_ne (hMin q hqD) (fun h => hqOut (h ▸ Finset.mem_insert_self p D))

private theorem insert_least_remainder {P D : Finset ℕ} {p : ℕ} (hp : p ∈ P \ D) :
    P \ D = insert p (P \ insert p D) := by
  rw [Finset.sdiff_insert, Finset.insert_erase hp]

private theorem first_floor {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    41000000000000000000 ≤ lowerThreshold (nearProducts b c) := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      41000000000000000000 ≤ lowerThreshold (nearProducts b c) := by decide +kernel
  exact hCheck b hb c hc

private theorem bounded_successor_ranges (rank : Fin 4) : nearSixLimit rank ≤ 223 * 10 ^ 22 := by
  fin_cases rank <;> decide

private theorem next_eligible {m e b c x : ℕ} {P U : Finset ℕ} {rank : Fin 4}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hParents : ∀ d ∈ U, d ∈ nearSixParents b c rank)
    (hx : x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hxMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), x ≤ q)
    (hxLo : nearSixFloor < x) (hxHi : x < nearSixLimit rank) :
    x ∈ nearSixCoreCandidates b c rank ∨ ∃ d ∈ U, (d, x) ∈ nearSixSourcePairs b c rank := by
  have hxPrime := (hP x (Finset.mem_sdiff.mp hx).1).1
  rcases near_six_successor_shape hP E hm4 he4 hb hc hD hU hUFloor hx hxMin
    (hxHi.trans_le (bounded_successor_ranges rank)) with
    ⟨a, j, F, ha, _, _, hF, hCard, hShape⟩ | ⟨a, j, d, ha, _, _, hd, hShape⟩
  · exact Or.inl (near_six_core_cases hb hc hxPrime hxLo hxHi hF hCard ha hShape)
  · exact Or.inr ⟨d, hd, near_six_source_cases hb hc hxPrime hxLo hxHi (hParents d hd) ha hShape⟩

private theorem candidate_of_eligible {b c x : ℕ} {U : Finset ℕ} {rank : Fin 4}
    (hEligible : x ∈ nearSixCoreCandidates b c rank ∨ ∃ d ∈ U, (d, x) ∈ nearSixSourcePairs b c rank) :
    x ∈ nearSixCandidates b c rank := by
  rcases hEligible with hCore | ⟨d, _, hSource⟩
  · exact Finset.mem_union_left _ hCore
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(d, x), hSource, rfl⟩)

private theorem mem_base_tail {P D D' : Finset ℕ} {x : ℕ} (hSub : D ⊆ D') (hx : x ∈ P \ D') :
    x ∈ P \ D := by
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hxP, fun h => hxOut (hSub h)⟩

/-- Five primes after the enlarged core are incompatible with the binary seed. -/
theorem no_near_exact_six_of_balance {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ v ∈ P, v.Prime ∧ v ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ v ∈ P, (v + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ v ∈ P, v)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P) :
    (P \ coreWith2179742219647188991 b).card ≠ 6 := by
  let C := coreWith2179742219647188991 b
  let D := insert c C
  intro hSix
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hCountC : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCore
  have hCountD := Finset.card_sdiff_add_card_eq_card hDP
  have hDCard : D.card = C.card + 1 := Finset.card_insert_of_notMem (near_core_data hb hc).1
  change (P \ C).card = 6 at hSix
  have hFive : (P \ D).card = 5 := by omega
  obtain ⟨p, hp, hpMin, hFour⟩ := take_least (k := 4) hFive
  let Dp := insert p D
  obtain ⟨q, hq, hqMin, hThree⟩ := take_least (k := 3) hFour
  let Dq := insert q Dp
  obtain ⟨r, hr, hrMin, hTwo⟩ := take_least (k := 2) hThree
  let Dr := insert r Dq
  obtain ⟨s, hs, hsMin, hOne⟩ := take_least (k := 1) hTwo
  let Ds := insert s Dr
  obtain ⟨t, hSingle⟩ := Finset.card_eq_one.mp hOne
  have ht : t ∈ P \ Ds := hSingle ▸ Finset.mem_singleton_self t
  have htMin (v : ℕ) (hv : v ∈ P \ Ds) : t ≤ v := by
    rw [hSingle, Finset.mem_singleton] at hv
    exact hv.ge
  have hpq := lt_next hpMin hq
  have hqr := lt_next hqMin hr
  have hrs := lt_next hrMin hs
  have hst := lt_next hsMin ht
  have hTail : P \ D = {p,q,r,s,t} := by
    calc
      P \ D = insert p (P \ Dp) := insert_least_remainder hp
      _ = insert p (insert q (P \ Dq)) := congrArg (insert p) (insert_least_remainder hq)
      _ = insert p (insert q (insert r (P \ Dr))) :=
        congrArg (fun S => insert p (insert q S)) (insert_least_remainder hr)
      _ = insert p (insert q (insert r (insert s (P \ Ds)))) :=
        congrArg (fun S => insert p (insert q (insert r S))) (insert_least_remainder hs)
      _ = {p,q,r,s,t} := by rw [hSingle]
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, _⟩ := Finset.mem_sdiff.mp ht
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset hrP hDqP
  have hDsP : Ds ⊆ P := Finset.insert_subset hsP hDrP
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  have hAbundance := abundance_eq_of_balance hP E
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hrPos := (hP r hrP).1.pos
  have hsPos := (hP s hsP).1.pos
  have htPos := (hP t htP).1.pos
  let R := nearProducts b c
  let Rp := extendProducts R p
  let Rq := extendProducts Rp q
  let Rr := extendProducts Rq r
  let Rs := extendProducts Rr s
  have hB : 0 < R.2 := by
    change 0 < (nearProducts b c).2
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hBp : 0 < Rp.2 := Nat.mul_pos hB hpPos
  have hBq : 0 < Rq.2 := Nat.mul_pos hBp hqPos
  have hBr : 0 < Rr.2 := Nat.mul_pos hBq hrPos
  have hBs : 0 < Rs.2 := Nat.mul_pos hBr hsPos
  have hW := near_weight_eq hb hc hP hDP
  have hWp := extend_weight_eq hpPos hpOut hW
  have hWq := extend_weight_eq hqPos hqOut hWp
  have hWr := extend_weight_eq hrPos hrOut hWq
  have hWs := extend_weight_eq hsPos hsOut hWr
  have hpFloor := (first_floor hb hc).trans_lt (threshold_lt_of_balance hDP hp hpPos hB hW hAbundance)
  have hpHi : p < firstLimit :=
    lt_seeded_cut_of_balance hm he hDP hFive hpMin hpPos (by decide) hB hW hAbundance (first_cut_check hb hc)
  have hFp := near_feasible_of_balance hm he hDP hFive hp hpMin hpPos hB hW hAbundance
  have hP0 := next_eligible (rank := 0) (U := ∅) hP E hm4 he4 hb hc hDP
    (Finset.empty_subset _) (by simp) (by simp) (by simpa only [Finset.union_empty] using hp) (by simpa only [Finset.union_empty] using hpMin) hpFloor hpHi
  have hpCore : p ∈ nearSixCoreCandidates b c 0 := by simpa using hP0
  have hpCandidate : p ∈ nearSixCandidates b c 0 := Finset.mem_union_left _ hpCore
  have hSecondCut : belowSeededCut Rp 4 secondLimit := second_cut_check hb hc hpCore hFp
  have hqHi : q < secondLimit :=
    lt_seeded_cut_of_balance hm he hDpP hFour hqMin hqPos (by decide) hBp hWp hAbundance hSecondCut
  have hFq := near_feasible_of_balance hm he hDpP hFour hq hqMin hqPos hBp hWp hAbundance
  have hDpEq : D ∪ ({p} : Finset ℕ) = Dp := by
    ext x
    simp [Dp]
  have hQP : ({p} : Finset ℕ) ⊆ P \ D := Finset.singleton_subset_iff.mpr hp
  have hQFloor : ∀ d ∈ ({p} : Finset ℕ), 41000000000000000000 ≤ d := by
    simpa using hpFloor.le
  have hQParent : ∀ d ∈ ({p} : Finset ℕ), d ∈ nearSixParents b c 1 := by
    simpa using near_six_parent_mem hb hc (by decide : (0 : Fin 4) < 1) hpCandidate
  have hqEligible := next_eligible (rank := 1) hP E hm4 he4 hb hc hDP hQP hQFloor hQParent
    (hDpEq.symm ▸ hq) (hDpEq.symm ▸ hqMin) (hpFloor.trans hpq) hqHi
  have hqCandidate := candidate_of_eligible hqEligible
  have hThirdCut : belowSeededCut Rq 3 thirdLimit :=
    third_cut_check hb hc hpCore hFp hqEligible hpq hFq
  have hrHi : r < thirdLimit :=
    lt_seeded_cut_of_balance hm he hDqP hThree hrMin hrPos (by decide) hBq hWq hAbundance hThirdCut
  have hFr := near_feasible_of_balance hm he hDqP hThree hr hrMin hrPos hBq hWq hAbundance
  have hDqEq : D ∪ ({p,q} : Finset ℕ) = Dq := by
    ext x
    simp [Dq, Dp, or_left_comm]
  have hqD : q ∈ P \ D := mem_base_tail (Finset.subset_insert p D) hq
  have hRP : ({p,q} : Finset ℕ) ⊆ P \ D :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hqD)
  have hRFloor (d : ℕ) (hd : d ∈ ({p,q} : Finset ℕ)) : 41000000000000000000 ≤ d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hpFloor.le
    · exact (hpFloor.trans hpq).le
  have hRParents (d : ℕ) (hd : d ∈ ({p,q} : Finset ℕ)) : d ∈ nearSixParents b c 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact near_six_parent_mem hb hc (by decide : (0 : Fin 4) < 2) hpCandidate
    · exact near_six_parent_mem hb hc (by decide : (1 : Fin 4) < 2) hqCandidate
  have hrEligible := next_eligible (rank := 2) hP E hm4 he4 hb hc hDP hRP hRFloor hRParents
    (hDqEq.symm ▸ hr) (hDqEq.symm ▸ hrMin) (hpFloor.trans (hpq.trans hqr)) hrHi
  have hrCandidate := candidate_of_eligible hrEligible
  have hFourthCut : belowSeededCut Rr 2 fourthLimit :=
    fourth_cut_check hb hc hpCore hFp hqEligible hpq hFq hrEligible hqr hFr
  have hsHi : s < fourthLimit :=
    lt_seeded_cut_of_balance hm he hDrP hTwo hsMin hsPos (by decide) hBr hWr hAbundance hFourthCut
  have hFs := near_feasible_of_balance hm he hDrP hTwo hs hsMin hsPos hBr hWr hAbundance
  have hDrEq : D ∪ ({p,q,r} : Finset ℕ) = Dr := by
    ext x
    simp [Dr, Dq, Dp, or_left_comm]
  have hrD : r ∈ P \ D := mem_base_tail ((Finset.subset_insert p D).trans (Finset.subset_insert q Dp)) hr
  have hSP : ({p,q,r} : Finset ℕ) ⊆ P \ D :=
    Finset.insert_subset hp (Finset.insert_subset hqD (Finset.singleton_subset_iff.mpr hrD))
  have hSFloor (d : ℕ) (hd : d ∈ ({p,q,r} : Finset ℕ)) : 41000000000000000000 ≤ d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact hpFloor.le
    · exact (hpFloor.trans hpq).le
    · exact (hpFloor.trans (hpq.trans hqr)).le
  have hSParents (d : ℕ) (hd : d ∈ ({p,q,r} : Finset ℕ)) : d ∈ nearSixParents b c 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact near_six_parent_mem hb hc (by decide : (0 : Fin 4) < 3) hpCandidate
    · exact near_six_parent_mem hb hc (by decide : (1 : Fin 4) < 3) hqCandidate
    · exact near_six_parent_mem hb hc (by decide : (2 : Fin 4) < 3) hrCandidate
  have hsEligible := next_eligible (rank := 3) hP E hm4 he4 hb hc hDP hSP hSFloor hSParents
    (hDrEq.symm ▸ hs) (hDrEq.symm ▸ hsMin) (hpFloor.trans (hpq.trans (hqr.trans hrs))) hsHi
  have hFifthCut : belowSeededCut Rs 1 fifthLimit :=
    fifth_cut_check hb hc hpCore hFp hqEligible hpq hFq hrEligible hqr hFr hsEligible hrs hFs
  have htHi : t < fifthLimit :=
    lt_seeded_cut_of_balance hm he hDsP hOne htMin htPos (by decide) hBs hWs hAbundance hFifthCut
  have hCap (x : ℕ) (hx : x ∈ P \ D) : x < 32 * 10 ^ 24 := by
    rw [hTail] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hpHi.trans_le (by decide)
    · exact hqHi.trans_le (by decide)
    · exact hrHi.trans_le (by decide)
    · exact hsHi.trans_le (by decide)
    · exact htHi
  have hProd : (∏ x ∈ P \ D, x) ≤ 10 ^ 116 := by
    have hpNot : p ∉ ({q,r,s,t} : Finset ℕ) := by simp [hpq.ne, (hpq.trans hqr).ne,
      (hpq.trans (hqr.trans hrs)).ne, (hpq.trans (hqr.trans (hrs.trans hst))).ne]
    have hqNot : q ∉ ({r,s,t} : Finset ℕ) := by simp [hqr.ne, (hqr.trans hrs).ne,
      (hqr.trans (hrs.trans hst)).ne]
    have hrNot : r ∉ ({s,t} : Finset ℕ) := by simp [hrs.ne, (hrs.trans hst).ne]
    have hsNot : s ∉ ({t} : Finset ℕ) := by simpa using hst.ne
    rw [hTail, Finset.prod_insert hpNot, Finset.prod_insert hqNot, Finset.prod_insert hrNot,
      Finset.prod_insert hsNot, Finset.prod_singleton]
    exact (Nat.mul_le_mul hpHi.le (Nat.mul_le_mul hqHi.le (Nat.mul_le_mul hrHi.le
      (Nat.mul_le_mul hsHi.le htHi.le)))).trans (by decide +kernel)
  exact no_five_near_tail_of_binary_cut hb hc hP E hm4 he4 hCore hcP hFive hCap hProd

/-- The close-prime profiles require at least eight exterior simple primes. -/
theorem near_eight_exterior_primes {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    8 ≤ (P \ coreWith2179742219647188991 b).card ∧ 414 ≤ padicValNat 2 n := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨hSix, hm⟩ := near_six_exterior_primes h hS hm4 he4 hb hCore hc hcD
  have hNo := no_near_exact_six_of_balance hP E hm4 he4 hb hCoreP hc hcP
  have hOdd := card_odd_of_balance hP E hm4 he4
  have hSize : (coreWith2179742219647188991 b).card = 45 :=
    (by decide +kernel : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45) b hb
  have hSum := Finset.card_sdiff_add_card_eq_card hCoreP
  exact ⟨by omega, hm⟩

/-- Either 45-prime core requires at least eight exterior simple primes. -/
theorem eight_exterior_primes_of_core45 {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    8 ≤ (P \ coreWith2179742219647188991 b).card ∧ 394 ≤ padicValNat 2 n := by
  by_cases hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n
  · obtain ⟨hCount, hm⟩ := fourteen_exterior_primes h hS hm4 he4 hb hCore hAbsent
    exact ⟨(by decide : 8 ≤ 14).trans hCount, hm⟩
  · push Not at hAbsent
    obtain ⟨c, hc, hcD⟩ := hAbsent
    obtain ⟨hCount, hm⟩ := near_eight_exterior_primes h hS hm4 he4 hb hCore hc hcD
    exact ⟨hCount, (by decide : 394 ≤ 414).trans hm⟩

end OMA.Erdos1052Z11ExcludeNearExactSix
