import Erdos1052Z11ExactEightSeventh
import Erdos1052Z11EightSeedCandidates
import Erdos1052Z11SeventhBinarySeedSieve
import Erdos1052Z11ExactEightSeedSieve
import Erdos1052Z11SeedGcdCancellation
import Erdos1052Z11BinarySeedDvd
import Erdos1052Z11FifthSourceShape
import Erdos1052Z11SixthCoreSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeExactEightExterior

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open OMA.Erdos1052Z11BinarySeedDvd (binary_seed_dvd_simple_product)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixthCoreMultiplier (shape_in_sixth_multipliers)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates sixth_core_cases)
open OMA.Erdos1052Z11FifthSourceShape (bounded_source_shape)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11ExactEightSeventh (exact_eight_seventh_cases)
open OMA.Erdos1052Z11ExcludeExactSixExterior (eight_exterior_primes)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open OMA.Erdos1052Z11EightSeedCandidates
  (eightEarlierCandidates eightSeedAllowed eightSeedProduct six_prefix_mem_eight_earlier eight_earlier_floor)
open OMA.Erdos1052Z11SeventhBinarySeedSieve
  (core_candidate_not_dvd_binary_seed supplying_candidate_not_dvd_binary_seed)
open OMA.Erdos1052Z11ExactEightSeedSieve (eightSeedRemainder eight_seed_remainder_composite)
open OMA.Erdos1052Z11SeedGcdCancellation (prime_div_gcd_of_dvd_mul)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

private theorem binary_seed_prime_mod_four {m v : ℕ} (hm4 : m % 4 = 2)
    (hv : v.Prime) (hv2 : v ≠ 2) (hSeed : v ∣ 2 ^ m + 1) : v % 4 = 1 := by
  have hOdd := Nat.odd_iff.mp (hv.odd_of_ne_two hv2)
  have hNotThree : v % 4 ≠ 3 := fun hThree =>
    no_even_seed_of_mod_four hv hThree (by omega) hSeed
  omega

private theorem exponent_one_of_succ_mod_four {v a d : ℕ}
    (hv4 : v % 4 = 1) (ha : 1 ≤ a) (hEq : v + 1 = 2 ^ a * d) : a = 1 := by
  by_contra hNe
  have ha2 : 2 ≤ a := by omega
  have hFourPow : 4 ∣ (2 : ℕ) ^ a := Nat.pow_dvd_pow 2 ha2
  have hFour : 4 ∣ v + 1 := by
    rw [hEq]
    exact hFourPow.trans (Nat.dvd_mul_right _ _)
  have hRem := Nat.mod_eq_zero_of_dvd hFour
  omega

private theorem prime_factor_of_seventh_successor {m e v w : ℕ} {P D : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hTail : P \ D = {v, w}) (hvw : v < w) (hv : v ∈ P) :
    ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 → d ∈ D := by
  intro d hd hd2 hd11 hdDiv
  have hdP := (facts hP (supported_eleven (e := e)) E).1 d hd hd2
    (by simpa using hd11) v hv hdDiv
  by_contra hdOut
  have hdTail : d ∈ P \ D := Finset.mem_sdiff.mpr ⟨hdP, hdOut⟩
  rw [hTail] at hdTail
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdTail
  have hLe := two_mul_le hd hd2 (hP v hv).1 (hP v hv).2 hdDiv
  have hdPos := hd.two_le
  omega

private theorem binary_seed_dvd_after_erase_seventh {m e v w : ℕ} {P D : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hD : D ⊆ P) (hTail : P \ D = {v, w})
    (hvw : v < w) (hvNotSeed : ¬ v ∣ 2 ^ m + 1) :
    2 ^ m + 1 ∣ (∏ x ∈ D, x) * w := by
  have hv : v ∈ P \ D := hTail ▸ Finset.mem_insert_self v {w}
  have hw : w ∈ P \ D := hTail ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨_, hwOut⟩ := Finset.mem_sdiff.mp hw
  have hwOut' : w ∉ insert v D := fun h =>
    (Finset.mem_insert.mp h).elim hvw.ne.symm hwOut
  have hUnion : P = insert w (insert v D) := by
    rw [← Finset.sdiff_union_of_subset hD, hTail]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc, or_left_comm]
  have hSeed := binary_seed_dvd_simple_product E hm4
  rw [hUnion, Finset.prod_insert hwOut', Finset.prod_insert hvOut] at hSeed
  have hSeed' : 2 ^ m + 1 ∣ v * ((∏ x ∈ D, x) * w) := by
    convert hSeed using 1
    ac_rfl
  exact (((hP v hvP).1.coprime_iff_not_dvd.mpr hvNotSeed).symm).dvd_of_dvd_mul_left hSeed'

private theorem seventh_binary_candidate_of_balance {m e b v : ℕ} {P U : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hUP : U ⊆ P)
    (hUFloors : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hv : v ∈ P) (hvOut : v ∉ coreWith2179742219647188991 b ∪ U)
    (hvSupport : ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 →
      d ∈ coreWith2179742219647188991 b ∪ U)
    (hvLo : sixthCoreFloor b < v) (hvHi : v < 50000000000000000000000000)
    (hvSeed : v ∣ 2 ^ m + 1) :
    v % 4 = 1 ∧ (v ∈ sixthCoreCandidates b ∨
      ∃ d ∈ U, ∃ j : ℕ, j ≤ 5 ∧ v + 1 = 2 * 11 ^ j * d) := by
  have hv4 := binary_seed_prime_mod_four hm4 (hP v hv).1 (hP v hv).2 hvSeed
  refine ⟨hv4, ?_⟩
  by_cases hSup : ∃ d ∈ U, d ∣ v + 1
  · right
    obtain ⟨d, hd, hdDiv⟩ := hSup
    obtain ⟨a, j, ha, _, hj, hEq⟩ := bounded_source_shape (aMax := 19) (jMax := 5) hP E hm4 he4 hb
      hCore hUP hUFloors hv hvOut hvSupport hvHi hd hdDiv (by decide) (by decide) (by decide)
    have haOne := exponent_one_of_succ_mod_four hv4 ha (by simpa only [mul_assoc] using hEq)
    exact ⟨d, hd, j, hj, by simpa only [haOne, pow_one] using hEq⟩
  · left
    have hvCoreOut : v ∉ coreWith2179742219647188991 b := fun h =>
      hvOut (Finset.mem_union_left _ h)
    have hs d hp h2 h11 hDiv := (Finset.mem_union.mp (hvSupport d hp h2 h11 hDiv)).resolve_right
      (fun h => hSup ⟨d, h, hDiv⟩)
    have hvHi' := hvHi.trans (by decide : 50000000000000000000000000 < 100000000000000000000000000)
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_sixth_multipliers hP E hm4 he4 hb hCore hv hvCoreOut hs hvHi'
    exact sixth_core_cases hb hd ha hEq hvLo hvHi' (hP v hv).1

/-- Eight exterior primes would leave a composite binary remainder that has
to divide the last prime. -/
theorem no_exact_eight_exterior {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    (P \ C).card ≠ 8 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  let m := padicValNat 2 n
  change (P \ C).card ≠ 8
  intro hEight
  obtain ⟨hmLo, hmHi, p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, w, hTail, hPair, hrList,
    hsList, htShort, huShort, _, htFloor, _, _, hrs, _, htu, huv, hvw, _, hvHi, _, _, _, _, _⟩ :=
    exact_eight_seventh_cases h hS hm4 he4 hb hCore hAbsent hEight
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  let U := ({p, q, r, s, t, u} : Finset ℕ)
  let D := insert u (insert t (insert s (insert r (insert q (insert p C)))))
  change P \ D = {v, w} at hTail
  have hUnion : C ∪ U = D := by
    ext x
    simp only [D, U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    simp only [or_assoc, or_left_comm, or_comm]
  have hDP : D ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hu).1
    (Finset.insert_subset (Finset.mem_sdiff.mp ht).1
      (Finset.insert_subset (Finset.mem_sdiff.mp hs).1
        (Finset.insert_subset (Finset.mem_sdiff.mp hr).1
          (Finset.insert_subset (Finset.mem_sdiff.mp hq).1
            (Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hCoreP)))))
  have hUP : U ⊆ P := fun _ hx => hDP (hUnion ▸ Finset.mem_union_right C hx)
  have hUAllowed : U ⊆ eightEarlierCandidates b :=
    six_prefix_mem_eight_earlier hb hPair hrList hsList htShort huShort hrs
  have hUFloors (d : ℕ) (hd : d ∈ U) : 58922351164924629223 ≤ d :=
    eight_earlier_floor hb (hUAllowed hd)
  have hv : v ∈ P \ D := hTail ▸ Finset.mem_insert_self v {w}
  have hw : w ∈ P \ D := hTail ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  have hwP := (Finset.mem_sdiff.mp hw).1
  have hvOut' : v ∉ C ∪ U := by rwa [hUnion]
  have hvSupport : ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 → d ∈ C ∪ U := by
    rw [hUnion]
    exact prime_factor_of_seventh_successor hP E hTail hvw hvP
  have hvLo := htFloor.trans_lt (htu.trans huv)
  have hvNoSeed : ¬ v ∣ 2 ^ m + 1 := by
    intro hvSeed
    obtain ⟨hv4, hCases⟩ := seventh_binary_candidate_of_balance hP E hm4 he4 hb hCoreP hUP hUFloors
      hvP hvOut' hvSupport hvLo hvHi hvSeed
    rcases hCases with hvCore | ⟨d, hd, j, hj, hEq⟩
    · exact core_candidate_not_dvd_binary_seed hb hmLo hmHi hm4 hvHi hv4 hvCore hvSeed
    · exact supplying_candidate_not_dvd_binary_seed hb hmLo hmHi hm4 hvHi (hUAllowed hd) hj hEq hvSeed
  have hSeed : 2 ^ m + 1 ∣ (∏ x ∈ D, x) * w :=
    binary_seed_dvd_after_erase_seventh hP E hm4 hDP hTail hvw hvNoSeed
  have hAllowed : D ⊆ eightSeedAllowed b := by
    rw [← hUnion]
    exact Finset.union_subset_union (fun _ hx => hx) hUAllowed
  have hProduct : (∏ x ∈ D, x) ∣ eightSeedProduct b :=
    Finset.prod_dvd_prod_of_subset _ _ id hAllowed
  have hResidual := eight_seed_remainder_composite hb hmLo hmHi hm4
  have hPrime : (eightSeedRemainder b m).Prime :=
    prime_div_gcd_of_dvd_mul (by positivity) (hSeed.trans (mul_dvd_mul hProduct (dvd_refl w)))
      (hP w hwP).1 hResidual.1
  exact hResidual.2 hPrime

/-- Each of the two far 45-prime profiles requires at least ten exterior primes. -/
theorem ten_exterior_primes {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    10 ≤ (P \ C).card := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hCcard : C.card = 45 := hCoreCard b hb
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hSum : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCoreP
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  have hLo : 8 ≤ (P \ C).card := (eight_exterior_primes h hS hm4 he4 hb hCore hAbsent).1
  have hNo : (P \ C).card ≠ 8 := no_exact_eight_exterior h hS hm4 he4 hb hCore hAbsent
  change 10 ≤ (P \ C).card
  omega

end OMA.Erdos1052Z11ExcludeExactEightExterior
