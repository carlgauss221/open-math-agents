import Erdos1052Z11ElevenSeedQuotientChain
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Erdos1052Z11BinaryHalfFactorCountAtFourteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ElevenBlocksAtFourteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain)
open private card_of_small_and_binary_with_two_more from Erdos1052Z11BinaryHalfFactorCountAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

/-- Separate large eleven-seed blocks outside the prefix, and identify
a binary-seed divisor and a nonseed prime outside all those places. -/
theorem core45_separate_eleven_blocks {n b : ℕ} {U : Finset ℕ} {A : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → U ⊆ T → (∀ p ∈ U, p < 10 ^ 39) →
    (∏ p ∈ U, p) ≤ 10 ^ 265 →
    A.prod = (1 + 11 ^ n.factorization 11) / 122 → (∀ a ∈ A, 10 ^ 265 < a) →
    ∃ V ⊆ T \ U, V.card = A.length ∧ (∀ q ∈ V, q ∣ (1 + 11 ^ n.factorization 11) / 122) ∧
      ∃ p ∈ T, ∃ r ∈ T, p ∉ U ∪ V ∧ r ∉ insert p (U ∪ V) ∧
        p ∣ (2 ^ padicValNat 2 n + 1) / 5 ∧
        ¬ r ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ r ∣ 1 + 11 ^ n.factorization 11 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 14 → U ⊆ T → _ → _ → A.prod = Y → _
  intro hCount hU hSmall hUProd hAProd hALarge
  obtain ⟨hProduct, hSeedCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X.Coprime Y at hSeedCoprime
  change X * Y ∣ ∏ p ∈ T, p at hProduct
  have hYDvd : Y ∣ ∏ p ∈ T, p := (dvd_mul_left _ _).trans hProduct
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  obtain ⟨V, hV, hVCard, hVDvd⟩ := separate_list_factors_outside_prefix hU hPrime
    (hAProd ▸ hYDvd) (fun a ha => hUProd.trans_lt (hALarge a ha))
  obtain ⟨p, hp, _, _, r, hr, _, hrp, _, hpX, _, hpBig, _, hrNoX, hrNoY, _, hrBig, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  have hYSeed : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hpU : p ∉ U := fun h => (hSmall p h).not_ge
    ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 52).trans hpBig.le)
  have hrU : r ∉ U := fun h => (hSmall r h).not_ge
    ((by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 208).trans hrBig.le)
  have hpV : p ∉ V := fun h =>
    ((hPrime p hp).coprime_iff_not_dvd.mp (hSeedCoprime.coprime_dvd_left hpX)) (hAProd ▸ hVDvd p h)
  have hrV : r ∉ V := fun h => hrNoY ((hAProd ▸ hVDvd r h).trans hYSeed)
  have hVY (q : ℕ) (hq : q ∈ V) : q ∣ Y := by
    rw [← hAProd]
    exact hVDvd q hq
  exact ⟨V, hV, hVCard, hVY, p, hp, r, hr,
    by simp [hpU, hpV], by simp [hrp, hrU, hrV], hpX, hrNoX, hrNoY⟩

/-- There are at most two large eleven-seed blocks after ten small exteriors,
a binary seed divisor and a nonseed prime. -/
theorem core45_eleven_blocks_at_most_two {n b : ℕ} {U : Finset ℕ} {A : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → U ⊆ T → U.card = 10 → (∀ p ∈ U, p < 10 ^ 39) →
    (∏ p ∈ U, p) ≤ 10 ^ 265 →
    A.prod = (1 + 11 ^ n.factorization 11) / 122 → (∀ a ∈ A, 10 ^ 265 < a) →
    A.length ≤ 2 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  change T.card ≤ 14 → U ⊆ T → _
  intro hCount hU hUCard hSmall hUProd hAProd hALarge
  obtain ⟨V, hV, hVCard, _, p, hp, r, hr, hpNo, hrNo, _, _, _⟩ :=
    core45_separate_eleven_blocks h hS hm4 he4 hb hCore he382
      hCount hU hSmall hUProd hAProd hALarge
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun _ hpU hpV =>
    (Finset.mem_sdiff.mp (hV hpV)).2 hpU
  have hSize := card_of_small_and_binary_with_two_more hCount hU (hV.trans Finset.sdiff_subset)
    hUV hp hr
    (fun hEq => hrNo (Finset.mem_insert.mpr (Or.inl hEq)))
    (fun hpU => hpNo (Finset.mem_union_left V hpU))
    (fun hpV => hpNo (Finset.mem_union_right U hpV))
    (fun hrU => hrNo (Finset.mem_insert_of_mem (Finset.mem_union_left V hrU)))
    (fun hrV => hrNo (Finset.mem_insert_of_mem (Finset.mem_union_right U hrV)))
  omega

/-- The eleven half-exponent has at most two prime factors with multiplicity
when the short prefix and two mandatory other exteriors occupy twelve places. -/
theorem core45_eleven_half_factor_count_of_ten_small_exteriors {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11)
    (hLower : ∀ p : ℕ, p.Prime → p ∣ n.factorization 11 / 2 → 191 ≤ p) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 14 → U ⊆ T → U.card = 10 → (∀ p ∈ U, p < 10 ^ 39) →
    (∏ p ∈ U, p) ≤ 10 ^ 265 → (n.factorization 11 / 2).primeFactorsList.length ≤ 2 := by
  let e := n.factorization 11
  let E := (e / 2).primeFactorsList
  dsimp only
  intro hCount hU hCard hSmall hProd
  have hIndex (p : ℕ) (hp : p ∈ E) : Odd p ∧ 191 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hBig := hLower p hPrime (Nat.dvd_of_mem_primeFactorsList hp)
    exact ⟨hPrime.odd_of_ne_two (by omega), hBig⟩
  obtain ⟨A, hLength, hLarge, hFactor⟩ := eleven_seed_quotient_chain hIndex
  have heNonzero : e / 2 ≠ 0 := by omega
  have hEProd : E.prod = e / 2 := Nat.prod_primeFactorsList heNonzero
  rw [hEProd, show 2 * (e / 2) = e by omega] at hFactor
  have hY : A.prod = (1 + 11 ^ e) / 122 := by
    rw [hFactor]
    exact (Nat.mul_div_cancel_left A.prod (by decide)).symm
  change E.length ≤ 2
  rw [← hLength]
  exact core45_eleven_blocks_at_most_two h hS hm4 he4 hb hCore he382
    hCount hU hCard hSmall hProd hY hLarge

end OMA.Erdos1052Z11ElevenBlocksAtFourteen
