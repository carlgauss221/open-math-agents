import Erdos1052Z11SaturatedBinaryRequiresLargeEleven

namespace OMA.Erdos1052Z11SaturatedElevenSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11BinaryHalfFactorCountAtFourteen (core45_binary_half_large_exterior_factors)
open OMA.Erdos1052Z11LargeNonseedAtFourteen (core45_large_nonseed_at_fourteen)
open private saturated_exterior_cover from Erdos1052Z11SaturatedBinaryRequiresLargeEleven
open private half_seed_spec from Erdos1052Z11TwelveElevenBound

/-- In a saturated profile, the eleven-seed quotient is supported on the small prefix
and one exterior prime outside that prefix. -/
theorem core45_saturated_eleven_support {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 14 → U ⊆ T → U.card + (m / 2).primeFactorsList.length + 2 = 14 →
    (∀ p ∈ U, p < 10 ^ 39) →
    ∃ q ∈ T, q ∉ U ∧ q ∣ Y ∧ Y ∣ ∏ p ∈ insert q U, p := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 14 → U ⊆ T → U.card + (m / 2).primeFactorsList.length + 2 = 14 →
    (∀ p ∈ U, p < 10 ^ 39) → _
  intro hCount hU hSize hSmall
  obtain ⟨V, hV, hVCard, hVFact⟩ :=
    core45_binary_half_large_exterior_factors h hS hm4 he4 hb hCore hCount
  obtain ⟨_, _, q, hq, r, hr, _, _, hrq, _, hqY, _, hqLarge, hrNoB, hrNoF, _, hrLarge, _, _⟩ :=
    core45_large_nonseed_at_fourteen h hS hm4 he4 hb hCore he382 hCount
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)).1
  obtain ⟨hSeedDvd, hSeedCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X.Coprime Y at hSeedCoprime
  have hXFull : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYFull : Y ∣ 1 + 11 ^ e := by
    apply Nat.div_dvd_of_dvd
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hCoprimeV (p : ℕ) (hp : p ∈ V) : p.Coprime Y :=
    hSeedCoprime.coprime_dvd_left (hVFact p hp).1
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV =>
    (hSmall p hpU).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 39 ≤ 107)).trans
        (hVFact p hpV).2.le)
  have hqU : q ∉ U := fun hqU => (hSmall q hqU).not_ge hqLarge.le
  have hqV : q ∉ V := fun hqV =>
    ((hPrime q hq).coprime_iff_not_dvd.mp (hCoprimeV q hqV)) hqY
  have hrU : r ∉ U := fun hrU => (hSmall r hrU).not_ge
    ((Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 39 ≤ 208)).trans hrLarge.le)
  have hrV : r ∉ V := fun hrV => hrNoB ((hVFact r hrV).1.trans hXFull)
  have hPackedSize : U.card + V.card + 2 = 14 := by rwa [hVCard]
  have hCover := saturated_exterior_cover hCount hPackedSize hU hV hUV hq hr hrq hqU hqV hrU hrV
  have hComplement : Y.Coprime (∏ p ∈ T \ insert q U, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpT, hpOut⟩ := Finset.mem_sdiff.mp hp
    have hpCover : p ∈ insert r (insert q (U ∪ V)) := hCover ▸ hpT
    rcases Finset.mem_insert.mp hpCover with hpR | hpRest
    · subst p
      exact ((hPrime r hr).coprime_iff_not_dvd.mpr (fun h => hrNoF (h.trans hYFull))).symm
    rcases Finset.mem_insert.mp hpRest with hpQ | hpRest
    · exact (hpOut (Finset.mem_insert.mpr (Or.inl hpQ))).elim
    rcases Finset.mem_union.mp hpRest with hpU | hpV
    · exact (hpOut (Finset.mem_insert_of_mem hpU)).elim
    · exact (hCoprimeV p hpV).symm
  have hSubset : insert q U ⊆ T := Finset.insert_subset hq hU
  refine ⟨q, hq, hqU, hqY, hComplement.dvd_of_dvd_mul_left ?_⟩
  rw [Finset.prod_sdiff hSubset]
  exact (dvd_mul_left Y X).trans hSeedDvd

end OMA.Erdos1052Z11SaturatedElevenSupport
