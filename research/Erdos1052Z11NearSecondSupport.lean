import Erdos1052Z11NearMinimumSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSecondSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data excludedFactor excluded_factor_dvd_close_successor)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private extend_free_data next_prime_floor from Erdos1052Z11NearFourSuccessorShapes
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- The first exterior prime adds one factor to the available set. -/
theorem second_available_factors_card {b c p : ℕ} {P : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b)) :
    (insert p (availableFactors b c)).card = 16 := by
  obtain ⟨hCard, hSub, _, _, _⟩ := available_factors_data hb hc
  have hpOut : p ∉ availableFactors b c := fun h => (Finset.mem_sdiff.mp hp).2 (hSub h)
  rw [Finset.card_insert_of_notMem hpOut, hCard]

/-- Add the first exterior prime to the core and its set of available factors. -/
theorem second_available_factors_data {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b)) :
    let Dp := insert p (insert c (coreWith2179742219647188991 b))
    let S := insert p (availableFactors b c)
    S.card = 16 ∧ S ⊆ Dp ∧ 11 ∉ S ∧
      (∀ q ∈ Dp, q = 5 ∨ q = 61 ∨ q ∈ S ∨ ∃ r ∈ Dp, q ∣ r + 1) ∧
      ∀ q ∈ S, 907039141 ≤ q := by
  obtain ⟨_, hSub, hNoEleven, hCover, hFloor⟩ := available_factors_data hb hc
  have hpFloor := next_prime_floor hP E hb hc hD hp
  exact ⟨second_available_factors_card hb hc hp, extend_free_data hSub hNoEleven hCover hFloor hpFloor⟩

/-- The supported successor uses a squarefree product of available factors. -/
theorem second_supported_successor_shape {m e b c p x : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hx : x ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 →
      r ∈ insert p (insert c (coreWith2179742219647188991 b))) :
    ∃ a j : ℕ, 0 < a ∧ ∃ F ⊆ insert p (availableFactors b c),
      x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  obtain ⟨_, hSub, hNoEleven, hCover, _⟩ := second_available_factors_data hP E hb hc hD hp
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  exact successor_shape_for_core hP E hm4 he4 (Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hD)
    hSub hNoEleven hCover hxP hxOut hFactors

/-- A non-pure supported successor uses one of the sixteen available factors. -/
theorem second_available_factor_of_supported_successor {m e b c p x : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hx : x ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 →
      r ∈ insert p (insert c (coreWith2179742219647188991 b)))
    (hSome : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1) :
    ∃ r ∈ insert p (availableFactors b c), r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 := by
  obtain ⟨a, j, _, F, hF, hEq⟩ := second_supported_successor_shape hP E hm4 he4 hb hc hD hp hx hFactors
  obtain ⟨r, hrPrime, hrTwo, hrEleven, hrDvd⟩ := hSome
  have hProd : r ∣ ∏ d ∈ F, d := by
    have hDiv := hrDvd
    rw [hEq] at hDiv
    rcases hrPrime.dvd_mul.mp hDiv with hPowers | hProd
    · rcases hrPrime.dvd_mul.mp hPowers with hTwo | hEleven
      · exact (hrTwo (Nat.prime_eq_prime_of_dvd_pow hrPrime Nat.prime_two hTwo)).elim
      · exact (hrEleven (Nat.prime_eq_prime_of_dvd_pow hrPrime (by decide : Nat.Prime 11) hEleven)).elim
    · exact hProd
  obtain ⟨d, hd, hDiv⟩ := (hrPrime.prime.dvd_finsetProd_iff (fun d : ℕ => d)).mp hProd
  have hSub := Finset.insert_subset_insert p (available_factors_data hb hc).2.1
  have hDP := Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hD
  have hdPrime := (hP d (hDP (hSub (hF hd)))).1
  have hEqRD := (Nat.prime_dvd_prime_iff_eq hrPrime hdPrime).mp hDiv
  exact ⟨r, hEqRD.symm ▸ hF hd, hrPrime, hrTwo, hrEleven, hrDvd⟩

/-- The factor supplied by the close prime cannot divide a later successor. -/
theorem excluded_factor_not_dvd_second_successor {m e b c p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b))) :
    ¬ excludedFactor c ∣ q + 1 := by
  intro hDiv
  have hData : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      excludedFactor c ∈ coreWith2179742219647188991 b ∧ excludedFactor c ≠ 11 := by decide +kernel
  obtain ⟨hUsed, hNotEleven⟩ := hData b hb c hc
  obtain ⟨hUsedPrime, hNotTwo⟩ := hP (excludedFactor c) (hD (Finset.mem_insert_of_mem hUsed))
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hcD := Finset.mem_insert_self c (coreWith2179742219647188991 b)
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  have hEq := hUnique (excludedFactor c) hUsedPrime hNotTwo (by simpa using hNotEleven)
    q hqP c (hD hcD) hDiv (excluded_factor_dvd_close_successor hc)
  exact hqOut (hEq.symm ▸ Finset.mem_insert_of_mem hcD)

/-- A factor already supplied by the first exterior prime cannot be supplied again. -/
theorem used_available_factors_not_dvd_second_successor {m e b c p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b))) :
    ∀ d ∈ availableFactors b c, d ∣ p + 1 → ¬ d ∣ q + 1 := by
  intro d hd hDivP hDivQ
  obtain ⟨_, hSub, hNoEleven, _, _⟩ := available_factors_data hb hc
  obtain ⟨hdPrime, hdTwo⟩ := hP d (hD (hSub hd))
  have hdEleven : d ≠ 11 := fun heq => hNoEleven (heq ▸ hd)
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  have hEq := hUnique d hdPrime hdTwo (by simpa using hdEleven) q hqP p (Finset.mem_sdiff.mp hp).1 hDivQ hDivP
  exact hqOut (hEq.symm ▸ Finset.mem_insert_self _ _)

end OMA.Erdos1052Z11NearSecondSupport
