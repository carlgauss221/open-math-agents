import Erdos1052Z11NearSixSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearMinimumSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private free from Erdos1052Z11Core45FarSieveData
open private close_free_data from Erdos1052Z11NearFourSuccessorShapes
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

/-- The core factor supplied by the new close prime. -/
def excludedFactor (c : ℕ) : ℕ :=
  if c = 25364273089539473407 then 2147483647 else 3429742051

/-- Factors still available to successors outside the enlarged core. -/
def availableFactors (b c : ℕ) : Finset ℕ := (insert c (free b)).erase (excludedFactor c)

theorem available_factors_subset_insert (b c : ℕ) : availableFactors b c ⊆ insert c (free b) :=
  Finset.erase_subset _ _

theorem excluded_factor_dvd_close_successor {c : ℕ} (hc : c ∈ closePrimes) : excludedFactor c ∣ c + 1 :=
  (by decide +kernel : ∀ d ∈ closePrimes, excludedFactor d ∣ d + 1) c hc

/-- The enlarged core leaves fifteen factors available for its exterior successors. -/
theorem available_factors_data {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    let D := insert c (coreWith2179742219647188991 b)
    let S := availableFactors b c
    S.card = 15 ∧ S ⊆ D ∧ 11 ∉ S ∧
      (∀ q ∈ D, q = 5 ∨ q = 61 ∨ q ∈ S ∨ ∃ r ∈ D, q ∣ r + 1) ∧
      ∀ q ∈ S, 907039141 ≤ q := by
  obtain ⟨hSub, hNoEleven, hCover, hFloor⟩ := close_free_data hb hc
  have hCard : (availableFactors b c).card = 15 :=
    (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes, (availableFactors b c).card = 15) b hb c hc
  have hRemain := available_factors_subset_insert b c
  refine ⟨hCard, hRemain.trans hSub, fun h => hNoEleven (hRemain h), ?_, fun q h => hFloor q (hRemain h)⟩
  intro q hq
  rcases hCover q hq with hFive | hSixtyOne | hFree | hSupplier
  · exact Or.inl hFive
  · exact Or.inr (Or.inl hSixtyOne)
  · by_cases hExcluded : q = excludedFactor c
    · exact Or.inr (Or.inr (Or.inr ⟨c, Finset.mem_insert_self _ _,
        hExcluded.symm ▸ excluded_factor_dvd_close_successor hc⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hExcluded, hFree⟩)))
  · exact Or.inr (Or.inr (Or.inr hSupplier))

/-- A supported exterior successor with an odd factor away from 11 uses an available factor. -/
theorem available_factor_of_supported_successor {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ p + 1 →
      r ∈ insert c (coreWith2179742219647188991 b))
    (hSome : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1) :
    ∃ r ∈ availableFactors b c, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1 := by
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨r, hrPrime, hrTwo, hrEleven, hrDvd⟩ := hSome
  obtain ⟨_, _, _, hCover, _⟩ := available_factors_data hb hc
  obtain ⟨_, _, hUnique, hFive, _, _, _, hSixtyOne⟩ := facts hP (supported_eleven (e := e)) E
  have hrAvailable : r ∈ availableFactors b c := by
    rcases hCover r (hFactors r hrPrime hrTwo hrEleven hrDvd) with rfl | rfl | hr | ⟨s, hs, hsDvd⟩
    · exact (hFive 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hpP hrDvd).elim
    · exact (hSixtyOne 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hpP hrDvd).elim
    · exact hr
    · exact (hpOut ((hUnique r hrPrime hrTwo (by simpa using hrEleven) p hpP s (hD hs) hrDvd hsDvd) ▸ hs)).elim
  exact ⟨r, hrAvailable, hrPrime, hrTwo, hrEleven, hrDvd⟩

/-- A bounded supported successor has at most two available core factors. -/
theorem near_supported_successor_shape {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ p + 1 →
      r ∈ insert c (coreWith2179742219647188991 b))
    (hpHi : p < 41 * 10 ^ 20) :
    ∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 71 ∧ j ≤ 20 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 2 ∧ p + 1 = 2 ^ a * 11 ^ j * ∏ r ∈ F, r := by
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨_, hFree, hNoEleven, hCover, hFloor⟩ := available_factors_data hb hc
  obtain ⟨a, j, ha, F, hF, hEq⟩ := successor_shape_for_core hP E hm4 he4 hD hFree hNoEleven hCover hpP hpOut hFactors
  let d := ∏ r ∈ F, r
  have hPos : 0 < d := Finset.prod_pos fun r hr => (hP r (hD (hFree (hF hr)))).1.pos
  have hBound : 2 ^ a * 11 ^ j * d ≤ 41 * 10 ^ 20 := hEq ▸ Nat.succ_le_of_lt hpHi
  have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hTwice : 2 * d ≤ 41 * 10 ^ 20 :=
    (Nat.mul_le_mul_right d (hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (11 : ℕ) ^ j)))).trans hBound
  have hCard : F.card ≤ 2 := by
    by_contra! hLarge
    have hdFloor : (907039141 : ℕ) ^ F.card ≤ d := by
      rw [← Finset.prod_const (s := F)]
      exact Finset.prod_le_prod' fun r hr => hFloor r (hF hr)
    have hPow : (907039141 : ℕ) ^ 3 ≤ 907039141 ^ F.card := Nat.pow_le_pow_right (by decide) hLarge
    exact (not_le_of_gt (by decide +kernel : 41 * 10 ^ 20 < 2 * (907039141 : ℕ) ^ 3))
      ((Nat.mul_le_mul_left 2 (hPow.trans hdFloor)).trans hTwice)
  obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 71) (jMax := 20) ha hPos hBound
    (by decide +kernel) (by decide +kernel)
  exact ⟨a, j, F, ha, haMax, hjMax, hF, hCard, hEq⟩

/-- The least prime outside the enlarged core has a bounded successor shape. -/
theorem near_minimum_successor_shape {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hpMin : ∀ r ∈ P \ insert c (coreWith2179742219647188991 b), p ≤ r)
    (hpHi : p < 41 * 10 ^ 20) :
    ∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 71 ∧ j ≤ 20 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 2 ∧ p + 1 = 2 ^ a * 11 ^ j * ∏ r ∈ F, r := by
  obtain ⟨hpP, _⟩ := Finset.mem_sdiff.mp hp
  have hpTwo := (hP p hpP).1.two_le
  have hFactors := factors_in_core_of_lt_twice_floor hP E
    (fun r hrP hrOut => hpMin r (Finset.mem_sdiff.mpr ⟨hrP, hrOut⟩)) hpP (show p + 1 < 2 * p by omega)
  exact near_supported_successor_shape hP E hm4 he4 hb hc hD hp hFactors hpHi

end OMA.Erdos1052Z11NearMinimumSupport
