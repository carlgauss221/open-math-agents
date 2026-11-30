import Erdos1052Z11NearSecondSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearThirdSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data excludedFactor)
open OMA.Erdos1052Z11NearSecondSupport
  (second_available_factors_card second_available_factors_data second_available_factor_of_supported_successor
    excluded_factor_not_dvd_second_successor)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private extend_free_data next_prime_floor from Erdos1052Z11NearFourSuccessorShapes
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- Inserting the second exterior prime gives seventeen available factors. -/
theorem third_available_factors_card {b c p q : ℕ} {P : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b))) :
    (insert q (insert p (availableFactors b c))).card = 17 := by
  have hSub := Finset.insert_subset_insert p (available_factors_data hb hc).2.1
  have hqOut : q ∉ insert p (availableFactors b c) := fun h => (Finset.mem_sdiff.mp hq).2 (hSub h)
  rw [Finset.card_insert_of_notMem hqOut, second_available_factors_card hb hc hp]

/-- Extend the available set and support conditions by the second exterior prime. -/
theorem third_available_factors_data {m e b c p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b))) :
    let Dq := insert q (insert p (insert c (coreWith2179742219647188991 b)))
    let S := insert q (insert p (availableFactors b c))
    S.card = 17 ∧ S ⊆ Dq ∧ 11 ∉ S ∧
      (∀ d ∈ Dq, d = 5 ∨ d = 61 ∨ d ∈ S ∨ ∃ r ∈ Dq, d ∣ r + 1) ∧
      ∀ d ∈ S, 907039141 ≤ d := by
  obtain ⟨_, hSub, hNoEleven, hCover, hFloor⟩ := second_available_factors_data hP E hb hc hD hp
  have hqD := Finset.sdiff_subset_sdiff_right P (Finset.subset_insert p _) hq
  have hqFloor := next_prime_floor hP E hb hc hD hqD
  exact ⟨third_available_factors_card hb hc hp hq, extend_free_data hSub hNoEleven hCover hFloor hqFloor⟩

/-- A supported successor outside the extended core has a squarefree available cofactor. -/
theorem third_supported_successor_shape {m e b c p q x : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hx : x ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 →
      r ∈ insert q (insert p (insert c (coreWith2179742219647188991 b)))) :
    ∃ a j : ℕ, 0 < a ∧ ∃ F ⊆ insert q (insert p (availableFactors b c)),
      x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d := by
  obtain ⟨_, hSub, hNoEleven, hCover, _⟩ := third_available_factors_data hP E hb hc hD hp hq
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hDP := Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hD
  have hDqP := Finset.insert_subset (Finset.mem_sdiff.mp hq).1 hDP
  exact successor_shape_for_core hP E hm4 he4 hDqP hSub hNoEleven hCover hxP hxOut hFactors

/-- A non-pure supported successor uses an available factor from the extended core. -/
theorem third_available_factor_of_supported_successor {m e b c p q x : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hx : x ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ x + 1 →
      r ∈ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hSome : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1) :
    ∃ r ∈ insert q (insert p (availableFactors b c)), r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 := by
  by_cases hqDvd : q ∣ x + 1
  · obtain ⟨hqPrime, hqTwo⟩ := hP q (Finset.mem_sdiff.mp hq).1
    obtain ⟨_, _, hNoEleven, _, _⟩ := third_available_factors_data hP E hb hc hD hp hq
    have hqMem := Finset.mem_insert_self q (insert p (availableFactors b c))
    exact ⟨q, hqMem, hqPrime, hqTwo, fun h => hNoEleven (h ▸ hqMem), hqDvd⟩
  · have hOldSupport (r : ℕ) (hr : r.Prime) (hrTwo : r ≠ 2) (hrEleven : r ≠ 11) (hrDvd : r ∣ x + 1) :
        r ∈ insert p (insert c (coreWith2179742219647188991 b)) := by
      rcases Finset.mem_insert.mp (hFactors r hr hrTwo hrEleven hrDvd) with hEq | hrOld
      · exact (hqDvd (hEq ▸ hrDvd)).elim
      · exact hrOld
    have hxOld := Finset.sdiff_subset_sdiff_right P (Finset.subset_insert q _) hx
    obtain ⟨r, hrMem, hrPrime, hrTwo, hrEleven, hrDvd⟩ :=
      second_available_factor_of_supported_successor hP E hm4 he4 hb hc hD hp hxOld hOldSupport hSome
    exact ⟨r, Finset.mem_insert_of_mem hrMem, hrPrime, hrTwo, hrEleven, hrDvd⟩

/-- The close prime's factor stays unavailable after the two insertions. -/
theorem excluded_factor_not_dvd_third_successor {m e b c p q x : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hx : x ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b)))) :
    ¬ excludedFactor c ∣ x + 1 :=
  excluded_factor_not_dvd_second_successor hP E hb hc hD
    (Finset.sdiff_subset_sdiff_right P (Finset.subset_insert q _) hx)

/-- A factor supplied by either of the first two exterior primes cannot be supplied again. -/
theorem used_available_factors_not_dvd_third_successor {m e b c p q x : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hx : x ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b)))) :
    ∀ d ∈ insert p (availableFactors b c), (d ∣ p + 1 ∨ d ∣ q + 1) → ¬ d ∣ x + 1 := by
  intro d hd hUsed hDivX
  obtain ⟨_, hSub, hNoEleven, _, _⟩ := second_available_factors_data hP E hb hc hD hp
  obtain ⟨hpP, _⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, _⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hDP := Finset.insert_subset hpP hD
  obtain ⟨hdPrime, hdTwo⟩ := hP d (hDP (hSub hd))
  have hdEleven : d ≠ 11 := fun h => hNoEleven (h ▸ hd)
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  have hReject (r : ℕ) (hrP : r ∈ P)
      (hrD : r ∈ insert q (insert p (insert c (coreWith2179742219647188991 b))))
      (hDiv : d ∣ r + 1) : False := by
    have hEq := hUnique d hdPrime hdTwo (by simpa using hdEleven) x hxP r hrP hDivX hDiv
    exact hxOut (hEq.symm ▸ hrD)
  rcases hUsed with hDivP | hDivQ
  · exact hReject p hpP (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hDivP
  · exact hReject q hqP (Finset.mem_insert_self _ _) hDivQ

end OMA.Erdos1052Z11NearThirdSupport
