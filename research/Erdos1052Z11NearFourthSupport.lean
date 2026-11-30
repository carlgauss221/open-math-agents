import Erdos1052Z11NearThirdSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourthSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearThirdSupport
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- A non-pure supported successor after the first three exteriors uses one
of eighteen factors in the enlarged core. -/
theorem fourth_available_factor_of_supported_successor {m e b c p q r x : ℕ} {P : Finset ℕ}
    (hP : ∀ d ∈ P, d.Prime ∧ d ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ d ∈ P, (d + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ d ∈ P, d)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hr : r ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hr11 : r ≠ 11)
    (hx : x ∈ P \ insert r (insert q (insert p (insert c (coreWith2179742219647188991 b)))))
    (hFactors : ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ x + 1 →
      d ∈ insert r (insert q (insert p (insert c (coreWith2179742219647188991 b)))))
    (hSome : ∃ d : ℕ, d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ d ∣ x + 1) :
    ∃ d ∈ insert r (insert q (insert p (availableFactors b c))),
      d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ d ∣ x + 1 := by
  by_cases hrDvd : r ∣ x + 1
  · obtain ⟨hrPrime, hrTwo⟩ := hP r (Finset.mem_sdiff.mp hr).1
    exact ⟨r, Finset.mem_insert_self _ _, hrPrime, hrTwo, hr11, hrDvd⟩
  · have hOldSupport (d : ℕ) (hd : d.Prime) (hdTwo : d ≠ 2) (hdEleven : d ≠ 11) (hdDvd : d ∣ x + 1) :
        d ∈ insert q (insert p (insert c (coreWith2179742219647188991 b))) := by
      rcases Finset.mem_insert.mp (hFactors d hd hdTwo hdEleven hdDvd) with heq | hdOld
      · exact (hrDvd (heq ▸ hdDvd)).elim
      · exact hdOld
    have hxOld := Finset.sdiff_subset_sdiff_right P (Finset.subset_insert r _) hx
    obtain ⟨d, hd, hdPrime, hdTwo, hdEleven, hdDvd⟩ :=
      third_available_factor_of_supported_successor hP E hm4 he4 hb hc hD hp hq hxOld hOldSupport hSome
    exact ⟨d, Finset.mem_insert_of_mem hd, hdPrime, hdTwo, hdEleven, hdDvd⟩

/-- The fourth exterior cannot supply a factor already supplied by any
of the first three exteriors. -/
theorem used_available_factors_not_dvd_fourth_successor {m e b c p q r x : ℕ} {P : Finset ℕ}
    (hP : ∀ d ∈ P, d.Prime ∧ d ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ d ∈ P, (d + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ d ∈ P, d)
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hr : r ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hx : x ∈ P \ insert r (insert q (insert p (insert c (coreWith2179742219647188991 b))))) :
    ∀ d ∈ insert q (insert p (availableFactors b c)),
      (d ∣ p + 1 ∨ d ∣ q + 1 ∨ d ∣ r + 1) → ¬ d ∣ x + 1 := by
  intro d hd hUsed hDivX
  obtain ⟨_, hSub, hNoEleven, _, _⟩ := third_available_factors_data hP E hb hc hD hp hq
  obtain ⟨hpP, _⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, _⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, _⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hxP, hxOut⟩ := Finset.mem_sdiff.mp hx
  have hpCore := Finset.insert_subset hpP hD
  have hqCore := Finset.insert_subset hqP hpCore
  obtain ⟨hdPrime, hdTwo⟩ := hP d (hqCore (hSub hd))
  have hdEleven : d ≠ 11 := fun h => hNoEleven (h ▸ hd)
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  have hReject (y : ℕ) (hyP : y ∈ P)
      (hyD : y ∈ insert r (insert q (insert p (insert c (coreWith2179742219647188991 b)))))
      (hDiv : d ∣ y + 1) : False := by
    have hEq := hUnique d hdPrime hdTwo (by simpa using hdEleven) x hxP y hyP hDivX hDiv
    exact hxOut (hEq.symm ▸ hyD)
  rcases hUsed with hDivP | hDivQ | hDivR
  · exact hReject p hpP
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hDivP
  · exact hReject q hqP (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hDivQ
  · exact hReject r hrP (Finset.mem_insert_self _ _) hDivR

end OMA.Erdos1052Z11NearFourthSupport
