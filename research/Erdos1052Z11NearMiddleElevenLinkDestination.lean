import Erdos1052Z11NearMiddleElevenLinkData
import Erdos1052Z11NearElevenLink1138XChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearMiddleElevenLinkChecks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearFourPairLinkChecks (NearLinkFactors nearLinkEarlierValues nearLinkXCap)
open OMA.Erdos1052Z11NearElevenLink1138
  (elevenCoefficients elevenXCheck eleven_x_coefficient_of_check first_eleven_x_checked second_eleven_x_checked)
open private free from Erdos1052Z11Core45FarSieveData
open private parent_mem from Erdos1052Z11NearFourPairLinkCoverage

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private theorem partner_cases {b : ℕ} (hb : b ∈ partners) :
    b = 57541523965341613 ∨ b = 57541523968855453 := by
  simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb

private theorem destination_not_dvd_569 {b j : ℕ} {H : Finset ℕ}
    (hb : b ∈ partners) (hH : NearLinkFactors b H) :
    (11 ^ j * (∏ p ∈ H, p)) % 569 ≠ 0 := by
  have hPrime : (569 : ℕ).Prime := by norm_num
  intro hZero
  rcases hPrime.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr hZero) with hPow | hProd
  · exact (by decide : ¬ (569 : ℕ) ∣ 11) (hPrime.dvd_of_dvd_pow hPow)
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hPrime.prime _).mp hProd
    rcases hH p hp with hFree | hEarlier
    · have hCheck : ∀ b ∈ partners, ∀ p ∈ free b, ¬ (569 : ℕ) ∣ p := by decide +kernel
      exact hCheck b hb p hFree hd
    · have hCheck : nearLinkEarlierValues.all (fun d => decide (¬ (569 : ℕ) ∣ d)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hCheck p (parent_mem hEarlier)) hd

private theorem middle_coefficient_values_eq {b : ℕ} (hb : b ∈ partners) :
    (middleCoefficients b).map MiddleCoefficient.value = (elevenCoefficients b).map Prod.fst := by
  rcases partner_cases hb with rfl | rfl <;> decide +kernel

private theorem middle_coefficient_inverses {b : ℕ} (hb : b ∈ partners) :
    (middleCoefficients b).all (fun row => decide ((row.value * row.inverse607) % 607 = 1 ∧
      (row.value * row.inverse647) % 647 = 1)) = true := by
  rcases partner_cases hb with rfl | rfl <;> decide +kernel

/-- The previously checked coefficient magnitudes transport to both new rows. -/
theorem middle_coefficient_of_shape {b j : ℕ} {H : Finset ℕ}
    (hb : b ∈ partners) (hH : NearLinkFactors b H)
    (hCap : 11 ^ j * (∏ p ∈ H, p) ≤ nearLinkXCap) :
    let c := 11 ^ j * (∏ p ∈ H, p)
    ∃ row ∈ middleCoefficients b, row.value = c ∧
      (c * row.inverse607) % 607 = 1 ∧ (c * row.inverse647) % 647 = 1 := by
  intro c
  have hCheck : elevenXCheck b = true := by
    rcases partner_cases hb with rfl | rfl
    · exact first_eleven_x_checked
    · exact second_eleven_x_checked
  obtain ⟨ci, hc, _⟩ := eleven_x_coefficient_of_check hb hH hCap (destination_not_dvd_569 hb hH) hCheck
  have hOld : c ∈ (elevenCoefficients b).map Prod.fst := List.mem_map.mpr ⟨(c,ci), hc, rfl⟩
  rw [← middle_coefficient_values_eq hb] at hOld
  obtain ⟨row, hRow, hValue⟩ := List.mem_map.mp hOld
  have hInv := of_decide_eq_true (List.all_eq_true.mp (middle_coefficient_inverses hb) row hRow)
  exact ⟨row, hRow, hValue, by simpa only [hValue] using hInv⟩

theorem middle_coefficients_ordered {b : ℕ} (hb : b ∈ partners) :
    (middleCoefficients b).Pairwise (fun p q => p.value ≤ q.value) := by
  have : IsTrans MiddleCoefficient (fun p q => p.value ≤ q.value) := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  apply List.isChain_iff_pairwise.mp
  rcases partner_cases hb with rfl | rfl <;> decide +kernel

#print axioms middle_coefficient_of_shape
#print axioms middle_coefficients_ordered

end OMA.Erdos1052Z11NearMiddleElevenLinkChecks
