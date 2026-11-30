import Erdos1052Z11LargeQuotientFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeparateLargeListFactors

open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open private exists_large_factor_of_dvd_prime_product from Erdos1052Z11LargeQuotientFactors

/-- Each large factor of a divisor of a squarefree prime product supplies a distinct large prime. -/
theorem separate_large_list_factors {T : Finset ℕ} {D : List ℕ} {K L : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hCount : T.card ≤ K) (hL : 0 < L)
    (hLarge : ∀ d ∈ D, L ^ K < d) (hDvd : D.prod ∣ ∏ p ∈ T, p) :
    ∃ V ⊆ T, V.card = D.length ∧ ∀ p ∈ V, p ∣ D.prod ∧ L < p := by
  induction D generalizing T with
  | nil =>
    exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | cons d D ih =>
    rw [List.prod_cons] at hDvd
    have hdLarge := hLarge d (List.mem_cons_self ..)
    obtain ⟨p, hp, hpd, hpL⟩ := exists_large_factor_of_dvd_prime_product hT hCount hL
      ((dvd_mul_right d D.prod).trans hDvd) hdLarge
    have hCoprime : D.prod.Coprime p :=
      (Nat.Coprime.coprime_dvd_left hpd (coprime_of_mul_dvd_prime_product hT hDvd)).symm
    have hTailDvd : D.prod ∣ ∏ q ∈ T.erase p, q := by
      apply hCoprime.dvd_of_dvd_mul_left
      rw [Finset.mul_prod_erase T (fun q : ℕ => q) hp]
      exact (dvd_mul_left D.prod d).trans hDvd
    have hSub := Finset.erase_subset p T
    obtain ⟨V, hV, hVCard, hVLarge⟩ := ih (fun q hq => hT q (hSub hq))
      ((Finset.card_le_card hSub).trans hCount) (fun a ha => hLarge a (List.mem_cons_of_mem _ ha))
      hTailDvd
    have hpNotV : p ∉ V := fun hpV => Finset.notMem_erase p T (hV hpV)
    refine ⟨insert p V, Finset.insert_subset hp (hV.trans hSub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpNotV, hVCard, List.length_cons]
    · intro q hq
      rw [List.prod_cons]
      rcases Finset.mem_insert.mp hq with rfl | hqV
      · exact ⟨hpd.trans (dvd_mul_right d D.prod), hpL⟩
      · obtain ⟨hqD, hqL⟩ := hVLarge q hqV
        exact ⟨hqD.trans (dvd_mul_left D.prod d), hqL⟩

end OMA.Erdos1052Z11SeparateLargeListFactors
