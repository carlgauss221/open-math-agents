import Erdos1052Z11CoprimeElevenSeedBlocks
import Erdos1052Z11ElevenSeedQuotientChain
import Mathlib.Data.Nat.Factors

namespace OMA.Erdos1052Z11CoprimeElevenSeedBlockList

open OMA.Erdos1052Z11CoprimeElevenSeedBlocks (coprime_eleven_seed_blocks_with_quotients_large)
open OMA.Erdos1052Z11ElevenSeedQuotientChain (eleven_seed_quotient_chain_large)

set_option exponentiation.threshold 394 in
/-- A coprime split gives one large quotient for each prime factor of the two indices,
counting multiplicity, and one additional quotient. Each quotient exceeds `10 ^ 394`. -/
theorem coprime_eleven_seed_block_list_large {e a d : ℕ}
    (he4 : e % 4 = 2) (ha : 1 < a) (hd : 1 < d) (had : a.Coprime d)
    (hSplit : a * d = e / 2) (hLow : ∀ p : ℕ, p.Prime → p ∣ e / 2 → 191 ≤ p)
    (hNo2 : ¬ 2 ∣ (1 + 11 ^ e) / 122) (hNo61 : ¬ 61 ∣ (1 + 11 ^ e) / 122) :
    ∃ D : List ℕ, D.length = a.primeFactorsList.length + d.primeFactorsList.length + 1 ∧
      (∀ x ∈ D, 10 ^ 394 < x) ∧ (1 + 11 ^ e) / 122 = D.prod := by
  have haDiv : a ∣ e / 2 := hSplit ▸ dvd_mul_right a d
  have hdDiv : d ∣ e / 2 := hSplit ▸ dvd_mul_left d a
  have hOdd : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have hExp : e = 2 * (a * d) := by rw [hSplit]; omega
  have index_lower {f : ℕ} (hf : 1 < f) (hfDiv : f ∣ e / 2) : 191 ≤ f := by
    obtain ⟨p, hp, hpDiv⟩ := Nat.exists_prime_and_dvd (by omega : f ≠ 1)
    exact (hLow p hp (hpDiv.trans hfDiv)).trans (Nat.le_of_dvd (by omega) hpDiv)
  obtain ⟨A, B, C, hSplitSeed, _, _, hCLarge, hANorm, hBNorm⟩ :=
    coprime_eleven_seed_blocks_with_quotients_large (hOdd.of_dvd_nat haDiv) (hOdd.of_dvd_nat hdDiv)
      (index_lower ha haDiv) (index_lower hd hdDiv) had (hExp ▸ hNo2) (hExp ▸ hNo61)
  have index_data {f p : ℕ} (hfDiv : f ∣ e / 2) (hp : p ∈ f.primeFactorsList) :
      Odd p ∧ 191 ≤ p := by
    have hPrime := Nat.prime_of_mem_primeFactorsList hp
    have hLower := hLow p hPrime ((Nat.dvd_of_mem_primeFactorsList hp).trans hfDiv)
    exact ⟨hPrime.odd_of_ne_two (by omega), hLower⟩
  obtain ⟨DA, hDALen, hDALarge, hDASeed⟩ :=
    eleven_seed_quotient_chain_large (fun _ hp => index_data haDiv hp)
  obtain ⟨DB, hDBLen, hDBLarge, hDBSeed⟩ :=
    eleven_seed_quotient_chain_large (fun _ hp => index_data hdDiv hp)
  rw [Nat.prod_primeFactorsList (by omega : a ≠ 0)] at hDASeed
  rw [Nat.prod_primeFactorsList (by omega : d ≠ 0)] at hDBSeed
  have hAProd : A = DA.prod := by
    rw [hANorm, hDASeed]
    exact Nat.mul_div_cancel_left _ (by decide)
  have hBProd : B = DB.prod := by
    rw [hBNorm, hDBSeed]
    exact Nat.mul_div_cancel_left _ (by decide)
  refine ⟨(DA ++ DB) ++ [C], by simp [hDALen, hDBLen, Nat.add_assoc], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact hDALarge x hx
    · exact hDBLarge x hx
    · exact hCLarge
  · simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [hExp, hSplitSeed, hAProd, hBProd]

set_option exponentiation.threshold 394 in
/-- A coprime split gives one large quotient for each prime factor of the two indices,
counting multiplicity, and one additional quotient. -/
theorem coprime_eleven_seed_block_list {e a d : ℕ}
    (he4 : e % 4 = 2) (ha : 1 < a) (hd : 1 < d) (had : a.Coprime d)
    (hSplit : a * d = e / 2) (hLow : ∀ p : ℕ, p.Prime → p ∣ e / 2 → 191 ≤ p)
    (hNo2 : ¬ 2 ∣ (1 + 11 ^ e) / 122) (hNo61 : ¬ 61 ∣ (1 + 11 ^ e) / 122) :
    ∃ D : List ℕ, D.length = a.primeFactorsList.length + d.primeFactorsList.length + 1 ∧
      (∀ x ∈ D, 10 ^ 265 < x) ∧ (1 + 11 ^ e) / 122 = D.prod := by
  obtain ⟨D, hLen, hLarge, hFactor⟩ :=
    coprime_eleven_seed_block_list_large he4 ha hd had hSplit hLow hNo2 hNo61
  have hFloor : (10 : ℕ) ^ 265 ≤ 10 ^ 394 :=
    Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 265 ≤ 394)
  exact ⟨D, hLen, fun x hx => hFloor.trans_lt (hLarge x hx), hFactor⟩

end OMA.Erdos1052Z11CoprimeElevenSeedBlockList
