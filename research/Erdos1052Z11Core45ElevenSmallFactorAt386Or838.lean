import Erdos1052Z11Core45SixLargeNoElevenLinkCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ElevenSmallFactorAt386Or838

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option exponentiation.threshold 1000
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

/-- When the eleven exponent is 386 or 838, a single large factor of the
normalized eleven seed requires a small factor as well. -/
theorem core45_eleven_small_factor_of_single_large_at_386_or_838 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let U := S.filter (fun p => p ∣ Y)
    E.card = 1 → (e = 386 ∨ e = 838) → U.Nonempty := by
  intro P T S G e Y E U hE he
  by_contra hEmpty
  obtain ⟨y, hSingle⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := hSingle.symm ▸ Finset.mem_singleton_self y
  have hyT := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hyE)
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hyP := (Finset.mem_sdiff.mp hyT).1
  have hAll : T.filter (fun p => p ∣ Y) = E := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpY⟩ := Finset.mem_filter.mp hp
      by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
      · exact (hEmpty ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpY⟩⟩).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩, hpY⟩
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp),
        (Finset.mem_filter.mp hp).2⟩
  let X := (2 ^ padicValNat 2 n + 1) / 5
  have hYDvd : Y ∣ ∏ p ∈ T, p :=
    (dvd_mul_left Y X).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hyEq := prime_divisor_filter_product_eq (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1) hYDvd
  rw [hAll, hSingle, Finset.prod_singleton] at hyEq
  have hImpossible {p : ℕ} (hq : p.Prime) (hqLo : 11 < p) (hqHi : p < 25364273089539473407)
      (hqOut : p ∉ coreWith2179742219647188991 b) (hqDvd : p ∣ y + 1) : False := by
    have hClosure := (facts hP (supported_eleven (e := e)) hBalance).1
    have hqP := hClosure p hq (by omega) (by simp; omega) y hyP hqDvd
    exact hqHi.not_ge (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP p hqP hqOut).1
  rcases he with he386 | he838
  · apply hImpossible (p := 433) (by decide) (by decide) (by decide)
      ((by decide +kernel : ∀ b ∈ partners, 433 ∉ coreWith2179742219647188991 b) b hb)
    rw [hyEq]
    change 433 ∣ (1 + 11 ^ e) / 122 + 1
    rw [he386]
    decide +kernel
  · apply hImpossible (p := 53) (by decide) (by decide) (by decide)
      ((by decide +kernel : ∀ b ∈ partners, 53 ∉ coreWith2179742219647188991 b) b hb)
    rw [hyEq]
    change 53 ∣ (1 + 11 ^ e) / 122 + 1
    rw [he838]
    decide +kernel

#print axioms core45_eleven_small_factor_of_single_large_at_386_or_838

end OMA.Erdos1052Z11Core45ElevenSmallFactorAt386Or838
